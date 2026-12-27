import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33117 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 9002902910864219226148) (lf 57349)) (node (lf 100617059360903) (lf 7527172387765978988572) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 1130534357481406472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 882780298319101960) (lf 1990819) (lf 1990819))) (node (node (lf 13490004103) (lf 864780749122306076) (lf 1062958370958917680) (lf 13490004103)) (node (lf 61026184060943) (lf 7084333445201925619756) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874296258696) (lf 85222217875478) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057627309) (lf 891789696731316236) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9346855575561) (lf 918844280247222339) (lf 1153040265016705092) (lf 9346855575561)) (node (lf 101716973625493) (lf 1008901980485746734) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 1130533259983028262) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928259766) (lf 17181098006) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10134659209) (lf 7084369458605781860368) (lf 10134659209) (lf 10134659209)) (node (lf 2056383) (lf 12885590080) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 138005084799056) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 118760409858116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3162467) (lf 91264834207782) (lf 1597579)) (node (lf 7046750217) (lf 7084324430306089467934) (lf 7046750217) (lf 7046750217)) (node (lf 12027736542807803314182) (lf 85221546786828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 7969876220142187741192) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 107212987596830) (lf 1099005860212703280) (lf 42334217707533)) (node (lf 3288719405) (lf 100067101294636) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 2056272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 972854491232206860) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731948684) (lf 131948912214083) (lf 9002983994349209714758) (lf 9731948684)) (node (lf 93696104730989123407855654) (lf 7896071253637961613364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 138004279394352) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862694456) (lf 891795194960723990) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 237595) (lf 918813494458548240) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 117661166649416) (lf 4094009373) (lf 4094009373)) (node (lf 761933) (lf 140754334580840) (lf 761933) (lf 761933)) (node (lf 3424553) (lf 15972810832) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 9076689888258703278118) (lf 13221568645)) (node (lf 15772000427) (lf 7896017198347805163550) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1130537656284774412) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1071931485487497224) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 11544059948) (lf 8560181064089500958776) (lf 112711552835717)) (node (lf 4362477585) (lf 1080958476085788716) (lf 4362477585) (lf 4362477585)) (node (lf 13624729743) (lf 1130494776941264932) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363565) (lf 828740400520232974) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182836931262867980292) (lf 7379400270195359711248) (lf 1108016358136594512) (lf 10182836931262867980292)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1071957876786708536) (lf 1777753) (lf 1777753)) (node (lf 141303352131776) (lf 17181212708) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990895282651873420) (lf 7895918118056491204636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 14362001492) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 91268592222216) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 135255903092846) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 864780748316999696) (lf 972878680487821360) (lf 9597689991)) (node (lf 95119232770189) (lf 7527172388865490616350) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 140754333843470) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 91268860657676) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731956875) (lf 13087703092) (lf 1153056756886061112) (lf 9731956875)) (node (lf 29140480991253) (lf 100067235512366) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192777) (lf 1130537657895387172) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679253) (lf 7969732111551181389844) (lf 7852679253) (lf 7852679253))) (node (node (lf 10256777044238822162438) (lf 7527046280379342618640) (lf 1153056760107286632) (lf 10256777044238822162438)) (node (lf 516157) (lf 117659958689846) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 1130538759554515012) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326217) (lf 15570108464) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 7527082315773431414812) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 1130494775062216712) (lf 106115624304824) (lf 106115624304824)) (node (lf 876647) (lf 7305649318299359805448) (lf 876647) (lf 876647)) (node (lf 3227975) (lf 1098968476816900132) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 9002983975657512042532) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 8855355975473992138780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 140747891343368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1044909887320358920) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490069641) (lf 918820090991370268) (lf 127550328799280) (lf 13490069641)) (node (lf 91277957943850287122169894) (lf 8855220876281263800364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925323) (lf 11007123492) (lf 1925323) (lf 1925323)) (node (lf 8855504637150434525356) (lf 1107962482066325516) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44531361898505) (lf 13422362691) (lf 1153049061109858372) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 8855401021365870575662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 1130537658029604902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913385) (lf 9076536757075279380502) (lf 7986913385) (lf 7986913385))) (node (node (lf 14563860617) (lf 100065222246416) (lf 14563860617) (lf 14563860617)) (node (lf 1400987) (lf 8855446067257749012544) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 1044953871208480856) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 135253084520516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3178861) (lf 140748628820006) (lf 1089541)) (node (lf 3825508361) (lf 8264916051025648255006) (lf 3825508361) (lf 3825508361)) (node (lf 15503794375) (lf 1130511268005314572) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 9076680864566774104072) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 13087522846) (lf 140753326932016) (lf 95117487743115)) (node (lf 4362477615) (lf 8855301941074556616748) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 16846225512) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 9002983962463372509196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 14362001475) (lf 9076897071433748742214) (lf 1543675923)) (node (lf 101717107957927) (lf 900818887158333492) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 134150821412912) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 9076897045045469675542) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 963849490866536464) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 963882476215369804) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1130538762775740532) (lf 15101304989) (lf 15101304989)) (node (lf 3359023) (lf 127557845188696) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 140748629082150) (lf 11074183301)) (node (lf 1417261) (lf 7084369466302363254814) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 10403037198) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 8560262102494514708488) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 918829992434565166) (lf 1098979471933440056) (lf 7527046280383705464964)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 130856783528134) (lf 1130504672546062372) (lf 130856783528134) (lf 130856783528134)) (node (lf 140753663541484) (lf 1071934784022380558) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339626131) (lf 6420178585559972954128) (lf 8707908156658962727000) (lf 99516339626131)) (node (lf 4362543159) (lf 864791189650931766) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 1130512371275055172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 118758396592166) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399822) (lf 6641602571436743295004) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 8855446079352376918102) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 108860778528776) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 747687701318516772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 79170474893328) (lf 1107986671322202160) (lf 10134610055)) (node (lf 130303739076749) (lf 918821191039942686) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 747682760227078164) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 118756651761676) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938927759) (lf 900825483422752832) (lf 9076689904751377694788) (lf 96217938927759)) (node (lf 64325255864341) (lf 8265006131814288850990) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632368042000) (lf 828753601303609382) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852433461) (lf 972858889278455828) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 94567664025616) (lf 10671546503) (lf 10671546503)) (node (lf 516147) (lf 900825484228100160) (lf 516147) (lf 516147)) (node (lf 778323) (lf 1130522267014070342) (lf 778323) (lf 778323)) (node (lf 3162383) (lf 16509747248) (lf 3162383) (lf 3162383))) (node (node (lf 3557138469) (lf 7379517370382741323804) (lf 3557138469) (lf 3557138469)) (node (lf 140750441922744) (lf 1130504670667014152) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 9002749773083725561864) (lf 1925349) (lf 1925349)) (node (lf 3408201) (lf 8560118002699601379364) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 9003056033251550101540) (lf 1335429)) (node (lf 3825524773) (lf 10469670940) (lf 3825524773) (lf 3825524773)) (node (lf 1026932878649893058) (lf 1130484879725854732) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6778560549) (lf 7231952413996934955016) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 1080971123422527516) (lf 17180524592) (lf 13624254603)) (node (lf 105015105872015) (lf 810742496564248620) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 1269808) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 963882483530252364) (lf 972886377069412422) (lf 44533509398541)) (node (lf 9002857884217955877012) (lf 131953073193006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 138001057775664) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 972859988790083606) (lf 7986815033) (lf 7986815033))) (node (node (lf 14564139157) (lf 8855301925681393827856) (lf 14564139157) (lf 14564139157)) (node (lf 1548349) (lf 8855355999663247949896) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1130537661385048152) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 127556637229126) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 8560118003799113007142) (lf 1409392645)) (node (lf 7046897713) (lf 7084333437505344225310) (lf 7046897713) (lf 7046897713)) (node (lf 15503909063) (lf 972862741059141644) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 8560181037701221892104) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720901) (lf 878300894926897196) (lf 140753998102576) (lf 86321394720901)) (node (lf 62126769446959) (lf 109962706092076) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306960629901) (lf 16846274670) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856716849) (lf 91268994875406) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 15033983072) (lf 1098997064119550032) (lf 14161191059)) (node (lf 135802102669463) (lf 8855355988668131672116) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 17181925424) (lf 135804653068487) (lf 135804653068487)) (node (lf 208914457788476) (lf 107763145932836) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10478164998020038606868) (lf 117657408552976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 8265105227498765598796) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 78074452492296) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 17181638744) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 8707908129171172032550) (lf 1543577607)) (node (lf 26941055082509) (lf 100066161770526) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 828747553117241358) (lf 57729796874309) (lf 57729796874309)) (node (lf 925801) (lf 8781695088973470040072) (lf 925801) (lf 925801))) (node (node (lf 1171471) (lf 13087653934) (lf 9002983986652628320312) (lf 1171471)) (node (lf 12148170899) (lf 7084360467899201519662) (lf 12148170899) (lf 12148170899)) (node (lf 130856783495310) (lf 1130512369127571492) (lf 130856783495310) (lf 130856783495310)) (node (lf 7852679219) (lf 9932505108) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626117) (lf 711647911599128592) (lf 8781713147352444665944) (lf 99516339626117)) (node (lf 4362543157) (lf 8265042165009354391606) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 1130522266879852612) (lf 6510288981) (lf 6510288981)) (node (lf 3416479) (lf 134151559610406) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459926) (lf 774704903452196892) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 698134917183275016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490649) (lf 129751499767816) (lf 141302345490649) (lf 141302345490649)) (node (lf 3547567) (lf 9002758795676143108132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 1080971122617221136) (lf 972885277557686320) (lf 13355901063)) (node (lf 1062944631225090188) (lf 963857187447930910) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906181) (lf 1130504671472320532) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194605) (lf 17181016076) (lf 7584194605) (lf 7584194605))) (node (node (lf 10671480971) (lf 105558753960000) (lf 1062957271447371844) (lf 10671480971)) (node (lf 93091568025198314593222676) (lf 900815588623450158) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 134706416615604) (lf 10066722838) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429642887) (lf 8855220860888101011472) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 918839882737614912) (lf 1564861) (lf 1564861)) (node (lf 12765570287955020955674) (lf 140754334302278) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3408145) (lf 12348686392) (lf 3408145) (lf 3408145))) (node (node (lf 810742502000967812) (lf 100066027552796) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 85221278613512) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 7231871349203642138632) (lf 1925351) (lf 1925351)) (node (lf 3490125) (lf 1153022670682914852) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1153055656032239652) (lf 1335431)) (node (lf 3288653833) (lf 8855446047466539712540) (lf 3288653833) (lf 3288653833)) (node (lf 1026932878448541828) (lf 738675560435449868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 774706001822973982) (lf 1098997064119550000) (lf 1155085)) (node (lf 1071961176664260774) (lf 7084369473998944649260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 16845930564) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 8560172032700990390284) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 13691805772) (lf 1098987168514834502) (lf 79724190736521)) (node (lf 65424767508503) (lf 100067638165556) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 10402529328) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 7231952421693516349462) (lf 7852466233) (lf 7852466233))) (node (node (lf 118759605059732) (lf 7896107262643771342864) (lf 118759605059732) (lf 118759605059732)) (node (lf 532541) (lf 1080973869248577608) (lf 532541) (lf 532541)) (node (lf 6510321693) (lf 1130534363923857512) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 17181491270) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 882796791798988838) (lf 4630814725)) (node (lf 1400875) (lf 95668115193886) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1062934733606715404) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1153030365385375752) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479126669) (lf 918841537910636588) (lf 8560172056890246201400) (lf 112710479126669)) (node (lf 7583703085) (lf 8855355984270085161004) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472097464460) (lf 16846340214) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129454063665) (lf 134149948997646) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 6346382602065745772560) (lf 1108013059601662032) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1080962874132299828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 101165472284728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248944320) (lf 127554355527716) (lf 17248944320) (lf 17248944320))) (node (node (lf 121506572181645) (lf 6346391615862070296604) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 123158993305676) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 7305586267904576503816) (lf 1843423) (lf 1843423)) (node (lf 3424567) (lf 17181769832) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 702640711203520528) (lf 1153055656166457382) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 7896071241543333707806) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 1130531059349127182) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 1153055654153191432) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750407) (lf 1008913530995081268) (lf 9076843020541638803512) (lf 25840603750407)) (node (lf 16308920467) (lf 7084369475098456277038) (lf 16308920467) (lf 16308920467)) (node (lf 44535388905489) (lf 1062939682415673380) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 6641602564839673528336) (lf 8781713156148537688168) (lf 47830836371475)) (node (lf 12416639157) (lf 963870381587464246) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 1130533261996294212) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 13153894448) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 783712102706954268) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 16845438984) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 140752589668572) (lf 6125057697579801018376) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260741) (lf 891802890870849572) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4899086345) (lf 711654507528044572) (lf 140750642249776) (lf 4899086345)) (node (lf 1433647) (lf 8855401012569777553438) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 1130531059751780372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873069) (lf 7969732107153134878732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 12886237248) (lf 140750642348100) (lf 11745222791)) (node (lf 134702322573477) (lf 918829987132964910) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 1130522264866586662) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 118757322850326) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488007) (lf 810727103401459728) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 112163071557696) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 129752774836304) (lf 2056413) (lf 2056413)) (node (lf 3162391) (lf 135252279214136) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 7896071240443822080028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 1044920334828765192) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (node (lf 3375445) (lf 9002893903664964468772) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 9076689887159191650340) (lf 90117)) (node (lf 127005875364007) (lf 900805693018800156) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 1130537656016338952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 891787497708060680) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907717) (lf 864776894858919964) (lf 1107994367903711280) (lf 9731907717)) (node (lf 61026049810471) (lf 7527055302971760164908) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296242312) (lf 882790749182656534) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307497500845) (lf 76971183046668) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854093) (lf 918844288233209928) (lf 8707908145663846449220) (lf 26939175854093)) (node (lf 134702591025317) (lf 1080959575597416494) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 1071947981182058534) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928128694) (lf 7231862349700968775702) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12416376981) (lf 7527091316375616405520) (lf 12416376981) (lf 12416376981)) (node (lf 1466539) (lf 8265105220901695832128) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 135250333057104) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 127556503011396) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3195235) (lf 972868784883105830) (lf 1335443)) (node (lf 3825606693) (lf 7527046288075924013086) (lf 3825606693) (lf 3825606693)) (node (lf 98531217821732469624815622) (lf 137998104920076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 8560172030501967134728) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 1080950779504255006) (lf 1108013059601662000) (lf 42334217805837)) (node (lf 35737416622125) (lf 7527136367765052981292) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 14496784472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080995317913796782) (lf 1062926485121794060) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948680) (lf 1335380) (lf 8707908146763358076998) (lf 9731948680)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 129752774836272) (lf 135804250415315) (lf 135804250415315)) (node (lf 1693418338057388088) (lf 9002902903167637831702) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 253979) (lf 7896125277042280857616) (lf 253979) (lf 253979)) (node (lf 499757) (lf 8855446071655795523656) (lf 499757) (lf 499757)) (node (lf 6241755165) (lf 1130537662727225452) (lf 6241755165) (lf 6241755165)) (node (lf 3457321) (lf 16375513168) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 1044926379995037734) (lf 10000375941)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 1107970729880502284) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1098953083654373384) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 13087637548) (lf 9076689898154307928120) (lf 112711552966797)) (node (lf 7583834161) (lf 11543412780) (lf 7583834161) (lf 7583834161)) (node (lf 16040681615) (lf 90170355744804) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363561) (lf 78070694674446) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981059645083369476) (lf 702640712344371216) (lf 1108019656671526992) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 123157382692916) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 1130537659237564472) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 11140464678) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 8855148809891132719132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1080987063388209236) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 9127198728) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 17181818990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 900809545336029200) (lf 1044936275599491120) (lf 10134560903)) (node (lf 130303739125925) (lf 900806792530427934) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877828) (lf 10403086356) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131957033582792) (lf 9395634188) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 87420906365063) (lf 12215148598) (lf 7969885260326791331908) (lf 87420906365063)) (node (lf 64324987412517) (lf 7527136368864564609070) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 140748495478820) (lf 53331750363153) (lf 53331750363153)) (node (lf 958549) (lf 8707601874500905631764) (lf 958549) (lf 958549))) (node (node (lf 10671546515) (lf 774698306382430224) (lf 1153056760912593012) (lf 10671546515)) (node (lf 499763) (lf 8855446061760190873654) (lf 499763) (lf 499763)) (node (lf 778333) (lf 140750642962500) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 15838576688) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 810733700471226396) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 85221278351368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843811) (lf 7969732104954111623176) (lf 843811) (lf 843811)) (node (lf 3260743) (lf 140748494602276) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 9076770951952484466724) (lf 1106053)) (node (lf 1035927981061849222) (lf 112160655638556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 140754333794312) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 1062924286098276360) (lf 7852630117) (lf 7852630117))) (node (node (lf 900799099506311300) (lf 918841536836894748) (lf 129749620490288) (lf 900799099506311300)) (node (lf 91277957943850287122169870) (lf 95669054717996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 16845668388) (lf 1663115) (lf 1663115)) (node (lf 1080994218401956012) (lf 140746883989516) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 44533509398543) (lf 13423370312) (lf 8781713136357328388164) (lf 44533509398543)) (node (lf 9002857885867424759972) (lf 117659421818926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 1130538757541249062) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986913369) (lf 9076545764274534137878) (lf 7986913369) (lf 7986913369))) (node (node (lf 14564139159) (lf 7527136352371890192400) (lf 14564139159) (lf 14564139159)) (node (lf 2056363) (lf 123158187999296) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1130531064315183192) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 17181474884) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3195245) (lf 7231952430489609371686) (lf 872488965)) (node (lf 7046897701) (lf 8855211861385427648542) (lf 7046897701) (lf 7046897701)) (node (lf 13490512007) (lf 891797947766325260) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 1153029265873731592) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 783720904101576748) (lf 1108016358136594480) (lf 112709673787531)) (node (lf 3288719377) (lf 105564659515436) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629957) (lf 15838961772) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946225) (lf 9003056020057410568204) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3422724115) (lf 14362894422) (lf 1153055658313941062) (lf 3422724115)) (node (lf 105015777091751) (lf 8265042163909842763828) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 138005084799024) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790492) (lf 91270471270436) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1269899) (lf 1008885487811330064) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1008918473160163404) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 140754334679156) (lf 14832738461) (lf 14832738461)) (node (lf 3457327) (lf 129756868477016) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 8560262118987189125158) (lf 13221666949)) (node (lf 26941055131685) (lf 7527091324072197799966) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 747682759824424974) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 8707836055084459556872) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980976582794) (lf 918841538044854318) (lf 1107986671322398776) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 8855446056262632734764) (lf 3691421747) (lf 3691421747)) (node (lf 122059348295822) (lf 882795697320525860) (lf 122059348295822) (lf 122059348295822)) (node (lf 140753663541480) (lf 6051207677487115059220) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537312389) (lf 6641539514444890226704) (lf 8781695132953935151192) (lf 10537312389)) (node (lf 4362543159) (lf 8265006136212335362102) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 107762542051396) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 127554489745446) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572064459407374) (lf 6715389547731715719196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 123159664394326) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 9127460872) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 6789149506826970382372) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 107212048072720) (lf 140749836845104) (lf 11208351879)) (node (lf 130304812884109) (lf 7896125284738862252062) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906183) (lf 1130494775867523092) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 129751768203276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671497359) (lf 918839888039215168) (lf 1153030369411907652) (lf 10671497359)) (node (lf 64324987297813) (lf 8855301942174068244526) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716465226405969936) (lf 1130504672680280102) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443654372) (lf 1098959680723877908) (lf 16443654372) (lf 16443654372))) (node (node (lf 12282224791) (lf 7084333429808762830864) (lf 12282224791) (lf 12282224791)) (node (lf 516139) (lf 7896107289032050409536) (lf 516139) (lf 516139)) (node (lf 778315) (lf 1044943975603830854) (lf 778315) (lf 778315)) (node (lf 3211535) (lf 2097200) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414894044026257412) (lf 7527091322972686172188) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906360) (lf 882790748243132424) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (node (lf 3391821) (lf 8707691955289546227748) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1153049058962374692) (lf 1597573)) (node (lf 2617548809) (lf 8265105201110486532124) (lf 2617548809) (lf 2617548809)) (node (lf 918844288368394372) (lf 698140415009931276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906709733) (lf 7305739390291907379208) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 10940022812) (lf 1044953867785797680) (lf 11476787339)) (node (lf 131404458746023) (lf 8264952087519248678956) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 2056240) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648379043718709350) (lf 9002839847275296391180) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 44533509398537) (lf 1080976068271767619) (lf 1044943972181082182) (lf 44533509398537)) (node (lf 9002857885867424645268) (lf 819754093865517108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 138001863180336) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 1098960780235505686) (lf 7986683961) (lf 7986683961))) (node (node (lf 14564139145) (lf 105562780467216) (lf 14564139145) (lf 14564139145)) (node (lf 4362575925) (lf 112163608428616) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1130538760896692312) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 129755660517446) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 9002839861568947552294) (lf 2483134469)) (node (lf 7046832137) (lf 7527055295275178770462) (lf 7046832137) (lf 7046832137)) (node (lf 14430036103) (lf 1130522263121756172) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 8707754990291166740488) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743109) (lf 864785697394393132) (lf 7305793459875714990136) (lf 95117487743109)) (node (lf 62125695688721) (lf 918828887621337132) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062970472097464516) (lf 16375832692) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722695761) (lf 9529851918) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 16107044931) (lf 140751984590928) (lf 14161207443)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 882806692436803640) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711431637323710524) (lf 108862657576996) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10478164998020038606860) (lf 8855446040869469945872) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 8855401037858544992332) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 639585917098639368) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 129757942218856) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 9003056034351061729318) (lf 2617319431)) (node (lf 59926672416805) (lf 7379562407478526738462) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 882790748645785614) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 9003056017858387312648) (lf 7584161865) (lf 7584161865))) (node (node (lf 17043571204107) (lf 864790095440904244) (lf 9076770962947600744504) (lf 17043571204107)) (node (lf 16308936883) (lf 7896017207143898185774) (lf 16308936883) (lf 16308936883)) (node (lf 1071978770662473870) (lf 1130522264732368932) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 107762072190996) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 8264852992934283558928) (lf 9076870059731589120088) (lf 810733704834072708)) (node (lf 466997) (lf 109963377180726) (lf 466997) (lf 466997)) (node (lf 5973385289) (lf 1044942876092203076) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 135251071254566) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 7895981168451274506268) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 698139315229851656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474265) (lf 134149546344456) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178821) (lf 1153012775078117412) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 1044942872669356080) (lf 13356032135)) (node (lf 1062952877763674252) (lf 1080950779504394270) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502109321) (lf 85222083919892) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315497005) (lf 738667307924226060) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 1071964470836330564) (lf 11745222795)) (node (lf 101716973740197) (lf 7896107279136445759534) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 91269867634726) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615604) (lf 107762206408726) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429905047) (lf 95667175669776) (lf 14429905047) (lf 14429905047)) (node (lf 1548467) (lf 7896125303430559924288) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 138003205521488) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 118759604551736) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682631049378) (lf 7379562406379015110684) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 137997836746760) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 7305658325498614562824) (lf 1990887) (lf 1990887)) (node (lf 3178833) (lf 7305793448880598712356) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1153056755543883812) (lf 1597575)) (node (lf 7046832167) (lf 123155772080156) (lf 7046832167) (lf 7046832167)) (node (lf 1630279) (lf 1130493675819008012) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8707691939896383438856) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957888523) (lf 918821190502998046) (lf 1108004263508508720) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 7527091331768779194412) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 13288824902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 7969885229540465754124) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724123619464) (lf 117653516222499) (lf 1107994367903793222) (lf 79724123619464)) (node (lf 30239992635415) (lf 7379562419573154644020) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 16844980272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 828744800177422358) (lf 7047159865) (lf 7047159865))) (node (node (lf 972878684649324680) (lf 8265042144118633463824) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4094074925) (lf 13422461000) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 14496235600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 8560172046994641551398) (lf 9463472261)) (node (lf 3154485291) (lf 6715425577628246376478) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 1130533258238197772) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 972852292208951304) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552868493) (lf 107213927120940) (lf 9002893914660080746552) (lf 112711552868493)) (node (lf 35737416605713) (lf 112161729380396) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 2097307) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 135249460641806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190509587) (lf 6420169578360718196752) (lf 140753058463824) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 12080283700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 138001057972280) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248813248) (lf 129753378816036) (lf 17248813248) (lf 17248813248))) (node (node (lf 846763051944411276) (lf 7084261378811794538524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 131955086458956) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 675614716265152520) (lf 15101321375) (lf 15101321375)) (node (lf 3506487) (lf 134156257230956) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 878287698908119056) (lf 1153056755678101542) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 8265006123018195828766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333810761) (lf 1071941932995690510) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 1153056753664835592) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448974183116652550) (lf 12080021539) (lf 1153049060304551992) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 819750795330633774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 1130533259848810532) (lf 62128917192781) (lf 62128917192781)) (node (lf 16309182643) (lf 135249863294996) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650327047) (lf 6715389541134645952528) (lf 1153051262549065832) (lf 30238650327047)) (node (lf 12953526455) (lf 1008906378532257846) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 1071964473856475204) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 13288128560) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 7895990175650529263644) (lf 352291) (lf 352291)) (node (lf 1441187618913452080) (lf 738675560167014408) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 140752589668568) (lf 738665108900970504) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293509) (lf 972867685371478052) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205138888510980100) (lf 774708756574732316) (lf 108857020432432) (lf 9740205138888510980100)) (node (lf 26941189349415) (lf 117658348077086) (lf 26941189349415) (lf 26941189349415)) (node (lf 972888033719779464) (lf 1130537656821645332) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307900154029) (lf 747674507178983436) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745353871) (lf 12885450816) (lf 8560262135479863541828) (lf 11745353871)) (node (lf 103916265447589) (lf 8855355985369596788782) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089988771729391762) (lf 1044926383417786406) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805995245751) (lf 127553416003606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532423) (lf 8264952072126085890064) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 963875879145603136) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 138004547862608) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 17181376568) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1130531058946473992) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 9002758780282980319240) (lf 1925315) (lf 1925315)) (node (lf 3391829) (lf 7969885242734605287460) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 8560262117887677497380) (lf 286725)) (node (lf 819750800901554310) (lf 109961632350236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 1107970729612066824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 74772159791112) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 900827138327379996) (lf 140750776483888) (lf 110510650499205)) (node (lf 61026049777679) (lf 7895990184446622285868) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679563) (lf 1044920335768289302) (lf 1679563) (lf 1679563)) (node (lf 1080994218402152652) (lf 972854491231944716) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361898509) (lf 109956800512035) (lf 9003056050843736145988) (lf 44531361898509)) (node (lf 134702591025301) (lf 11677630510) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 1130534359494672422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1112522164304265398) (lf 7969732112650693017622) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14563860629) (lf 819734302656217104) (lf 14563860629) (lf 14563860629)) (node (lf 1466523) (lf 8855401031261475225664) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 138005219033168) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 129755526299716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3309923) (lf 1044926379994775590) (lf 1597587)) (node (lf 3288637449) (lf 774706002963824670) (lf 3288637449) (lf 3288637449)) (node (lf 12027736550504384708614) (lf 828747552983023628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 8707745983091911983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 10940039198) (lf 140753058463792) (lf 81000834017446539126980612)) (node (lf 26941189365777) (lf 7896071249239915102252) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114897932) (lf 16846094424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 8560262104693537964044) (lf 1974385) (lf 1974385))) (node (node (lf 9731932296) (lf 688195) (lf 9003056051943247773766) (lf 9731932296)) (node (lf 93696104703966975552176150) (lf 105565196386356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 138004547862576) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693417238545760312) (lf 140747555340310) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1286299) (lf 8855355968876922372112) (lf 1286299) (lf 1286299)) (node (lf 499741) (lf 123158724870216) (lf 499741) (lf 499741)) (node (lf 761885) (lf 1108016360619688046) (lf 761885) (lf 761885)) (node (lf 3391789) (lf 16509747280) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 1071947978161913894) (lf 11074117765)) (node (lf 15772016811) (lf 8855247890182446678046) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 1130538755796418572) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1107960283043332104) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 810743601377476654) (lf 972878680488017976) (lf 6346382602072256233604)) (node (lf 7583703057) (lf 8265105209906579554348) (lf 7583703057) (lf 7583703057)) (node (lf 14966907023) (lf 137999715532836) (lf 14966907023) (lf 14966907023)) (node (lf 141303419347177) (lf 1044913185855242254) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537312403) (lf 85771570872336) (lf 140753863868496) (lf 10537312403)) (node (lf 3825655861) (lf 131953475846196) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 140749837656120) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 101166210285606) (lf 3187075) (lf 3187075))) (node (node (lf 10551816850382935736334) (lf 86871887822876) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 15033172052) (lf 12953575583) (lf 12953575583)) (node (lf 53332555800657) (lf 101164197019656) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375425) (lf 135256305746036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 918841536031588368) (lf 1062950674377408560) (lf 11208302727)) (node (lf 103915460010125) (lf 7896107270340352737310) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125765) (lf 738675560972320788) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033566408) (lf 107761535320076) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 96216999387271) (lf 12214362166) (lf 8707755023276515573828) (lf 96216999387271)) (node (lf 31339638464533) (lf 864786791604420654) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 91269867372582) (lf 62127843385361) (lf 62127843385361)) (node (lf 958517) (lf 9002758786880050085908) (lf 958517) (lf 958517))) (node (node (lf 12282159251) (lf 7895981161854204739600) (lf 12282159251) (lf 12282159251)) (node (lf 499755) (lf 123157516910646) (lf 499755) (lf 499755)) (node (lf 761939) (lf 108862053679174) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 15972810800) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 7896017197248293535772) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 137997836484616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 8560027915313891016712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293511) (lf 7305739405685070168100) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 8707908128071660404772) (lf 1138821)) (node (lf 8486322024707295297670) (lf 963856087936303132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 1130481581190922252) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1098953083654111240) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 107212853379100) (lf 130849266335792) (lf 1006739467)) (node (lf 96218744414351) (lf 7379508371979579588652) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 11141341222) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 7969822179145682452492) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175837705) (lf 112155823800387) (lf 9076897070334237114436) (lf 26939175837705)) (node (lf 9002857885867424759956) (lf 8855446057362144362542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 140754334040102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913337) (lf 882787994900496406) (lf 7986913337) (lf 7986913337))) (node (node (lf 12416360585) (lf 864770298930003984) (lf 12416360585) (lf 12416360585)) (node (lf 2056347) (lf 131954281152576) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 1130533263338471512) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 13288210502) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 7305739406784581795878) (lf 1409359877)) (node (lf 7046733833) (lf 94568603549726) (lf 7046733833) (lf 7046733833)) (node (lf 127008023060679) (lf 85221547048972) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 891787498379329544) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 878297596391964716) (lf 1108019656671526960) (lf 95118293049483)) (node (lf 7583703087) (lf 7527172396562072010796) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 16846258284) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 9076842996352382992396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 15033172003) (lf 1044953867785797712) (lf 10134659219)) (node (lf 101717107859607) (lf 109963242962996) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 138005219033136) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994790460) (lf 11006246948) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1286173) (lf 9664364560) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1080976068271833164) (lf 12685058221) (lf 12685058221)) (node (lf 123160135041180) (lf 140753998405750) (lf 123160135041180) (lf 123160135041180)) (node (lf 3162419) (lf 134154915053656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 9002983976757023670310) (lf 13221798021)) (node (lf 26941055131661) (lf 819741999237611550) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 1130494775464869902) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1153040260990173192) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 963865983540641827) (lf 140749837041720) (lf 7527046286980775231620)) (node (lf 92487031301390908245950482) (lf 123156845821996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855441318030) (lf 1130511269615927332) (lf 130855441318030) (lf 130855441318030)) (node (lf 140753663525096) (lf 675621311187435540) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12147990677) (lf 6715326490739862650896) (lf 9003056061838852423768) (lf 12147990677)) (node (lf 466999) (lf 105565330604086) (lf 466999) (lf 466999)) (node (lf 5973401673) (lf 138001863278660) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 129753513033766) (lf 3260675) (lf 3260675))) (node (node (lf 855771350710796430) (lf 7084324429206577840156) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864796144030826654) (lf 131955757547606) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315920) (lf 118756383326216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 7969741127546529169444) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 963849490866397200) (lf 891820483057057840) (lf 13355835527)) (node (lf 846771849111306380) (lf 8855355976573503766558) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125705) (lf 137998641790996) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 134149814779916) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 105558753935395) (lf 972885277557784644) (lf 11745239183)) (node (lf 93091568025198314593337380) (lf 105564793733166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078755344) (lf 882796796832153638) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 134706416615604) (lf 9003056024455457079316) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429708439) (lf 7527055287578597376016) (lf 14429708439) (lf 14429708439)) (node (lf 417835) (lf 8265042170506912530496) (lf 417835) (lf 417835)) (node (lf 778267) (lf 1130531063107223622) (lf 778267) (lf 778267)) (node (lf 3244303) (lf 107764488110136) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499013) (lf 819740899725983772) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 1130511267736879112) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 747672308155727880) (lf 1876163) (lf 1876163)) (node (lf 3440973) (lf 9002839860469435924516) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 9003074047650059616292) (lf 1138823)) (node (lf 7046750245) (lf 8855401011470265925660) (lf 7046750245) (lf 7046750245)) (node (lf 8412634141899923931268) (lf 10403020812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 828737103596027912) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 10469531676) (lf 1062968266563715120) (lf 13624270987)) (node (lf 131403384938639) (lf 8855247897879028072492) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 12349300792) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 7305793435686459179020) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10035244958226898321416) (lf 1080976073842098252) (lf 1062958370958999622) (lf 10035244958226898321416)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 108862053597232) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597337) (lf 1107967979624464406) (lf 7852597337) (lf 7852597337))) (node (node (lf 101165137297544) (lf 7527172381168909221904) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362575917) (lf 963880277192114248) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1130533264412213352) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 134153707094086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 9076626837863919976486) (lf 4630618117)) (node (lf 7046897673) (lf 7895990176750040891422) (lf 7046897673) (lf 7046897673)) (node (lf 15503777927) (lf 1044920335097200652) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 9002902895471056437256) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787525) (lf 878307491996762156) (lf 882806687403638840) (lf 112709673787525)) (node (lf 4362477613) (lf 7896125292435443646508) (lf 4362477613) (lf 4362477613)) (node (lf 990904631520952460) (lf 16846323828) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695729) (lf 9530114062) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161436819) (lf 16107724912) (lf 1062977062656868432) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 963869282075836468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1130511270958104632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419248833) (lf 11006509092) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 85837127663780156267462668) (lf 123154966773776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 117661435084876) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 7305577260705321746440) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 134155988795496) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1153049059096592422) (lf 4764803079)) (node (lf 59926672416781) (lf 7527136360068471586846) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745221) (lf 85221681266702) (lf 57730333745221) (lf 57730333745221)) (node (lf 860233) (lf 9076842994153359736840) (lf 860233) (lf 860233))) (node (node (lf 25840603766799) (lf 98966985932852) (lf 8707908139066776682552) (lf 25840603766799)) (node (lf 12282388627) (lf 8264952088618760306734) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1044925283906158628) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 108861583835156) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 86871082516496) (lf 9076897081329353392216) (lf 1237015)) (node (lf 532537) (lf 918834385179476022) (lf 532537) (lf 532537)) (node (lf 6510288969) (lf 1130531062973005892) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 17181229094) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 94568469331996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 698140414741495816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095064) (lf 135249057988616) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195205) (lf 828752495148138532) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 9664225296) (lf 1098986069003108400) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 10603888670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 972862741596012564) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 6789140486433576091660) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911367) (lf 1080969474624847936) (lf 1098986069003206724) (lf 96217938911367)) (node (lf 101716973740181) (lf 8265042160611307880494) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 137999850012710) (lf 16309215443) (lf 16309215443)) (node (lf 16443539636) (lf 108861718052886) (lf 16443539636) (lf 16443539636))) (node (node (lf 118208171532435) (lf 7084360451406527102992) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 8265060184905422045248) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 127553751547984) (lf 1810643) (lf 1810643)) (node (lf 3195157) (lf 127555697705016) (lf 3195157) (lf 3195157))) (node (node (lf 1026915284114751620) (lf 7527136358968959959068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 972862740790706184) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 747672310303211528) (lf 1892547) (lf 1892547)) (node (lf 3211601) (lf 7969876235535350530084) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 828753594659766310) (lf 1204363)) (node (lf 3825524745) (lf 131951865233436) (lf 3825524745) (lf 3825524745)) (node (lf 12027736550504451858498) (lf 747682759690207244) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 1153022668803866632) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 918841536971112478) (lf 1062977062656868400) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 819749695819005996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 16845946950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 8560181039900245147660) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724123619464) (lf 117660831105108) (lf 140750776565830) (lf 79724123619464)) (node (lf 65424633159703) (lf 7527136372163099492404) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 138003205521456) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862825560) (lf 7305793441184017317910) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118759605059720) (lf 8855337954478412857360) (lf 118759605059720) (lf 118759605059720)) (node (lf 4094074909) (lf 8265105225299742343240) (lf 4094074909) (lf 4094074909)) (node (lf 761941) (lf 1130538761970434152) (lf 761941) (lf 761941)) (node (lf 3309863) (lf 15570108496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 9002893904764476096550) (lf 10000343173)) (node (lf 11745468587) (lf 7379508364282998194206) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1071941932861472780) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 1044909887320621064) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 963877534184423468) (lf 891813886658396216) (lf 95118293049477)) (node (lf 62126769446957) (lf 963864884029325356) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097415308) (lf 2097403) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577312604388730732592) (lf 17181032462) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46731190509573) (lf 6715317483540607893520) (lf 1071986461069115472) (lf 46731190509573)) (node (lf 9076653869361651826838) (lf 8265105214304626065460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1044936279022436408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303352131776) (lf 134151425392676) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990878240020267148) (lf 7379409283991684235292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 1008923970718318676) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 8559964864919107715080) (lf 1827031) (lf 1827031)) (node (lf 3522871) (lf 135255768875116) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764917767) (lf 711647910458277904) (lf 882806686598234160) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 8855301933377975222302) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852041) (lf 1130534357884059662) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957033582820) (lf 78074720927756) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 87420906365067) (lf 12080930868) (lf 9076897063737167347768) (lf 87420906365067)) (node (lf 1482805) (lf 7896026214343152943150) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1071946881670430756) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 17181081620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371463) (lf 7084324422609508073488) (lf 9076897090125446414440) (lf 47830836371463)) (node (lf 12953526453) (lf 12214501430) (lf 12953526453) (lf 12953526453)) (node (lf 14564384969) (lf 1130537660042870852) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 655408) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 8264925057125391384604) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 1130493675550572552) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589652184) (lf 6789140484234552836104) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162439) (lf 1044925280483147812) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9731907719) (lf 878296495806578716) (lf 972886377069330480) (lf 9731907719)) (node (lf 26941189316623) (lf 123155906297886) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 1107970730417373204) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 828739301008605196) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6420178585566483398790) (lf 13087801408) (lf 8707836088069808390212) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 112161863598126) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610181) (lf 1130531060959739942) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805189939383) (lf 134150485868566) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782210711) (lf 8855247882485865283600) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 1008911876090396736) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 138004682096720) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 108864805060676) (lf 3375389) (lf 3375389))) (node (node (lf 3691372583) (lf 8855301932278463594524) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 1130533257969762312) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1153012773199069192) (lf 1925283) (lf 1925283)) (node (lf 3424597) (lf 8560181053094384680996) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 8707836070477622345764) (lf 90119)) (node (lf 1035927981531652258) (lf 918820091528314908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 1130538755527983112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 972852292208689160) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004101) (lf 918823944650850332) (lf 118753162035248) (lf 13490004101)) (node (lf 91276186993368266130636814) (lf 8264925065921484406828) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 1107970730551590934) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152620) (lf 1062926485121531916) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 26939175854089) (lf 1080973869248479299) (lf 9076843027138708570180) (lf 26939175854089)) (node (lf 134702322458773) (lf 8265105211006091182126) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 1098969578946330662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805122822326) (lf 9002749780780306956310) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12416376969) (lf 8264961079325340647440) (lf 12416376969) (lf 12416376969)) (node (lf 2056371) (lf 117660629778496) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 17181139024) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 134153572876356) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 1098969576328527910) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 7895981169550786134046) (lf 7046832165) (lf 7046832165)) (node (lf 14430052551) (lf 882790748511567884) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 9002893888271801679880) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 10603749406) (lf 1099008059235991600) (lf 86321394720907)) (node (lf 62125695688749) (lf 8265006130714777223212) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871749) (lf 15570526312) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 8707836057283482812428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 1597524) (lf 1153049061244076102) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 7527172400960118521908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 138004682096688) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056435) (lf 9002983967960930648086) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 112159850332176) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 131954818023496) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1108019656671526939) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 2097232) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1107976775717748774) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 98966650126366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 140747891376140) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 140746615816200) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 864786796906020910) (lf 1044936275599687736) (lf 7526974222789667537028)) (node (lf 62126769446929) (lf 8855401020266358947884) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040648847) (lf 828752501791981604) (lf 16040648847) (lf 16040648847)) (node (lf 132507124990184) (lf 1153022669206519822) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12147925139) (lf 6346391609265000529936) (lf 140753998102608) (lf 12147925139)) (node (lf 3825655861) (lf 7527136373262611120182) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 891820488761327684) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 11140726822) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399830) (lf 6420241642551826022428) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 16107044948) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 107761266884616) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 17181868148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 89619862028304) (lf 1098979471933243440) (lf 13355786375)) (node (lf 130304812884133) (lf 109961766567966) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 1130493676355878932) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 9395896332) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 13087719478) (lf 9002902928456405270596) (lf 9731956871)) (node (lf 64325255864357) (lf 7896071250339426730030) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 137999849750566) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852433461) (lf 891794094777827348) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 8855211853688846254096) (lf 14429642899) (lf 14429642899)) (node (lf 499739) (lf 131953610063926) (lf 499739) (lf 499739)) (node (lf 761931) (lf 138001997496390) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 16375513136) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 828747552714588168) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 8707601867903835865096) (lf 1892581) (lf 1892581)) (node (lf 3342663) (lf 7969822192339821985828) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 8781695104366632828964) (lf 1204357)) (node (lf 3288653861) (lf 1080949679992766492) (lf 3288653861) (lf 3288653861)) (node (lf 125907571875973) (lf 698139315498287116) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 140746615554056) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 1080949679992627228) (lf 135247849717808) (lf 9597722763)) (node (lf 131403384971431) (lf 7527082324569524437036) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 16845684774) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994217999302828) (lf 8560117989505461846028) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 44531361882121) (lf 112163272949836) (lf 1153055658179723332) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 123156980039726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 101165472088112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815065) (lf 891795194289455126) (lf 7986815065) (lf 7986815065))) (node (node (lf 14563844233) (lf 8265006115321614434320) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150015983770) (lf 918844280784126024) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 1130534362850115672) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 118760544075846) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 828753596270444582) (lf 4630585349)) (node (lf 3825606665) (lf 6715398556030482104350) (lf 3825606665) (lf 3825606665)) (node (lf 118210990497927) (lf 137998105182220) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 7969885227341442498568) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 810742501865848876) (lf 140753863868464) (lf 112710479093899)) (node (lf 35737416622097) (lf 900814489111822380) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 15973179502) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 90169483231246) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 15033172035) (lf 1062968266563715152) (lf 12013707411)) (node (lf 135802102669479) (lf 918833285667848244) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 17181138992) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914994659388) (lf 101166076067876) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10478020865789331144716) (lf 8855401004873196158992) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 13690896460) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911)) (node (lf 3277107) (lf 135254426697816) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1105927) (lf 3441021) (lf 9076770953051996094502) (lf 1105927)) (node (lf 59926403964941) (lf 8264961087021922041886) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933703852101) (lf 137998239137806) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161865) (lf 8707908112678497615880) (lf 7584161865) (lf 7584161865))) (node (node (lf 7527046286980976582788) (lf 11678277678) (lf 8560262128882793775160) (lf 7527046286980976582788)) (node (lf 12282405043) (lf 131952938975276) (lf 12282405043) (lf 12282405043)) (node (lf 130856783528078) (lf 891802896575283236) (lf 130856783528078) (lf 130856783528078)) (node (lf 7986913395) (lf 90169885884436) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 7084261372214724771856) (lf 9076843038133824847960) (lf 12147925125)) (node (lf 4362543157) (lf 7527172402059630149686) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 972885282054144068) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 130853024677926) (lf 3350935) (lf 3350935))) (node (node (lf 999886538786652302) (lf 7527046286976412385308) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 127552476479496) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522881) (lf 8560036937906308562980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 1008913528579162128) (lf 107757508788272) (lf 11208417415)) (node (lf 1062952877763674276) (lf 112160789856286) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147913) (lf 828747553519894548) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194637) (lf 135249326424076) (lf 7584194637) (lf 7584194637))) (node (node (lf 96217938911371) (lf 105564055699520) (lf 1044942872669454404) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7527172397661583638574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078722576) (lf 1130511269750145062) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443654324) (lf 90170020102166) (lf 16443654324) (lf 16443654324))) (node (node (lf 12282159239) (lf 8264925050528321617936) (lf 12282159239) (lf 12282159239)) (node (lf 11584834534455200006170) (lf 109964048269376) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 680011) (lf 1130533262130511942) (lf 680011) (lf 680011)) (node (lf 3375377) (lf 108863999754296) (lf 3375377) (lf 3375377))) (node (node (lf 125906229502117) (lf 7896026204447548293148) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1130512367248523272) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 6789149491433807593480) (lf 1876131) (lf 1876131)) (node (lf 3457357) (lf 9076626836764408348708) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 9076897052742051069988) (lf 1204359)) (node (lf 3825606695) (lf 117658213859356) (lf 3825606695) (lf 3825606695)) (node (lf 1026930679425286276) (lf 16845471756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 7969822176946659196936) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 1071975465952673840) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 98967589650476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 13154607172) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 7969876222341210996748) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389090457605750796) (lf 13690830915) (lf 1071965570347958342) (lf 10035389090457605750796)) (node (lf 31339772698647) (lf 8264961099116549947444) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 138001997414448) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597305) (lf 140747555078166) (lf 7852597305) (lf 7852597305))) (node (node (lf 118757323341960) (lf 900799095949033488) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362575901) (lf 1008916274136907848) (lf 4362575901) (lf 4362575901)) (node (lf 794717) (lf 1071984265065775208) (lf 794717) (lf 794717)) (node (lf 3326245) (lf 135253218738246) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 1153022670817132582) (lf 4630683653)) (node (lf 10920940896786848202760) (lf 8264925058224903012382) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 8486466154191170060422) (lf 1130531059214909452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 9076689871766028861448) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293082253) (lf 918828892922937388) (lf 7969876246530466807864) (lf 95118293082253)) (node (lf 3288702993) (lf 8265060173910305767468) (lf 3288702993) (lf 3288702993)) (node (lf 1062962225558880396) (lf 16510050422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722499121) (lf 130851414065166) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 5829873768000938803216) (lf 1071984262045827152) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1008905279020630068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1130512370469748792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248944352) (lf 118758262374436) (lf 17248944352) (lf 17248944352))) (node (node (lf 103914386137229) (lf 131951059927056) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 8855446073854818779212) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 7231799291609604079624) (lf 15101321431) (lf 15101321431)) (node (lf 3359031) (lf 135255500439656) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 9076897053841562697766) (lf 1543626759)) (node (lf 59926403915789) (lf 864777995511398430) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 1044920335231418382) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 1153049057083326472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603750411) (lf 107214463991860) (lf 9003056044246666379320) (lf 25840603750411)) (node (lf 16308953267) (lf 98967723868206) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 1130531060825522212) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880275) (lf 118757188632596) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 6420241635954756255760) (lf 1153055659521900632) (lf 30238650327059)) (node (lf 106115288719541) (lf 112162400469046) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210438565960) (lf 1062957274601717828) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3514795) (lf 12348489776) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 7084333436405832597532) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 10402988040) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942040) (lf 17180983304) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227973) (lf 882795691481890852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1107993268392067120) (lf 1122313)) (node (lf 1062952877763625100) (lf 8265105202209998159902) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906121) (lf 1044920335634071572) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 7305649320498383061004) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671480967) (lf 12885426211) (lf 1107993268392165444) (lf 10671480967)) (node (lf 134702591025331) (lf 109962840309806) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 972868789379727398) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 10066984982) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 7379508356586416799760) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 8855355995265201438784) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 138004279394384) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 134152767569976) (lf 3277077) (lf 3277077))) (node (node (lf 1026919682161262724) (lf 864776895999770652) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 1130522262853320712) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7969741112153366380552) (lf 1892515) (lf 1892515)) (node (lf 3244369) (lf 8560172045895129923620) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 882796790993518630) (lf 1335435)) (node (lf 7046897703) (lf 6420241643651337650206) (lf 7046897703) (lf 7046897703)) (node (lf 12027664485213765386246) (lf 1130494775330652172) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 882780299124572168) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 86867056287774) (lf 1071984262045827120) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 8855256905078282829868) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827885064449117683724) (lf 1269840) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943791) (lf 8707754992490189996044) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724123619464) (lf 123158389325908) (lf 8560262136579375169606) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 864790090139303988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 127553751547952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862825528) (lf 882787995705966614) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118759605043336) (lf 109960827043856) (lf 118759605043336) (lf 118759605043336)) (node (lf 499765) (lf 8855401035659521736776) (lf 499765) (lf 499765)) (node (lf 6241820701) (lf 140753058881640) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 15838576720) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 891803991053746214) (lf 11074084997)) (node (lf 11611234443) (lf 810734799982854174) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1098963530625744908) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1062924286098538504) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 1080971124496269356) (lf 7969885253729721565240) (lf 112710479093893)) (node (lf 62125695672337) (lf 1008900880974118956) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040681671) (lf 747687708499165220) (lf 16040681671) (lf 16040681671)) (node (lf 132507192107241) (lf 747675608838094862) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801187861) (lf 7084252365015470014480) (lf 140753326932048) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8855401024664405458996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1130531062167699512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303352131776) (lf 135250937036836) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990895282651873428) (lf 711654508668895260) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 1080981565829988436) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 90169080578056) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 17181802604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 783715955024183312) (lf 101160438923312) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 105563719991326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 1098963530759962638) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 90169349013516) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387275) (lf 12080144436) (lf 1153055657374416952) (lf 96216999387275)) (node (lf 31339638579221) (lf 8855256906177794457646) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 1130534359360454692) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 738671705970737172) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 7379472327789397770256) (lf 1153055660595642472) (lf 47832447049751)) (node (lf 105565532897460) (lf 8265105215404137693238) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101272265) (lf 1107993270875504708) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 14496235568) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 95667980976156) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 747682759421771784) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 7231862342004387381256) (lf 843877) (lf 843877)) (node (lf 3211591) (lf 1062939679261065252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110510650499207) (lf 783715955829489692) (lf 1044943972181000240) (lf 110510650499207)) (node (lf 61026184060967) (lf 131951999451166) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 16845553686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057823917) (lf 882782497342357516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187857) (lf 918844280247222307) (lf 9002983993249698086980) (lf 1187857)) (node (lf 134702859493557) (lf 963865983540953134) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 1062940781927301158) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805928259798) (lf 135249997512726) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7896026205551422750854) (lf 98965710602256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 1080969471202066496) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 134150821412944) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 13153992772) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120685952352403462) (lf 105563585773596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 1071941932593037320) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 828737101985349640) (lf 1990851) (lf 1990851)) (node (lf 3539285) (lf 8707755005684329529380) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p33117 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a12952c0ed02454a8e3bf878aa47f131c09147d5a47e1f52950c1b702a54a76025929ca53f18f4901529d88e2105a94dc57f09654a6631f8837252f17e435152958d0e4a4e2fc86eaa45b0fb430784fd080d14f61fb8469245914ee29d857d0a794a4636986210c054a3e27f8406a5130fb402e843f0a32108c9448160a51b0384090528b8c4248ba410c3f510414a2618987e2884718c428c8422867b1914033843686770cec1bd833ca50f00ec08c8706a50b1854330476d90761db23bdc52b086d0c4e419877a861f0c4c1b9830ea50716f42138534a3b701cc8ed52818b72176293fd27f25023ce41148f74a50308b411a8f2ea4ff373c6e2822b1b7d49f60ef804503e11bd61dc85b3241d1bbe24284ca8d1f1bd42f586ee8d171a3c2f4868aa4f7168405092130ce6097493cc8510f4f20e43d3527789a2132404a80fca4eb08ec1454ea9811e0312749c0f1004d3a3e1e383349d1b3aa47468e931d1d49ce2f385e90d453aae2c084ca9d533aac75487171d493aae38d87191d553a4e38a8e92a4e3023c07e526f8b7a163a383c08f01911c0e38185f30e0d49b6845908d0d4e42228d1c1a72346163a106c1e10c8e0832935c5a7242949a61e191eea4cb15cc93252678b721754932c577099117761fa85a7083107462e081d08bb717742b985da8f7321043dc526387ea188420c526184de09dc11f80c683a70f2c0e941c1834a070292fc3c30d4549762dd85d4a40f023c06350a3a40e428a92dc1e3047e009a92cc3c307c1495e0738122a4ab006430150dd8c6a10861f7842088230fd420850d3a1ba1c5c38a90d2a1bb437438d9154a4a70fbc02f8422a4a30fd40208418a49f0b3c1c7524d8e1a1c2c867524b83c2190c30145258266149427d524988ea196a923c5b90995491632180650411490e0308092a4831b943718978a47f211c3ae523d822239b291dd2210fe51f763ee88450eb548e669592378e1234b291acd810e12361263dc23d052d0b966a182e518f548ce09f86e318f548c6282884f0ffb21043fe522f87ea11cc916c041082d48ae30187270dae163a914c6370cb91b5636a86ea8f2b075c3ca81eaa44f0edc1e9484b8b4a489c3a8c84b0ea220542e452278b4a1caa912c39707a920fe42787210ea71d4c41f52238b2e1caa202c3ed080910761f7841ca44321143ee521fa43e48847a5820f1e714886113821b1e55487e7968f61042a3d0a90ec57b0b1a12d290dc6370cb5486665b8ca30e1e329a90bc3ed0c12114420252158b721752049c23d012603f2067c0cf0222040c75a40cf9cba042c73340cb81960034067518187924602907d20f0b9147ee1db91faa4270e8c3398730a423172c907c3d70acf206c40e87cc894b069c0e8449f893e159c252520d8b26153c2e3520b8a3e4826402878c87d7077c01f8623060607da1f4c3eb06e20fa23a4c04b08251d1e00487490e8d428e84990630e26428a903d20720c21c4484d52078e361c3c83452058c2e1042901c1e1065a082a900c10f1eb947fe19c82cf02a547f616b838ea3f70e641eb51d587ea077c026802698bb187425584188eeb211c3ba4831908a20c262dcc5d18b6163a3edc625009a10523cbc8110fb51d3e3a78796812f06ac04b4809906620223c4d1d50f1147e62d38793890a12d23acc7930b961d6440f51f1a3e21e228fbc647041547d60f0820ca2d316a48b451f381f60a728f8c857102547be11e829ca3db131c7c651eba3ae172a0e9c5c1034e03ec0e951d3834a474a8f4c1e10c9208328f3c3ab07cd47963eb876790761d9a8e8c1a523a1478e3ec877790661dda8f0c6d30dd5477e2d384b48f6b1d643da51dd908e1f528edc6490415200642b8800a3b31dfc40a47a5909a1e928ebd1791029475642b8848900b1d4c40251d38b5647461d581c08f2b1f6c4088794a39f0ea48da48078faa211c403516b8b5645aa3c0c7b310821e028e6c6e5073e1cba8e5c7b31082213a8e4c23d0531471e31c865aa38b179c38046658cca1c5438b8f728ccb3dd438c8fa88cc7198c2f38664a3873ddc7d6871b1f6947063ab8852a37f026433691b4906f18fc38047558eaa20da8cbc3a1232d46f68bc91aea3770ea41f051af873a46ba8b7c35d22dd46e605f81c0a36f078c0f2838ea36b08f413951b38e1a1c2c7b951b18e161c247d451af8b4a46b6372872ea3570ed48c251a9a31a0f528d3c7c70eff21343bf51a5a31a0f4a8d1c13303a146861fc83fb0b1d467e2a384f30a114676279851ea33703040f68274906b20d435e51998ce209728cbc5a50ce21cc28cac2cf232708f41d6838ea32306842d281b0a31f0d4437283d30e5a46368bc87c6a3170ebc0a681bea3130eb4139518783fa3d0a8c2c2cb0645460e2d2872ea303069c0b581d09043188420b4799908a1e623e7c7590f9d1d163a288210bc945fe0b7819c8f5720e43d547a990ae1ea28bec12d004d45ee0d381d2906b20d48bcc84d109545de3e2917590ae1e223c8c81d0f2145ce04c8272a2e30dcc19b516f874e0f828b6c3ad04dd45ae0d280c322d30ec40e04785876e0e5c0d082a307ae02743e681b30eaf1d5c3c243db822e0f663bf884d0ee106fe0d281be86c30f6c1b083d8a2cf06842cc83970361173e0d185b30772071a2e6c5cf0ac61732335c66b0712163a8b2c4890991) (ReplayFast.packedGroup 6 0xca41ad8eef026e015c8d58f3316d63b84802900b23ee3fd2532cf2f1e7208c479649999e6a133417e930f1332299406a932515e62e7434e84e7173d29969928a64a01f019c19e8827201e064c97f8f2ea653133c242931f8122031a807c067104e0cf48074fe78d3a198a41ccf3510723f9a985c6c30cb54c16032808a907320e498288470076104c37785b90ac14c2616a813690734c14423803b1e6a4c4c41c5305908e00ec98252fd8a062e3a423ce5f1e6a4c7c42381931fce4bf479884951e6a4c248ca87930242265297ec067104e20cc9914fe79fce3ccc21d8f309fcf019c4138f3108a23ce23a5c76d0e95211e4238eae9dbf15fc2ea48479e6a3f9c98f88471dbd3f9e98f8fe71e6a4c24423812125f94c0e3fb87d69fcf4c7c9488067067a20cc981818d1fcd4c0e7778f3700ae3ce47678f311cbe3cac3e8812900620fb404681d92615211e4238067104e4c0c7fa845120093b7e79a9309262e4a44090899896d7145420f8b6b173e1f8c1618313256e3b7a993c5bb039d26664cc93259e663cdc28a8eeea63f4c6498f53239e564c86797821f1e714c7e02091952592104c98ec61d25c94c6e79c871b1e5d4c66020930580ce4c1298bc067104d4c5602093138c2e4b22988c487012d33466678cd10b1d28ee1a6835314754c3e2e081cea61b125420245df8bbe1012985c7430fa54c2675781051cbd4bf64cc82fd1336265c2a18f369fcf4bf47f3530388b6113c7fb5291a5224c0a983c641086d4c1621b85e725914c0e0c38f2ea01f3ce479b870f1e7d3fbe35c86b1201d3f9e7f38fef0e1e3fa2980c495242d4a460318f350312060497e8827099a4a4431b93010cbe1b0c7a053019d9e3cdc1a086170c2a3cc41878f3d09fe0ba459452ff9e721c4479f52fd9e6e1c6c79c52fb8afa161426552bb8916009a948cf3708863cca947d24d0cc549ee0538026a49b1cd41f451c38b7645ea8dcc5a9037920e641c8ffb088a40128d5c3f5004e02ac20951998d86198a42bd2150b724bca426c6430411211e4238ffb08763fd2423c44f08863fca422c5b90ddd21063bb8008907717048bd483988b6110c7fe48338c9210da413c63b086d0bf690a85b905f920961d1927a8cd71ca4335481d87464662332c6652385206e35592ba90230fd4948442387de108a407c709249906c60d081b0838b068c0e241c983460722406c5ab237107ae0eb81ea836706840d941b5834206d20d7c1a1035d10061f6840088070fb4201440987da1022405c3432355072e0d181ca838f068c0e341ff83b207fa212c3ef08491f4622a928e8f7b1f443de47878fa21e1a3f8c81d10351f0e40e87f08ec31f0c3b047e590221f923f7c8390fdd1e8e41c87a28f6721043d947a190821e823d6c84d0f590dbe426836e8fd721343f547af90ae1eba3dbc8570f6d1d36419874c8fef20ec3fb4765908e1d92166c84505991d0e42287428bcb209c2f247c1904a17922b8c80f0ae11ebe40585708f5b20342b8436f8f820dba166c7ad05991d363d782cc80131d34004474b8e9600223a1c74300114a5630d9294a5f317e434352b580b24ad297bc5a924b90cf61fb833ca48b0784922452587f6149286ec05f21b91d261fa8748a3770f0c8dd4c5d87ea3172902c3f5240945a60d29168826f06a409b46dd8e4e1b72123c1e3048d08260f08208840f078410341bb834a06ea0dec1a50379070e0d281c283f3077c0fc41f783be07da0f9c1df03e507d60ef81f4840b0784102441387ea104a20cc3f5083110de1fb843685b7079416d44fb87f613ea0f8c1df03e1073e0d381ce83ab069c0ea41cd834e07328c1c3a5230510561fa8414866701bc199482b8c8a20aa94fc06f253d47a603991e88fb70fd43ed52f5804e17d4104427782c6009a138c27106ea09da979c577099d4bc634e86c6a51f00dc94752ef803a0312976c0ed02414bae23683f70a520cf28cac57305fb15dc26542938c3a0bf2147c3c72329082e03281e1248a190c147829304154ba603292a88f3f1f0c3cf420b84164b9e194838ea5cb121425c52898c7e1bfa8fbc12925110cce0f0833323ed4b8e2c2853ea5c307841978647040d4b7e24284c8a553078495447fb909a1fea947c3ed0c124a3a96ed1a707a14b6e098858e880f0fb420352d98c3647828edc1e123b54b5e0798026a3b70cb48ed52a98c8e4aa296ac6690d094ade09481608a6314c495b477b80e21dea262c4c50b1d20ae1fb80710a6610da268c84710551336266857f09a11da64228768a5770954306849925754a7630b929c882f0fd402384168f7f215c3df836ea55718ec95552d38da61bfa344c6130cd21afc34452d185d2140c0a145df8bbe108220fc3ef083d4b3e0f091daa59b0ea413652cb89fe265a964c3f5082d4b1e21092c581b61db43f046998c721972122c65d0c06091434c829ca5870f0419a92c186e60f8295fc63d08ea4aba3bcc03709fe04a420381610fa612b6422877885fb0fd402384ac85eb0bf417a838ea57b121426752bb8cce19d20e8c1d124e11dee31d83f708d61dea95cc5f50bee009a256c4af082912a625684a90b1d4aae30b92aaa56f14bc2c752b58c5e1082411c84710461792959c1e104154ac631d8467255f185c33052ad803a0332955c4670cb54aa6197820aa53b0fd494e52a7a526)) (q (ReplayFast.packedGroup 6 0x17529fbc0b327ed4fee1a782c307a54fe6777833aa7ef02a401353f581c2025a9f9c2cf06194fc639c85da891f1ebc3fe848f0a094fbe30e92c8a7db1edc37c880aa7d7469439753e98f6a1ffa9f3c2cb27cb1ba49e653e387a64f868c687308f871f0c24d53df817604928b4c5a922d14f760aa8196a2d345a40df8043015a051401353cd873e4f323dcc7b90f194f6e3218206a7b316a40df53d387624f4a9ebc21320494f563c387fea7a716a49bd4a038aa2280a9e7c0b7037609cc136814b279d4f4613693cf8c3e07da9e6c2ef0f66213c39753cb8ca20b1435e53c9874a16943368730a78f053418653c587524e429e1c4310c054f0636f830ca77f07f419053bd816e06ea9ddcedf09714ee62ad9214a76f01ac01353b58ab64ece21981710a7506e627d81b8a7631b8c3728b2884f709ec19053af8b524e9a9d6c8530fe2171a9d5c681017609ca9d4c59d23994e9e39a9280a74b16ec8c0538587964e129d1c54b0b994e860f3826ca73f45e48e6539d8ad214129cdc31127330e0c13753978b3a1b8c39744a18ad612829cac6e323054e4e3fe8504a7230f0c1f3538f87860a729c6c5a91dc14e2e16587be85c70b8c12f53898736166c0519387827e06d29c2c0e923854e0e31e8206a7031fbc3c147c38f86214a9bfc84f0ea61c929bec8510fde12829bdc0b70381090613682410d094de602481f0a6ef18640f953758b5247429b9c1f303e2179c0058208a6e316a40e0536f87820d6c1f2536d8c324c5e01f81f4a2fb11bc98b41b98086054c0d281b90b1d1fe6034917c8a1b1ebc3fc850ca6d704bc16d4fe580d63f92203c503080d3bbe0358eeea6d3010c9508153236e49ea9b3c04503e94d560249354a6cb002c0fb52a180864a829b1c209051e4aca901c06f24050c1e0248623060e07da4d7c99d084e26ba28dc8030a354d860238412a6bf18940268418a6bb0f048b74247848e0e3a9adc625009a4b22293c5270a42163a990c04d26414d660258820898b130426253578fee1d7a9aac61926a70c040fb53518c2a196a9a7c61108094c36308930ca69b0b3c19c534b8c76119c94253498c7a186433053478c7611ac33053458c920822317c62f00aa00ac08787dd08414d0e21c86608fbb1f7403d532b85f64caa3b1c7430ec602929a0c62303ed4cfe16783c706714cf62b98538a6770eb48da53398c3211bc31d8660a66f059c09b533582ca496a999c03f00ca4c82998c61903e94cbe30b853ca65b15f42ea532b84ca07c2985c63726154c9601f8270a64318f430c931ba56608240fb828f03e94c0e31281f6a5ff0ea41f092c586fa09ca95bc62503e94ad60208412a47700fc0f8522d8b7a4af28fbc06708de022a8f2c5c10949402e02084750115400e0a683af0b5606fa25ec5c30e7d12de25b85770979400601b92fe9ffb192407682089ff71a043634ff38f2612142b984c89fcb0a547ebc64323e93bbe14a884c9dc713e436c81369d5f0d6c1f0431386263aba1f1c3c107c53b3e01a84950bbd2dae2e487ad1029177e27587f50fe6477491085de9013016495a828125891f8e16783088c63191c10444e9853a0e0c1218027026e0ca62be8585099d0c4e2748065065210e4404841b00b23b8c9748f3f0c6210843f1831316d611dc31e929f25664c947778315256e06347674b6b96d6064c79b4ee39012106c27483291e5e3b8c23b8f370e321c4c8054ee39e5e3ce438887171e7e3b8c79e4f338b0616342654f3188361332765c5f10d09202627483291d963fcc79883fd0c9a202423c81931fca1c4438b900320023b8e32392d29d973b2c7718f329e633cc47fe84771ff53cc6236846f20092026404832896d72dac79c4f05a01e12547fa4ee3865211bc79c4ecb89d219345b5d31b0e1e4ba479f4af3878a0f9a274c4e91d5d20ee306808d006a095405291e5080920262368f3689df0f1441d44e99e563cd47828329011210e45b58193030e0634277846f08ea3ccc79b90dd0fc620243f087f70fbe47742748f30907318dc30986bf0cb913be277923b260513be5b581931e6e47dc9168ff704363f5a274cf35135213a427784930d4a20e42ab84cd09fe48a43098ee2907314545798ecb0c7220e432e49a98a9615444d452178926485a981cf3703264c82980d2171feb4c0c2754ff39fea11b47f94ff59ff611a47fa51f7865215041fe84791e721c543878f3f23ee3cf291dc41b1e721c3c38a900ba0161332916c32908d23ff43878715245a400a274d0dd247613a297fc4ff08054a46309865ca017402c79f52458c3a1062805d00b1e793fce2398ff2a45b400480584cca3ef191496951ab8b4e12ca807c0352601402e3699288880f183c203474b8e96036a784c0411e0f185c20a4f0582163cb25cfc57f0bb1211e31c866086530ca40c9900f108e00ec7838f0900fa3c145cf4f0983264c145cf4f0783262992781c69d04113b861d581be93330f140e6432986523aba41cc6170c2a3c0c783803724590ca6194900f10724a444cc807d1dc23c1631e82091fce1332770d2911072403c1948b9f031a3ccc7778f370a2a133431b8b95250a3b3c2808f3c973f3cac5b5cf2f042e3cb2194c3291d5d2bce78285131e110ca690f92911072403c0328999108e2994974818d03c200ec26692fb0c864914959869d062a) (ReplayFast.packedGroup 6 0x2aca0f9c24500ee35e412a8cff06ee0e24139858d035215ec0d591d50092186425d822f0cd607cc10c8ced18d2341c24c8503156519ae10c8ce8848b08bc0f58637021a095467f801100260ddc1c4827306fe3bbc104874f0c3219ac2fc8244905f126441d474f9dde01dc1bb838904e616342bd84b9023e3cd424b89608cd73bbc31b8013035206ac8ea8619249619ac6288d3309324d0c41d466b870a1624954882e83d733fc008801306ee0e24139858d0b060dfc2bd83850b1219ac66c829903d60894119822f184a1d3c66e8d9712ca3502612c3850b12306461a8c2512cb186431e92a912c91d3e2bd858d19fe160c2c4866b07120dfc66c829903d60894119822f0e9e12ec14e837704e60434a49825501da25825edc82d0f2e10124b2c603105f07cc36e474f8022004c1c28589009a306466a8cc70c7a185c95486030dba4a149a58439199e18bc79a41eb87120dfc66c82990af6160c2c685890cd633fc0088013070a07ac3a783fd17b6089c1118bf917ce18f430b92a90c061b749a584c88e9f07ac5e8825506ee0e24139837f19b20a742c6857b09762fac24c80ed291e25820f5c38906fe336414e80ed19fe00fc61c857b0b1a010425d8377071209cc1bf8cd9053232bc0d285830b1207ac5ed8c27044e088c6a98d3325d24a7c0c98d5f1906353c29c851713a62ad404f896483d70e241bf8cd919fe00fc61c857b0b1a010425d803d053209e4014837704e607ac60c849912c2044479a41eb8d56088ca4981ea8d2b30fc188850305d62a420f5c60d0cce06944e78675105220b441788310f2e1d3c34a840903d6189c316813f256631bc1978c7ca91f2f440888bf097b7523c026804117b5523e5f5803f1995340e089810d1859336666c8c891a0633646bc8225044e082431e8bf8a5eb16cca384d03982a15ec2c68cff008212ec1bb838904e633646578c3900821aac97a8ccb09322a0c55c827f1a0632fa97ac041044e083c97a84991aa6348c67652f595060aac041896099b333646574d238c7a082266cc57b0b1a06ac0d491d5097633fc01f802906ee0e241398cd917a2086460e82090c7a08cc61a4cd98d56095466c84990c1a206c5418ab9105a09fc3cb84051a062f7c2298cf29a07082431e86c699b32fac10c8ced041218f41198d5298b7078497a4c3998b6523c61c4c5b84a2095466c4c4b98960a0413e8d02989716342c1857b0b12312c13f8c5a99ff0ddc1c482730b1a15ec67f8d231842526425c8cc304ae525424b8d18a9330ddc1c48273292306a40d5949899ff33fc1bb838904e652442c6857b0972526c60e820f043630649988c34a93706a40d58255292a524c24b91d519e6083c79a549983ea077c2f68026a92f0ee41ea5495835206ac45b88b9004d524ea4984970926309aa49cc2d0932352a6bccd79041e08945ef4d79997e08645ed4d579aae089c10d8cbe9aaf33541078cfa99ff0ddc1c48273292206a40d58cff1aae009c0ef820f19b1355e1bb838904e630e42c6857b07ea12ec6ab94931af23362a49c5ed03e952462c681a90af606ac0f0802707ea17b425d94911872524c0fa8cd8a9270fd46ab8d7984a222e424a8d78a92315ec2c683f5097652442bd858d07ea12ec12988b92926309c2498c2ca9270fd4a4954918bda0fd4a4882551172524e24c84971a9552460fa8c18915b06a40d588ad1156009aa47c253183107ce18181f28cfb028c0d946778cee19f4301548d87f60fdc29b417b83c6078414b417582ea05ec013548b84860a72a44c3f507f212caa43c3c90b7e05f425254858b622e1aa41c5f30bce1bc2a40c3c902d60732a3fc5bf02da073aa3ec5bf02da12920bcc3c902f20732a3dc59928d951e62cc946d23b21722a3bc59928da47642e5442d8cae10b423c54758c424d649649473817e070aa38c1c928df47c42e452e38b7a4b8c269546d874202740d9546b8b66297aa34c43b08a6384aa33c68d0d8d50562d0937d282951963e383d2a8c70534187545f8ae615dca0751cb872a0a8ca2f42f1a3960bc214fc5bd0866134a14dc29f06fa0a6aa18c3af28615186076869d0539484e2ca93ad2425517e11d825ca8bb03440e5545b82e20672a2cc61903f1515e8bc9394a8ab16a48c5425b8dca0e8c338872d109e21443d987a704b5514e05c81bc84971b943399415231e212442787bf0f66092aa28c7350bb51ec63db87b0a89f191c103544d8b2e4732a25c23b054a2092a24c6e905dd511e0a2944589ee04daa21c4330ddd5066a0c8af6a88300f4045543f874e0d741f2543d80d60812a1dd2cf099950e64158833066d5036a06884ea86f1ecc1765435873607a41a982f0a867122c04b5431829a06eaa17c61f03e94f0609c93c0a85b0f0c8b752978be64a5aa15c5a10e6150a62d49214a6d71b649b55427907e460aa12cfe32152508e30f81f2a84316a4940425b857207a412d941f86da0bb2a0ec5930aa2171aa0dc0b923a5506611d82a704b9505e0f482eca82b19cc2d08732a82716849095411890a12ca125c36d04960bb2a07c69d01da133a3dac7b5108550363fe8508a7eb122c9fa540b84023a3aa04c68f22ad19e633f86790c05501e04181249d5f0f047575405847a03b414b540390aa4e52a00c2cb068e4f329ffc3b1016e06ec0a2814b00fa496c9e753fd8b4e))) (q (q (ReplayFast.packedGroup 6 0x7cc34480290c86082413c8c91182a0444348813b03c22fac0fd82451a8e100c3158059184909160d581a90d1207841228027192200a47778c15022216342bd813b17d612d424a812110c9091664881f30d720214344813b03c22fac0148839182a0444782824490ff3fd480747e5992207cc344813b03c206a40d583f7004e00fc1138c88848b00fc4d741f3810a1a242c6857b027607845f584b5005220e47778c91182a0e240d483770356354c24a80351e660fdc013803f007a09b466a8c7704a218440f98245155a113c6c4402990fe04ec34481e1192206a40d580291aea1f941fb8027007e268e1138f34805304ec34481e10b1a06a42c181ab005200fc4d14029992204ec344887f005216342bd81e117d612d41c4837706fe09b43f29345053a2c9c4d780ed03d526be6a982271995268e013890387ee1322014c249115600a44d748ab807e5242014c1e117d6240c0148451186a094466a402983c22fac48181a90356268c45583f7004e00a4593811104a2125466a8fef26012c9e60c8227186921fe2c6813b0d1202142c186130c7a21fc26449af985a094479a4903935e309a003c495000d2326362865c8f2b32241118c948d1304ec648808512061a243f28d570c261e5443fc46f0cc11a263448c9112062f545e8887e915716342c1857b0b1230ac1288cd090ff16342c1857b0b12131c66882271ad51a261bb8389120609b4648808510fe312c6ab858d0b061a2435f921d2556132a43fcc91164e0dfc1c4829717aa0ddc481826d010a16340d2858317be22ac43f82510146333c464921d099e31d46ab4bdf82762f7c5f5c1a903560fd4020802697bf32441c48377120609b4042858d0b0615ec25a8d570d12133a593c903164e32425eac41b120632443f28bd11aad2f4e21d8d5297a302141bb8389120609b409d86130f2a1a2435f924924392c9e60e820f183126be1288cca9207327c0d581a923aa16342bd84b503be04ec01f8027135e324460a81ab0352077c01f802723aa325c24a843b1206323410d8217194e325423b93551946318c27f890e935f0fdc64d49a388361f92052c6bf0d09001e21d803509d63b3c3fa80070eca02924b2c6130d7e486a09dcc9112ca268c09d88ff0109100e6ad840318a523fe2c685830fab20e426444039dde33b209dc58d035206942bd81ab186a2fe46ba8d6b0056340c22383ef00aa26bc3ea825119aa077c8ea84b508fa354c50088ff1206026c013804918ee04ec3ae807a827747743a3813b08051f5661a8bf91aea35ac68189af00aa111c015858d035206942bd81ab044a33540ef91d5096a11f46a98a01155a240c013804903da31dc593813f00f61f5420149af835206ac24a8d5323aa089466a49a392ca329c0428839010a184c0d581a907ee2f4c0f0802700521924648858d0712160c1bf857b0b124ac425a8bdf23b64d149a392a9053a14e44138ffd1346340c4d7865d0d8a361a4d7c43917a2356c6a78d5f19061ac428b89af0d8a358a5e8cbd1186212544d34bd188722f446218da5190e1254358805109d64d5c03d4bd18872269c24a8c3d18261ac428b89af0d8a311a4d1c5830b1214e42c6857b096a2f445f88beb17aa523c5fa8c05092a145c4d14bdf992202145ef8c690d8a08bc6a24c6997a61924948808497bf02143098bd30c922f7c32e4bff84da1a2a5f3c8470a712f7e3628c0897a731a45ef8bf117a231cc0428613192216341c481a906fe15ec0d582171af22f9c8ea9355268e12d45f58bd317ea125427f883905322ffc13f8af898d302146398613192216340d4857b0356340c10c822f1af230746798ce923aa4d549a384b519da31a467b849509fe04944d04c758d7e4aaa639c96519222fe410c8cfa98df08bc69e4c658c7a197262ac37706fe0f8261fcc3f18a22574153899098a30a8c1588966987f255c4b882bd12d530e62f8865a984b02349634a838146255a4b2cc9104662f5a41dc5f90d192026181868e8fcb16342c184c88fbb0234081880888471f74211405380aa014c0288d1519ca476c640479d835206ac95c44bb897619723cac58d0b061a5631b863b099119ae2f8868c884b1e743f2842489771b146974085810a32420f9c4390cd61e5420241eb822212544b04085995633fc1bb838904e616342bd81eb03e61a5412a89651076010425d8c25010a2a0c6a5949302222582541c2550932258415582c515061a7455c4c258af6010401e858d09761a5412a8c2509322ab45598c3918ea113c6394c3989fe328a612c041192d20ee1bb838904e633fc0f581f310761a52607c08d0206029241dc25506ee0e24139858d0af612e45f88497022220ea4b2c377071209cc67f81eb03e62f5c34a8041192e15ec2c68041097600f401f8255093209146328c730d6e2ae41078c690c863c0a122c03f048a021423b89611aae040c0888eef18a90916122803f1aae3bbc04180cf12c1091601f803d048a18dc9424245834a273c1bb83850622091454746958b1a15ec5e88041007e00f425d8c391832089c61a86370d2a524c4b28477250925966078c27186213fc5594695981e30646138377070a1a523a7cff5080907ce60a858d0af612e40f9810d04aa01dc1bb838904e61d3c41dc12512c11d3e24b82331ae907ce11281f28cd706944e78245827e) (ReplayFast.packedGroup 6 0x462a0e2c1a322ea1ea40e287bea6972b3467f8a1a84ef05a413b534587323c0c1eb534380c2022a7f7c0c31fdd4cae90c9190a63b0eb41c7830903da496a4eeca8719fe2772749c0f71d254c362d2873085070db41418320a6030efc0e452d781f24b5a8c9c1a905a2464a96ec5a5074a4ab40d840f58aba0672077c0f501dd4b1e0a894729d833b04a1e901ca573079c18452b781aa0efc6a252ada382460a953c7a70f054a560f69206a4ab1bac185524980de082290ec6eb0619486e0a48151004d48668d383d6a2ef45dc1eb520b8c461baa901d177039128de1db83b9146d476e2d592e481df03bc013519d828e009a8c7c6e31f8d45a6185830d009207d255bc671156d2eae1688026863716842ce8baa838b0a1c18d81c4a1a343443be50d399fe1e1c42a939516f943468ba81c89ffb12143ca4fef8b56070a799c6df06213c262c284c897ab0a646cb829c8b1b15ec2c68bd509713c160229330904b0aec412836117563c0e3e38ecfa2f230726d2c06b2551365e03592b28e0f07040df80430e0d36268d383609b0f0aec4124d8383fa0aac7a14d7f819e398c7ae81051d6535e6169838e9aeb0fd41fb84789ad7057c0e24d658bd6179c3824d6390460c42481c3f9120520c60f782708d2720c434943d1a2ee0f4236bc6d70c05357e3758fc69ab7370c7a18d5780ca0812144c36d0511354e85293832051353e179838e9a970bcc13a4d47855e47ea6a2c5b5039135061dc81c89a7b0ec40618272904b0e64a09882510aa0dac3e783d69a732e2c687c3990582343c699c35506c134be0af8d158b6a071a41ac66f09be20d46814d0f8f8e45e49cb8bc49a0719bca154cff8b4a51b267dcc8d03ea00fc2414cf7a32e16948e0946c90470e0c13a46e18dc2208a679c6970d36180a676c3af037d33a62de84ce99cb0eb40f7823d04dd338e62593fe98df10ec7674c578c4231ba628c48518ad30ae2d88c2a97bf185c5ef48ff855e3142201c40311fd20be081882e84b70d4c12d4cdd875e4f1a317c4470c5d00ce019930c859b0774166474d83ba1d3233ec3a10cf933662dc92bc98330e9460c4cd58b4e4b92668c039269d101e01b8406999f0ec49bd4ccb8c3207da663c0452655330e1e291c299470e648c74c95a1a61c24388870f21a120360d2880c83ab17040ea41f98c3e07e23b2c6210ec9323602692b6990f11d4784483380e620ca642c3c528f9320e2ca84db0b953206a0f82588cfb168c33e4c7d8b464b7433e4c778b460f548d3867c98eb0e942d2877f22f206c49e0918298df10442d5947498d3167ca3648418b4621020eac3cb01f60752631c6450a5e10da62bd31d0969314e1d89168989702dca184c498b6216642e44c47a416071a621c37d06e209ba61ec34906c107ce046803103e530d6075811c98631704616c0eb22f530ae2a1919c984f05ac1e48334984b0a6414e808f276d30861d69399061530761cc9396983316940d947958f2a133a604c06d24e130162d581c097e34d6c25b4be78eb20722420c09f03651f862a88b688f2b49c403684c8895716542e541f9808a09a40fc4327894e12ac2c74325864e0da4192476d808606dc95692a08ed7187c13381f48ecb012c20c44bb835206ac25d47618c364a9a3afc06902fd1d1e64b8ca3087a326a201c4031aca10fc6a546958d02031a2f1c01b24a9160e36292948977077c0228026848b187402384af083101568f5873080a732ac015c4bb180a09145f387d5005201cc25d8c0517ce1f54014824500d630142c6858309a619a425d83850b12091432186952406014c11982251ad6315c6428cd507de0154083861f0faa00a461a801b001600ac046924b03ee07d41808303049231dc36e812925c209e406d876b0eda1d943a387e10ebe303c2f18bf100f612346a984390fb5014e25d86951082345468f8053045a18ac66184210faa1f9c09d8c210ec200ac03d46958d2a08d41198d0e8d2b31bc68f44bb8b1a160c34a8c0909761f54014800b2662184c3ca865d0cc21a049af842b08f53026309858d0b0620e4330846b09911f5602287d489771e545f1863d0976305460444bb8f2a2f8c25d863d19c6305630988c8897718f4309822509752f8e6bc8ce51986084c5f14c1397ce2f5a602c79517ad2f9e644822d194d2f4e30e841091ff2f4c6ba48ab82e606623eac61f04d207d23cac8ff191a01943ea8c91005222ac3ca48ff8faa325410b8c908fab064c60288ff255248640c98583030e162495485390b1a45f43ea48ff830e064c2c1858911fe1a24309846f17ce45f247fc8ff0d113016030806500ce1a242c1858d180922ae13488aa980b20e42694bd397a635aa5fcc00b007600a2042c1a9035602125fac38906ee06940d580c7019601141374bf1888210825f5c03b01152f7e233930a97ab16340d2857b0356032c062804709652f4606884ca964f012c0a949af8b4a0e9439849a3a2ee0f52420cd1f089a34523f2c07326891a266488ca704363232122c24519ca08cc67d42458432088468f41f39082050a09dc02919223054081810d189201845eb40858bda17bc0134029810a00a40f9813b107235d209dc13b0d1207cc6488245046234e495483eb1b061c246bf424583e6268c64841f382761a240f08beb03e61f941228403888a11446a342458fca)) (q (ReplayFast.packedGroup 6 0x46f43e3954f86a20f52aa6c3b907ad550e30f9542aa97080414b5549847a46d4aa3c26f2a8b01146655543807e07daaa0c78710aa4732a9fc61904e11e263c491ccaa7b1e1c42a91aea89304fca24553b8d3a1b22a9cc63d1b2d54de1ce859f027e06c2a9ad1bd0f8d4f962d2813f27c954ce1da83d4a37f0e942d2877f22f246faa6ed4dd2382340a697c3bd1a5d54c63728cfea37f30648df87308f730134981432382be16d419187b9038d54be30a86eca9a316941d294d1183154b6139826f2a5701149a05529808a010c184552796ca549637c8bcaaa4704246e1425d872a0972064c01500160322a90c02100260312a8fc3af2a355476a84803f0611546e0a693672861546630a86eb0be61972a8bc73b1ef534e61d3925891e734e48b788f3078634e2a8ac69d25792ede3398bb6aa27090c0579310aa23186430a830ea957109ca1dc5bd2955210ea1d829a8f7b1ef4421550f848650caa80c1e303c20a6293cd2d72a011cb61d182bf0ce2207493c872caa1b41947ea82571cf9542e3dc831eaa130c24a4e81f4aa0f49e412f469f8d3e1a8430155058c2619742f8c5f10d0d540ea6f806f052d540614d948b0402009a6bcc7271af153fe0218045061d537ea6f829ca9fb373c6e082151b7d53ee6eb810f1f4d4b1e2d583af258d52e63bf946ca9371b4c8e286ea91e723cc1ae8d38a8eb13dc2c753c38b824684a4d52ad872a0f5a244c4cf099a12249e148f3a55a51d439d88f3075e52e29b3d49d26ce0c22956d4750e6e51d4956873aa9f345e49cb54eb90924e5a956d2ad11e6462c2bb8573286251d41d780ff29d60f84479814d075e0dec66e949d1eae3d8437587110da63da2a75c6c30f2952761848623061951d61f48d38a8571704a4e53b78616187c8b4534b87464e5a956c2ab161d4a9e0be94d291e7286c2d288f3161e1e14a7550d384b204e49db49dd808e3aa2479c8f313ba434c55349dd874e2774a5c92ad11e6539ca7583a1054a08ec95382cf26954a9e04e83a111e60c2c18681e7254e50aa9a5d4752695277647989dd0f0e21549ca8b00a9ef46341eb54f5a31a460aa79c49319a153c62e092bca9df191438054ed8b824602a3ac77d14fa51d45b2451f8df213cc2a3815f0a3d4ab636f94eb143633fe9568cfea9d723cc56652a7a54e0962a74c3c522dd52ee0fe94baa04b08ac81254d18f0e534208ac09d0229539e1df8a7c848f162c04a8489048d37666f78dd9045637e2a5fd4bf1b8a3d141108f74a9cb469c1ea54e38df213cc623c5b5188d538604f8e66a7af49c400592069fbb05a49874d839b063f749eb8e089b07360c110822d1f91537e35092b3052d502e0b7940a85f30e0c17c826ea99f0b041558ae8a97b19448524ded9c1e40a41098fe29bb70eb417994ce9b07376c10a8dec9a1f0eb40f694bc984f18e4613870091e7343c4798d8307862e2a2bfc57f015a025aa6ec3a51081536e1178233043240c2a6cc2171be1360e6878d8317154646749930e9b670e948c84d8391e6360c1ee8b0f05563daa6c1c8f30782360c1e28d571b65360e47983c11b062d92a6bc4852669360e6c18b0ea9ab1cdc1f448f39a720d744794dfd9bfa383c10d8e5691e746ec47954d3859e0cd2479c8f31a71534642a8732a99f098c1c748f386ba23ca34ac69504d95336252806922f5532e1d68151017a06ea971cf431b86084c7964f659e863acc1428f64a403370c9008e62a0d33b145f4823117f53b165f28d11046a34826d9c7e503f6081c9ed944f040a50f431e806f161e0aac6d980d5149e4b8c1a68a771d831be48344db39b663b0411a8ec4a993024c9388272a66b109c98ec5bd0991356e1c1826c91e7343c4794a5b82263ad2479d31d075a0f8457488f30556324c7ab8c911ab60b3c1c793350672191c104806b02f23acc06a8a5aa66b3d5c6ad806f041218f47b0822b1e5a07b499a4d5b83f6081c6ad863d046a3d8298ec3ad07c22ba41d683e111e60aac6c18c931eae32447a18b4b043a0b3c19a8dc300c6059498e54c78dd60c42a52d4a51bf93c262de8f08a8070e948c8878728055316030808b001a03f21ecc4fb0b1d045660c83d90229530ea618229043a3caaa61cdc1042236faa5fd4bf043e08746e754bf9e9608d46e047058c721c14613c5eb0cb905ae0b594bf184d530609c819aa9271704252949322f552fe19c8647041201ac0e654bd807609b298ec3ad071e4c740a7925a984307bc61054bb869a3b02a5cc3c507c152de0328630a96b0a7414b8643296701949595097a12e424c35390949faf01947eb4c398c2630e434251f3847a47ca672c67f19c947ce1e591f2a94f4f6ca5354b18b42125c39854afa5c24f6c8f48205287a52b603792e2a9574bec29b54a9a89e47a4102806f0a75529e8f4943d099952966f582151cad06be09c81aea9471cec7b554a187321cbaa4fc73b197947ce34e91f2a93b0dec168949b9d2645ea0d7c099035d52660b68198a92b16f44194823875a208c184549382c63a4aa48c68104e13c267848536a91f109c23d547581aa0712a39d219108150ae09c81b1035e167c04e8abea83f4ac425b53ff80c201a40cb53c7831612929e0c7411ed54e0e2e0869d27054ede0f3830ea7331f1c1eb538381f64af29bdc1e5175507560b681d4a6af470460c534f8b22) (q (ReplayFast.packedGroup 6 0x519e18485c1278d459679a8f470426372a123d625048e11f4206840f009601346fb94670bf21bac1ae830e8caf51c44c942478b86589432b8659048e50b439d410992aa25a44d385b30211091e00880132c26069c2e084c922ca180c169873b074e0f141234151875e054402381baac4b37dc1d3835d2c4a1b1475792cf297d58961d3835d29ee109c03683f70d8e11ac1ae83a7033e3abcaf2960ea403580490054db9fb6408c1098e069c33536c70c821b046237ba70cd4db1bf2085c70c4fab8b32164c4a143d985a20f6241dc5eb107537de2e1873a8e9f4ac43a7802f1f011d3e35286c525623eac7c084930c1a1d3a1ecc38705a60f626f1d6251bee083c6f15625844a08647e656238b5612cab10c399292d587e0aa8fe8ac3b289c3398a6aac3702d401356198c3e4c5a99bc2d1266d19ae2f3866aac2f3d846e182211e855856a3781070216372a4a3c947056a575ab09c00d001603f2b08c3ad0619530ea618dc51e5e08947ab560f833e06740a3817eac1b1dfc0d94a038aaa280ab05cfa91e92087c7b9519d80864672b04c77f0cf9581e888912d089a38ea9cdc3ad273558161548d32abc300f48ce55c985a20c428f5c2131b853cde7af8f49041e3cda524c355149136be7a282191b8928ce7b18f5d1eb2124c519484bab925782087c5b323d50426339884a8203043c0848e670202372a084c105021236baa91c06723e300fc0454e5da3e2071a087ceb51cba043c6d8546f9d66548c7ae4fe98b6651bc0e34fcf8772480a6a7c03f26850bee17d8d4e9bcb16c42e44dd99bca3fa47e78215045a37627f4cde5046a087c6ec4fcf9bba08847e54de59bca3f3c10882291bb13f3e81882131c3137967f48fcf043a3792af2c14f028e3a4a6b1c3ad008e012c6b14a1f943e5792b01cf9d1ee21c5c7d15601ac02399c0868dcaac0304440898daeabff152c2a88b7aa83f507c36355fd886e17cc27d55fb85a257ea297c52f098957ee0a38136abf305b42ae8536abef186442341eb9f563d7c7348f9b1f0209540f555f580d201aca6955f39ece3d5c38b8f60abe3084479655ef92da0a8c4b055c38b2e52824abc9572b852eae8db8bab071d57b60cf81950a5615827a7c28104fa3d3aaf5d18d06c157a64d484272bcf15442aa8996abcb288451882a5129d570eae18a81056e25aaa7fd52929fe1b5430d86150d8d255e1608956abc717cc2f386eaa9ef077c92ac1e524a952ee32c841894970e64a7b94a0929325241608a4a92932524154894e94970aac518494d929252ec4a64a33946652ec5254c058172301292ac6010bde4952af0ca3105422882aefcc1d073246a250fd5df143e0abc4a355df85460aec4a455dd9d0a095c7ed55db8b660ee45f355d98aa22542aebca21056e253aaeac9a30391574e1df92f494930d3452455d189c6137457747e18aaa1f829dfc3bb277d573e2a88962ab9b154453455cb8aea04daae4c2a9056a287aa38c5b3077251c2269c58509a51b4e18686d32439571e3f885cc92af0aa415a8956a43b527490e55c587462a02a0ac67307465052ae1c2ab05422572acfc0eb28fd561e00b800b02a51bc62ff85ed0de150161e48c308f630ee453e42ef8f620bba6a9cb432b0e57045e78b652b3e50149e28b0f055a19446a9540583f607f458783c32809567e12d8accab0f2d0c1a9959ea8473234a11927d096d4c361d2877f22f2306498680992b0d30b62e083c518595706a1289b4ab7f0d5483555bda4fa4de40dd55bb8d1e561485755b98c461bb2ac2c6e52b09178eac585e30c051d7ead7875eab6f1acc84855b5817a56ce0a581baab63061c25255af803a005c07e46d7a3421b5c2c745e38bc6008407e55ad898e11e2191c3bd06454e1e1ce859f270d0a260fe834d05124efaad5c2051aae01bc0ca55978b56052cacb55a987320d0c9d4918d244d566e8e980990e5955a60b8806103393fbe1d88feea84b5094ab48bcf11e62d0c1cf82c50ca220d4acd5425979e0b144798b43159a07a4a128bceab4f194441a5535872654d2ad2c221205147961e291e4ab47085471e55a183d23d02acfc35b1ef550963389424ab3b07a4796559ba2d62ee2accc39305dd202e0aa880aab2f02fc0de4075886601d2acac3990e613f767498fdd004d564e27b8137070e163a915c64524555646372868f1f8d563e27983ff0a094f0e1de8b649a7b08ec1cd836e976f16848e64af387562bca565c6811a792ade565866f156d2b2e5db8aca901b17040d291b70b56203424291a3278555461ce955084f709ec3df553d827e3b62420c39d2a7a2102ac6c61f0d09562e00f801901f91c8637c85470e4154d6a9a83d6ab131a3c7b355878cda09c29c5c3bb271556163718b36a9bb0e94a6e5583818209b2ac0d1bf0f8d55fe1b98272aafb1b6c27b82daaaf70d0ca9952efaaf64bbc591557b86a20d1c5a5557985960bb2979c57325e555de1e391c8aaeb13e436e55739ed655c675e810b1f4d55be7b58dd702263e9aab6c01d001e031aab5c737278955a650d88f3168647045e25567884e1202ab2c2af28e70e5ca3951c1aa6e47049d455638076031aab0c5e70d45557e16a8338aabb0f14aadc3a907cd55661da8b64aaaf16d45e555558c76180aaa9c37306714bbe1a58b16a543010c97792a0a9071b4ca418700aaa3) (ReplayFast.packedGroup 6 0x19c49f092ac8d771aec3aa8818ac530af41e9560f86860f4aaf6c3932a9d57a62d8854b0b9150369d486e928194d960358d229b6336c42664207840e08142f393648a3f16d428f4d6b877a35aaa87c0f32a1d55d616c957489d30e24029866d06ee09ca0bdc17b09d1092e1d1824a984b54046124c81873632029e7c3b1279d177e21d85de8ef30fb43bc4c7d874231f202ac59700a950e60389438aba717b43305225872e4892a72c227041e410aa6dcde329b55366075812298431854610541f91a2574c4545359876e0ed45704e219c421144724533786164d64184530187461cba830c3a1036511ae1b8833881ef170c83080f72c8611aa07bc12301ed4aee2a889be88d7170c235873aa44b53940d94a33828e4cda235c0f7074e0d74616812526ba048c04780e708d6067cb0794f7283e4672235c3a701ee04941ae83e106f654a409180e706fa023c9ae8c2d0b8628cc24293ab29ee11ac2de855d120613248ce95ec88d7158423586c5095e11f4b1483f7233911ae24286c708e211ac93284b2a2e7165c2e44a33874e03dc092835d07c20deca948a33029a312ca844a338a820e9c07b812506ba0f841bd95290246039c1d9808f26ba30b4a16859714660332446c6e3111938468b9902b043238428b9c22f29b1407e700901f043a4172519d4f72a520344047962b233a527490e8309083217cc1348d97146536be2d985b114f528ce97a8a331b5e08bc10b8dc09d8b0354ae94e178b66255207bc5c30e7603dc34e86c326ba0d749ed94be99d331d460c838322e503de2e1906101ed07ae1dc922481ef170c39d81eb01ee34e426687e5297d218e41984cc8857035498041eb83d603dc2e188630c761dec2358ec5032a053c0a385612c7e0fdc6748433257507ae76281eb01ee385c52d95e883d707ac1d68ec51bee0f841bd935d2c9203dc431962f0c761984213842b2c1d57a6af395e9090159861e6838eacbf16042c584ce90c71b0c266474f8b7a14da0f5cec5033e051c0a7819d2c9203dc0f5874f0d3a37dc1d38eaf29ee218cb2f85bd02e2591495d84caacbf0674b07806f297d218e8f494be8e9f3b140cf8147029e0674b2480f7099a0fdc0388df7074e53dc013848b19d24d74b0741eb81ee1b0c266863b1d8a067403883f70d8a067c0a68147029e296c3a784370b7a33a495e848b219e032c013886303d51d3e21c95e91b9a1d3c7cd44d38afa134ab2ec0150016031272ece5d0b95596e3248602acb316cc3be877f22ea20540e4810b0b9558560238414a8df03240e04db199d210da199c3330a69296ea37961514b636c2b2bc22d0426410a830c35d0e75385e70b90931c0e08d48305655848e104ab29c5e7086d59461d081b0ac9f0a94555564d89323d62b25c37b06e20c2a0bcd3db02f20822b24c5c101ee170c8bd83c50e75591e24c8e66abaf077caeb5295875a09bc94a827281ef3b1407b96438d8637dc9ae8fe5297d3b161ae8df69b07360c17d8d2117ca0884673410982123b12b20c06b2c7958962c0858b0991507e2de8902940313742718a00a0d31164876494da4ca5222084d069045e08cc69f40f7929a0eb40848df72c8603dcb2380f92c4903de7fd8681090a170407880f7078a129448184c92c820304a0f56259ff61a042429613299258940369264ac8b0fec2ff85f50e0214d2b21d6432c8e01b4932806b01f225346fb96490d8a5912b24c35d25fe462c9eb5647929a37dcb23835d2375591e4a68df726ba0eb4a6486c5287a59161ae94beac8753a46fb5641904e18ec0ba963f8bde1982b1dc9a92c4d58c61cb81b2abaf078c13754ff8b2a164c57c4947a8f226ea433d5d70582251a346c61f0d19218e431854f10cd4ede38a8f60a66f13dc99b5169a2d2273415789c6a2d30aec15289d69c3319f43c38855282526a627184dd1725253608485c3276e121439d83a706ba58ec8b7894d06f60f0cb1891691c3125362cb835d074e03448b7935d29fe0ecc1e283c3240226a497a894c935357a498e89a8ac7b50f4318934ca2d301ac8b454d382e6534ab1dc35d23160534af69264a76f04242e1873b06ba4eda751c25304a23a8ab1cc4e309ba15445c7563789f248728b4c2090be645a2867c7db08221d24310830e9c2f385c11782311c91385e70b8233219d45a60358209287a179c16786eb22d14ede39d83a70e760f841bd96310d8e4a4c9db563597a61b1aa7fd4ff1d5158ce702821d20414a4e30d92930d1958c6b17866122d217cc375562f8c2a18641855627933e13544d3415182a2104a7a4cf5f1e92086c7d456258d8a4c4c259524593fe2de404f89929ac725a44b982a31325091e0268d628213589412381092c4e11f43638ffb2489589e6fb8109075a091cb1292650d8a589ca74916f06fa0f741e182732992023c0638069090a12cc238819cac5b152c2a88a7085f30eb417c562ba5ea22a2084d6250b86042423e8c8d0e764d741ae916f078650f46ec4109848e589c754962524ca1b1432c92e5083211ec2a092011bee0e9c4a2835d22de0dec1e291690dbe0422b14d509032a0b440bf4c77874231dab13d62524ca462aa33c54b0aa22f02123d6250016091c1d681ed2c4e11f42408047009609b41c1837d28ce024ab13c24703da0eb4b12800b0d8a09c41378043008e0e0c1be809308f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4433683f71aba10d4394872703be180c68986c7092610a45c840db8006077c06d803f03ea09242c083f703be15e4394858b071a48ac303803509261a9c4168797201e485c62280370e1e36840c78c108ceb00d4354866d1aaa124c6908d550d22357421a86c7172211b46c586750c46366c346c4fd175919d621a8d5d17221a441c081df2cb633ec67e91c904fe2bea2f0c27904fe1f945f045df80063272275c21b191d13466ac861f01b734d4b4740358006359cb4b8d77006a000c6b396971aee0fdc394858b071a16042bc81df0c4648acadc967c814b1ca434640359b021c2438a8d852d2a35ca001cca11932357421a87290e4e077c9a980350c3218dc3018013266207dc052922900260e2c1bc85790d4a1b0c13984d1092634c40018c611dde354406d8c0a89a3004c2bc8d252d023bbc680821917fa036e08c918b240d029639480a4806b326401a8493092a036c6ca87d5186d036e9a98c99006a12546274035a6a6357420d8435006a563406d8d951d56348477786b719fa2e4410b847908fa064c69f40db9aba00d4ac693531932106c21a8eab1dde2f4480787d30fae48843fb968921ba13ac3598d00806b4d4c01a80db0faa30dc43f8bd11819036e01a86a526a6326420d843518de36546908c37000631647778cfd0432085c5fd8d3f023259ec6a740038c1a016408584eb0bbe1fd43f9800309a2477491087690002036c2f082a10ce931be9a98035189f106c2c5858109962f4620d8eef17a201146378ce7046608c45f08c4f19d531be022841b0442086c10f8be51a22313e03081192cfd2f46611821b183d21fe20d858b0b022f4201ad353193231e443f86a518de10d43938d251a42313c30680351dde1f4c67392210442087c9298be51a2214441f59289247121fe63c8c990d4a357421a811110fe02641c5837904e6365412a8aba98f34d4c360861f26a659e46868c790442358263ccd0d1a62086c5fd84350436085c69f83eb0092366c6b48c791b563672b44c111192531be02c810518dd313662c8c4f04363132b3cc41b0b161604b3c558d8e525632b40c41b1d57162c755567f811659ee0c98478acf33bbc265563d8c6e58929b3c6c32c49492e9259624806b00d4b445353883658926a1c7150e36350a685c5131a1536ae6d58d54a5171c9c323832f0e0136ae20387d3244236ac32390dd19f936ae39386ff0e021444197925319f9012602493529b431c24b458d909ad336843848daa9aa3343410c8d30886b10e46a88d690fb610d4945844708823532945cbf308762fb221acd51087235a43ed843517de5a446a44d6988724d6c6aec58b0af212d43ea84b29aa335440308581086a162c2654d51807e10d46ae83f50bda17d40fb843906f20e1c6a896792d3a4a146b68d55087635da6aec379070e35746b4928b0f71357621c803f0116357400e843506f20e1c0ef8d51031e064cb1e93f726ce07c2b1ec03f087210d42c5838b011635746a8819303120e0404b80df2cf658f4b3f8c9908763272b3fcd1b1a76085c67a4d5d807e0e1c2c381df004e35746b4c439007e022c21a838b06f2354464687db2756198c6b4967f1ace11246bb567f88b6110c6b64d699ad2362c2228d729aa33544b3f8d69087635cab3fc44f087a359a6a8cd491a9a110c6a8567b87160de40f881f70c3e09ca6aec189031e04da21ac4351aba5a6cb4f967f2d02064c975967aacff3574b3f969aa5174a2cb4e569fad2e59fc6aa5693ad2e077c312965b2d0f33f46b0c2191a4135766ae9697086a5a1c6aa4d5d886a10e4230935b0e4e354469a96931ac134d638887091a6a56e46ae46a78cce1a9c33a569b886a5a1c5f656998e12300a21ac3f70e521c9c0ef969b0c0610d4b4d969908a2115422c84392d3e2fcab50cbe104362f92b4fc1df07ee0e2c1c38587007e548c0fa8d730312063c09b802727ee4fd2b4ec18f03260c32b4dd69908a211641fe862317e65a046c081930e2e34ea2f2c1d90d9e0c742f2879f03fd5a66654969783be1864aaa565b8e521c9c1fb965aa4171c9c90556958e4e5a4aa77c72729dd5a4e32285290dfd56e639383032b715a462298d66aaab1ca439383f72aa95a3e394858b071a16042bc8d611a920fdc915568d8e2e3602b45c7270dd55a2624c8404ad0f10e49ad568584fe2b82b40d6811aa211446b956838a6e1c0ab40c45508b63532b3fc6250a7959f66c287111a7559ee6b087111a6959e6b3c844508a23522b3ccd67087e3532b3bc5d50e7559d6394872703be0fd431286029cf3094c73c51f180ca47c202ac4db0cde01524d2c6710ce62692210c3ab0375000621d84930c1a10840008404ace753f411682211e550d962d3928085170edc15883d706ca0a2ab38c4e701aa59aab37c3b90b664842b36c3a30ce20152b35c5b30b2e2f9aa99c34b2a6559a62dd83c5094954ae181952aa4a718d49294bdb893200d45ed881aaccf48648b3482b86e20dcc415883306695996560867317592676b32899d09aa2692b32c4e309ba2e42b31d58728812faeb2e8beaac9308bc1148fde932b13842738994ac8701941044d4b875a0e0c6a5563f8ca20d34392562fa9421c341ea541d907e52821b3c5510dc6168427985b1283a204c40a87fb22f21414397872b06ce12443d7562b87523aba40cc399057a) (ReplayFast.packedGroup 6 0xfd4371939710a61d5c60c811120ea19d484c486f802606b401086a1018e0fd4435890f013e1da473247f787ea0fdc3fb847b123e4704044886e8d43169c350486f90de23cc46c496d892e3e123fbc3f502fa1fdc40a877f22f21fd443fcc19230626bc04c866d096e1b8c487417d8b5e16cc416948d07ee59140be88a8905b16c449547f78b4a17242a889268feb0e943bf9179296230623b4c49509261a32353c77f22f236cc28191828d430fe41fa9489096a19b404c868da6ae26ba33ac4fd09fe4b72317ce11203d102628184088c47426c28c8f1086570cac973442380a2108a303c3ab272117861d186710b2e1cc2232c4651f523e6c2228f8e8bbf177c77a85171f2d177e28a85131dfd14f629e8ed309fa3b6229ec50109fe3e1a232c4651f3a11247c6446588b6110c7c8442988523d841158f568853089c1118f74871b32a41138c92860719a4ab0868481b7194432a8ba2806b036c01a8d73000659d43dc84291a760c0c6c087150e160e32214c7130e360e366c286391aed036e1c6803501b635da1c6c00308e24d6a06dc0db006a34ec905968c81b700d400196750f720c0c06d8647246a000cb3a80db0c7a0e3206dc035000659d406d84291aed036e06d8035000636143dc83030e1236021c6c0351aed036e00196750c7200d468d8cf5043635da052c3a5235226ba01ac0db000618941fa87290e4e14f492580030c4a036c29e96250006189406d922f006a029468e821b19f102960018625006a02942ef85e1060e01246a140a58b02000c31280db0a7a48bc2c396750c7e14d49af8035014a32341fa872703be11941f5860719e60e322efc0030c4a00d439385010dd6177a303cd11043e339a2f0cc6d043631aa2efcd2b04363422232c7151b4634ac340838d8d722efc10d8d0b19e100d606d8003006a11d4654410984fe2c0a06dc00301b604241c69693000659d46b6863d1a2e0864678438d8212036c1c682331a2d0e3600187b90212077c312965b0c9a0e32084c0030f72042418180db17de300cb4b85e117f5042606d80030c4a077c0848bef2d2e177a084c0db00060424b498d17045e34da084c64d0211036e20d872900060fd439386252496036a21ac5c30e6d036e05280032cea10d423280db1a4a34843ea8637184618bc69340db800659d421a84650c0e18dc06d4607814a08646808d050faa18bc60f4465883658f45fd4435ad421934001838d0f71029600196750c4a162c2c081df014a10d42328bfb17ca177c26486430ce9177e5f28bfb2cb619d2232c003191a19b41c5837904e6177c23280032cea1ee402683f50b1616041c3858703be132c35080610232023c07e91d52bca09dc09b45df80063234336838b06f209ccb12846580063234234952301761f6a21ac0032cea10a6b4b963c880b16042bc9676814b029403b80032cea1014b49963d090200d2202c0350c9a029403b80032cea10a424040a5800659d40528643006a11c43dc838d000659d40528643006a11c4b43438d80ee0e2c1c68381021208cc6c140a5800600d42329624806b4d6c001c1df0bbe181cb2d8605014a5a5c0018035086a188c6aa8d21005e124c20281130d6e3fd2311c1df0bbe181cb2d8623259e5a5c0018077046634ac084832f246d181e00185df2d2e5a1c110823319cd036e10c8cfc814b02942ef96970006077c6908d250442187cb2d8ce6814b177cb4b83f70006357439381df046608646ca8cfd2b1a02943248678800700d46ae800303be036c30c96971a92181c3468d6f0926589439487270c6e180c48a86c31ae11a3600196971aba56343628d708c0f000c06d96971a2e00d46ae86a50d6e56346b740db8006036c64e44d18326063c90e40db83be036c30384d117fa187cb2d96a08ceb086c5f044d18006077c268867507ee357439381df24161a3438a870f1b4636a4ac680a50c8a19e2346c3f70e52162c1c685810af2077c6c68d910c3e1c249158d928ceb00d46ae843507020e1c23692eb0d4e19d40c492cf092a31fc5a78c8f063a32e233accad0faa305a303c0db07ee00d46ae84350e520e2c393838103be36546aa8bfb0faa187c61b965b0c06348424a8cfd0c8204446cc829904fe2bbc044896c81b7036c3038ca919320e041c38675259e1a34353d2eb0312064c19c468d8cea1a340ef965b0c4632d2346c675006a124c359866d1aba1a9c363868d1b1d1a9e35384fd19491a9e3f2869d175919d601a849307ee357421a87290e4e077c33a86410c06188c3538d090ed21c5467c47699a1211b40c792fd18d51a9e10d821f1a56344438a81931a3919d6682821b1a4d181e06d83f70e521c9c0ef8bfb180219043018623180617863848715180e5a545fb40db81b62f9401a80db17da124c5fd86a90d2219b46ae838b070217843638afb0fee0a64084806d255256e4b4c8c0681b700d435486910cda0fdc6ae843506f215e40ef803f00ce19d430386a70d8e1da42498bdb172211b43fb87f501b630cc311871518811fde348838b07020a743f28afb050231323b4c0670d521a441fb838b06f20e042bc87690fea0a743f2821b19dd1fd608c808f240e009c0a281be8ed319b41c5837904e630a424b825515711a9e01a8d5d086a1a9c31186a90d2219b468986c71a56124c5c8846d0d1a3472353c0350d52)) (q (ReplayFast.packedGroup 6 0x404c10d8fd2917321dc15588d0916b07dc13748a1914210741fc83f51a2e32d42d59623096a1b04848913b044e1f5479a48a187f20fd445096231a2d228645a88a1083a1afc1fb83f5112e316443b859709c6242c23c869d0a8222fca0f48b5883a19b434088a1112e1b0457988b90b2e22d439848b987ea0fe420e866d0d02228444b85ab096a02643608af310a21e9c46188fd23964e0c46848b587320e8c45a486581320482416c495092639aa384c82d0e12458438690da8e131c2438b90e0905b437c8b1871122bd1e7e029879f19211f9e1db83d68f3f1ad465346bb9efe591c7cf441d926a10742fd85ed0d76240c3438d091a2d1aee3cf841d123e150434883f907ea24c42738d172c46342433688c3057e1aec2e6479f883a17d42fd86a3123e15041fb83f907ea21dc0769195099612d42de85b9013202e405d89311256230c44b8c4907421664b068814883b000c20e452d91ce1be4495441d8bea17ec351891f083a1cdc498852d10ca3e9a296ccfb07ee0fe407684cb0b5e24c42cb85410bda17242968d0d18ca21fa20ec9310bea17ec3518cfb123e150420e88650e6e14b41e191e71a2d18ae04481228a5b24c449a88fd1a2e22e4454441d905a17ec2fa86a3123e0fdc39b911d227618ac20e8915228d10761fb911d04f217d41fc85ff0dfe1c0428885bd0a5a0c5420e84cb1e4a1f9c14a805d0f3e07fc82449158bda17fc38486eb228920b64988915105a1cdc1fb83f521f2447421f913a922b138426a89149a630e8412a81b29a2f05f444b4d0d902a45e45774d0b806a0e2c1bc826e9a130fe41fa85ab018612d267dc3f707f2170407d84ca90e317ec2f683f52a421a1c25b486590ca21c426e891499e30eac1f04ceb8bea17b41fb83f50cba11e263cc3f707ea11f2432c4db10c924461cc920e913b22741fb83f51efe24447c6499d8b320e5cb3748cb8b2e0e64b3748b98b2e16cc3a885fb0bda1a142cb83990dea1cc468182b11172232c1d88c78932b267426d8994996b0fe41fa86bf2c45159e2b383d4996715844874ca5ac122052650d39f102932768e68c9bab8e214a64bd019215e083c82c4c7b806a4c6a63cc0b7236931be2cf86e7233d31ae0f482b51fa93186a9b93d50a1109ee165827a98b30fe41fa85ab017212d2627c53d1dad31368c6949687c70d5c1f14c458b56514a24fcd030cde21443f7849e98830c748614c378882373a619c6e3180d305e39f942486470b2c1a386f9064530461a681fd206930367f08fd1043237a2605c35d07d1301e1cc93ea98070e7c8d293a897f714647934bef8b7e57e25e8c089033d2eb68d381b091af1b8c46b486589ce219246bc6e511ad2e466eb82131ea92d3e40a8afba2f24ea248fc91f0bea17b432e4aef9232504c461491f921e35d448548bf9152035446848b99172245433988be917319bc33888b891b3177c77c4891844e083c82546238c4641f2446c5b70a6d222e8408fd904ae3a02442c37d07c121fe1e18c7a90d715cc0df485b88a244423a3c43f1f011a9e1288ea6871b16cc1de8e5c800705f42fd85ed07ee0fd43a3838d10d6000c35385a70ba616a4342888b08f622443378f851f3e125426f8e6b10b604648ca46a782fa1d1c1c6800307f7157c90a40038d4e22142d485fb0bea0fdc1fc83f507f616e42c780031916589426586a3052a323c1078c9290d732f43a385ed07f217fc1fd86eb1f8e22342d487f6871b05f42f685ff071a21ac2d4888d1abd21ae940838d91b205f43a3838d10fe0fdc1fa84790d8621aa481c5a729112366353890a90d716e4481438d87ee0fe41fa8581000632f464584c90d860e323fbc5b90b1d1d1e0d285ed0bfe22343758cb28d4f0fdc1fa87f711b221ac3a38c9b08761a9a46cc3f7193a10fc46c8ca890d721ac1fc83fb121e17442e9858e921f0fdc46c846490d71fdc1fb8f9910d610f43538fb08fef1fdc1fb83f519323e2c7be8c97088621fc7c0417d87ea22847bf817d114223644878911887e3e72487c8a107ee3e3246cc4390bea574a450c17d087217d42f68661113b0fdc1fa889d1efa11147c1489d887611447c8486b87ee0fd47c5843b1f3120b621c85f50bda196a3fac35929a50dbe0ed81dd06dd1f0e1df96708ceb16943e189ae82fb05f433a891f113a1fd4a01891f0bda17fc28186eb1f4519d63fa86750d4f327c650887f1f4d19d648586750d430fdc1fa86a68ceb1a8444e87f5035a004c01080c71f3619d448794e110d51a9e044847a82fb22743fa890b0b4a05f42e685cb0cea16bc2d985b107ee0fec45095f9123905f60be86a707ea20543bf9179183226bc04c866d096d05f644e817d102a1dfc8bc8c19093226ba0bec7f50b4a17342e5854102f91a9e3fa890b0b4a20b444e88150d4e243a44ec7f50fed20b62e585af07ee0fec2e593a30b662444afc889c8fef0fd47bf47f5921623643fa87f707ea20b448f8c991f16325c43fc5d30ba24682437c3f707f2170443f482d8bda17fc37583f50dc63e1a3fac7f70a82169443787f5102a1574416487f81d6132a437c86f07ea1dfc8bc887e91b3249c48586a710df205443787f70aba1fdc2a085a5126220b641685c890df157c3fbc3f707ea11ec3fb80890bfe17b437586a107ea21bc46c88650dc61da47c348d990de17fc2f686eb074a) (q (ReplayFast.packedGroup 6 0xd41bc838703ae249c18541d799524c5465e803905ca0e041bc83e10e721b142bc858b09661b0c2c084c9006a0e2c1bc8cbd0e721b1413786c30b1618ec0338db1250e075c54b42e58e4e0b74a9782e5031e0e041bc83e108090b9601a82e5199233841748c6685cb0b9417382eb18e118b6309862c83af00d40eb8cc51846095c69246cf8746288a351ca05165a47045cd46878c7a52ca316c6c50d0d181618486ec8bf734f43e340398072324a27ec227041e33f20ebc03503ae1dec66d41d784a6094461d40398072075c6544499806a0e2c2c583790af212d45ff41d7844e00d46454039800632f401a87290716162c39383790af213f40f0863d2516180c3318c15250a181430b86c304de12cc2fd803903ae326465680351916094c5568225092612645f99287185d075e2bc858b0966075c6a68d590c5a4a1c3518497185118b601a8ccd044a2fb20ebc0030af2162c25987270e520784301860525161e5c6bd8d811b0a1b3c6be80351e6a075c1f686670c5a1d14414881b185e08949438bf28f2f114c22787971b1a064c5fe479789262f64351c03506f215e40c6928703861a8c129877b84aa306a351c035070e0de418889cf156648cc5474039806a346c6628d271a4a344c6958d2d03ae00e4333849307da18b436787c10f2e53cc204845318da06345f245fb997a198c361965e89fb32f4394838b070224ac27e863b098e1b0c14b86a289fb18ec2c585790ef64ac460a9285096617ec68e8d1b1a4a344c6958493089e13f45c745fb87160e0414c863b0cc2181401a837904de15e42c592b1096617ec0338db1250e24c444e8f35041e33d244ec035113a337c1078d04913b00d449a827f041e227466d8ccd09262be249acd0119de307c2278bda926300d4669820f19f117ee1c58381053224d42fd8931129a35cc2298bf6929b115c2278bf2926324c401a8cc1113a09fc57845fb806a17ec66f477b87160e04b4a829919260e1c1c0877b067e323c577894d19712bbe3bd8c7e929b32c418e9684926b33bc10c8bec925724ac65e4931841e08945f0492ba6ce198a493c7270c2a1baa48fc5e70dfd247609891a306e206fa48ac3b9072e16640d9877f2cb24e62488c003078e08f4167828f232606ac2749529004e57d4aa5490f87060dd4184404d809a323499d93029217000c055961a91fb000c058927a91cf593473144bb800612ec01448e191c2239c75084931d2d239e24b849921d923868978ea7092a43f2468d61711a2373c10c8f4a91a308cc10d8dc091530d3c15a83608a5b0d6499f441d86aa0b041b043f98a323e3a1fbc39327f5004e15d92ac80072344009852d1152000c498841d07ee249c2c983f91256150ca3880d109990fe620e83f92669235e1a8856691a3000c47348bb872e54ca45cc0e929011fb63fe87ec9163165c4884013802623f2378c4e70b9917fe1cc86f48bf7349c1128c008beb034447045ed8d0a09c22f1c2ad1ec114b620e83f707f217042644021878222c200dc3c32391004e2fa85ed0036004c2ff86f100421c048fa852d117617d42fd86f10bfe17b42f1801b004247d420e88b911c2234245cc6f1117622e47594021ac560082378c021075210742fa801b0786472475792b28a5b0f14642916f0a5a07dc37888d720ae405c10790ac91c33d3c7b248bd816e09b245dc021083a0fdc68b80b724ca4742458c35726992286371930090fb21f47ef8feb045e379a43ec87d1c360894832487dac92088c7054871a94a084c116905490df2e447a04733a9722052258d3230962088c113820f206112c6437821120490fd68e6854b275905f6076829a8043008445084b1004217d42f683f707ea05f443885ab075606fc675818f0cba11f20bec41d07ea00841fb817d2a423fca0bec4b1000624c4010817d07f20fd42d583ab2c46462c0df88e111ae19b420e83f9073621f42cb8733266a214c48e87f12bd121f646b85ed0bfe1bcc1fb83f50aa23f1c7d686c5031e11f20bec4b10042000c498841d07f2165c0be887d0b560eac8c588bb037e22c49d481390dd2213c3fe919f266a22f2450d41b1a2d12c6010841d07ee253401089150cda000c4858053121e008445084b1234216f42b049198782554c7574915883a0fdc1fa8ff292070eac757402180060084473c3f9083a0fdc26485bd1966242a306c25704a2422a012c60d17b500861fb841d07f213242d780210a82000c498859700491a860448124804b34342e4402187ea0fdc23d847926da107493284cd0042345c1d58706804310741fb84cd004a006c009802101da316c3508f36914310741fb9624913b00d46698ccd09fa338220ec41d000624c244bc18f037d21de7e58fd504323772437d01d042a418a268c35b2375107620e88a1123216541fb83f5120623f444e886f0d8611e423e854111ce21dc26e817d112e134464e88e089a30eac2ff84d106f645ba473c41d10de1b0c473889c90df227420e88a1123216547d384dd10ee1a7443788d111520efc2d986a1122a172440a917915de02dc68b491590de22a409080d125e91a862a086a0913b107448588a1123213547d386c31139240e48183cf1bed240e20e88a112320fd47d384dd09aa21dc485869d11a20aa447386bf2152124c83c48e7811231e2461c5730a7d0f8e1d383e2917f) (ReplayFast.packedGroup 6 0x1694449d5411831217e31688c110be23e2439c68d1125217e33681e303be217c45e88731125217e15482c110bd1bce3368053236e07846478cbd04fe1b04657462d8c5a23e437988c090e726bc429875718320264439826c8c5b18b44604873875a008a316c2c110e6078c0ef88bd0c5a0e5c449462d8c5a22940ef81e3117a077c46e8893292e4c343e348bd876222f246ec1e103be0d2410b8223069e238c6608cbf051e237268bc2ad230d344e2af925c835f06bc0cb4d119d6e09fc7584d0da60e1bba684c55f0bb5341e107822720a934160f081df10ee083c1128dee805700ac00c4d0186860b2cacc4cfd872e0ee42d9899d07ae04149014cfb872e599a67cc39518a5339e07b88f299c307840ef8e731cf6084473e4cd785820adc45948b78ab2485243dc8b710f5334e1aa8c76998b156ca4c492381aa32b246ac187032614e2275d5d7182a13aa379c3a903c2006c1e195d7005620e4275402391ba008c0088153112623542f786010de654f44914cb587924a9a658c3ad29ed22de04e809f116d32be0f181e5195e32c41c74ca9910e1f1a64ec20f044e414a64bc59d0dc6151ca0e4c918b2e31361cc8351189a4732645c5972b8632268eb95e898cf15642ed4c5f995239ac64e8cb51cbd30362d98bf6918b53d41ea48af82be319a456c397023f16cc2cc83d5244a1f1404c91750392034408f4285850a0a04810462d83c2078c1e58cf889fb165c525401989fa00641b8835d29ed13f600c83c30782237446088e3119e07840ef82a103fa07a47e440198bde180400c837909fa1bb446083e711aa17f40ef8ce11a56094c6d1862d044e366a27ec01906f20d741f044eb83c2077c2758d21198a085467344eb83c2077c27584fd19ad00662f7860100320e9c37688d519b5006600c88af03c607941c781df1912094c6484019918a0d744628c0d0bde078400881e3003218040f28c97071e00a466986ed02320a5c4568c8b1a52341c13e8c5e992f17bc30083df0dda322c0f081df192d231646083e1074e07840f1860103be12c41f4952f19f61b0c14c8cfd118a0a8463f4cfd83d2077c1a986e51fd933ee0ef81e1096217dc2f7865c981b22bc6068cfb074e33f42f781e10c02077c376869499fb07840ef8c8b1bda094c6f582191fa533ee1f38c0d83c60794606838f03be07845f14c0d87be0e9c0f0860103be12c4a9781df03c2235434acc0d0d2a409c1098e0c99f303a414b48af80a622bc8db4cf59dca3bac10d8eec99e73f3410d900499df07840ef8fe119d7404410d8fd099c73fac83282511d2122be1d388ae99bf37fc109901c915f17dc2f781e103c6077c90f865d19be22bc6718f3b1e5a1afc15082991189338e45781df03c2487c00881e30046338c107825105423d3473088c50d7e1f02671c1df03c2487c2fe8f630c5a3daa66fc5ef0c021bb43728cdb83c2077c7a88f67041e3cf2669c0110032007c0d280c5005100ae0f181e50752575c015838e999b062c6144695844a083c6fd436b875200440f181df003e1a54aeb425d90a221543d387cf04ba0dac1e94cc98b4e4eea661d67329fa3d2c1098f3895e317f42f7916b07621a14aeb48878efe45e4578487b90f602844434cb584a6398a46ac6e511a9322e37288ae98ff31fc6454cb38dca3cf2656cfcf06c132a664e8f3b04a23d8a64ec25704aa3cb264cc3710669235637188d4992707847a181df1e5a078490f80110032084c6e181870326022c8fb900b1de23d7c21c818d1eb63d6402d85151da218443bc4c8b83c2077c7978f45041e3d5a63fc1e103be57c47a149a58142027c4ea4967934a2584337896698f34b3c00d499b91e6266a063c0150016031a638c5bd084e1bba636c15f068e1be41de918498cf151ca7149a39346071a630c2cf06b20c3262dc5a3013e489262ccf791ee61c3c7ba4c5387720abc8bb842a98770f2c8e14c2f9dd23b3428a8ee6985303ac9874c25879603a40e64c238b2a0ee460fc67317c912ae26e84aa983713742ca966e98030a8c9134bff8c2a47825fbc55115f12fb61d585a926e22fb40df4bf38b622be25f6d66917b2330a5f4c5b308552f961cc93e107ad20361e2880c97c3109c3a740f3847a02b4079943297bb167c09f8c6084cf098c133838e97b7021c040802697b3023c0218002975745ec5c8c37103812cc615d8d8928d919a6334864108452be62c985c883e736cc0f98c1895e71df44248af1983226bc04c866d19a918161c38379006a18123fcc16502de242a001c0030ff12bbe001937a955b000caf24a9580062eaa547c00323392a3600195e09447000c90d494d80063f7213bc00304ed24d600191909263000c93c469f80061a7a244c003091124ae0018cf2924f000ca49489d800650aa414c00325ad206e0018e9281df000c07747c1800630923cbc00318a519e6001867882eb000c0ba4677800619da3bdc00326d11d1600193f68c63000c671417b800605ea301c00324b5108e0018602804f000c013402f805e110421145818e6e509208ac115151900e601c80351926089c645440589e60e2e2ce940c85cf18c419c820485cb16042c394ef2d05075e0eb8a8f0cde2a520ebc6730ce22cc201cc03903ae0b9401a8d11198a08a45f242e5806a0b945f4822317b90b9601a8225045e33220ebcca90072)))) (q (q (ReplayFast.packedGroup 6 0x1f7e0f081df25c51f768f58f428faf06ec0de83710f8315cc252477b879e0d7c18a8c930bee17bc0f081df0112198490f4779856a008a236c46d23291d9e3b380190492008c7b547679ed61d7601182b511f11d6e0f090270422419a3a5c5c329451c560ef8c5e8dc31b9446946ad8b524ee2349c6f9000119260f181df259a0062314c14d2a1118461d78c048c1320b473244398172476a20fc6bb105a25b2203c8b31102028c475440190e252947e9822120250fae8ba8af2866716cc629432b89ce59b2183c597275a4ea2148c35518650a3637188ee84170d4c7f6417b86a2301a03dc59717c901960f081df10ee341466f4049a59e0cca019c1ed15dd001e02b808d0e9500060248f89000e3edc00084511f49009643584a4800300940008dd4804b001c38a8fb68003001c7db8d1100023ef40198f5300ca00947e080071f6e32dc65c87d50c3e00fcb0c8f691cde07dc63d876b04c608c43248f791f2e21cc19587dd1aae0a4475d40259ed2001c7db8cb7197208cc10d8227046237547a98f3f1ef200fc3b5820a8003001c7db80491f123da4119821b044e08c46ea8f531e7e3de40008e6f105e00943568eba80030fac7e2807b000e3edc65b8cb9198e082c7e080011f2e11b437040019f4a001c7db804900023e2203dcf6900f63754003869280f7001c7db8d1100f6001c7db80491ed208c420f8f791f5e0fac0c3818d0bbe14f429d8b9480f7001c7db8f69083e3da47d7807b00663d4c4198511292a01940f080491f12001c7db8609196e32e496787e5062a0f1c04581730a5a03b477f85391d76015c27b8779004e3b6c3bd950e80f7001c7db803f0eb5017616a944480b300f40c08027026214e2019c0071f6e086c7b44007800e3d4c31480331baa01647d78193000e3d4c7bc82171ed1016602c8edb26aa017202ccfa50066375499c8f9700b2001c7a980491f1243743ef91dd1a4e400202ecf79060e334202cc0491f1201647d7844f1f4901660038f530c5201247c48619268e10047cb40339a36001e0038dd51f4a01640198d1c80b33e946ea81131ed100ce0038dd5253e3bfc02880491f12114c4678edb006e01ec3ae91dd080e3f140198e6f2a563302019c0491f1200cc4048f3e800f01247c488cf1db600dc65b88c11e7e01640038f691d7639bc7d280491f1212541288c0f0ece088c3eb8f790066064c2278fae800f01647378cb711823cfc0328d23119e3b6c7778f691f823e9412880491f12044435880071f2e11bc076805d1f5e064c1118f7880bb113c965405980923e2465b88c11e7e18440328d230c7a52cc1e38315119e3b6c01d80591dde0a3408c87c123ee4c147cb843908ee05947d78eff00ba34a202ccebb00760194691863d29660f1c4678fa500b234947cb846f1fce05ea692ceff00ae01247c48cb711823cfc308863d29660c544678edb083610ec6948faf03263492694c5df0ef1016665b88c11e7e4a7c02c4d27892612547de87d51cdd233e69388cf1a4e4d54660ccc11e7d349e6928d1d1ba9349665b88c11e7e01667bc82231ed101266928dd500923edc02c92bf1ea501667b4805900923edc1078f3f26aa085c7bc40498092344679f82271ed1012602c8d11009234946ea84730dc1349602c87151f6e330479f93551a3b3de41178f6899a31c647e24cc1844a3da2314c6291e7d1c561198f688dc31c547d7404980b21b847bc80491e7e08b4467c18d1ba9012631280488dc308ac9ad8f3e80b301647b4441f8462334202cc8cf1e7e1894370922f00b23edc3708faf119e3cfc20f83eb1981107e20f8fb699831c547e246e18dc23752467c059044e3eda3adc2271e7d1b8602c869384663eda20fccc11f5d01667b480591f2e4cbc6ea86e1044a3cfa02ccfa50d263aec02c8f690c2e3b6c0858d1d0c6e198420d8cb7087211d42388dd51f5e00b410c8f5300f61d6c910841f0bbe01bc94f88cf1ef2088c79f4d1d9e621a4e349806100d6375468dcf5304323da2668c1931ef11a4e3498f688dc3119c9ad46938d263cfc3708dd5196e233c10c8f528dc311d49ad46938c523d4c3498f690dc208946ea804101151b867b48475044a3752356ceef1f811a4e07693648c53083c7b4400580820012200c43b1f49001603384690115000624986670d5a18a4228860907da1a4c000921719a210043ef8005006e3cfc3708edb1a230c1c7e246938cce1a4c3e94cc18e363de265fc5970dca20fc8e64caf86b61c0a5c8c1cf039a15cc5c84c8f83521d142744c6f8f7212da610c55b031e3b8c37f4acb872e483a498c3510acd18363068e82836f06dc95048bd878e22f2471cc4b279d1816393860484cf00d413348af877a22ba46ec13f18dd102601b840882f33bbc0bc48cf806a4c82460c035266507161dd81c485130eec14448bdaa0224c2244c5bd09110f665e9965482f3190c0bc4385870a0f6244ec3a5289121ce01a8dda85070eec141485f8c26308217dc03505f51bce0f2889c8dbb0b5c36e462d8b7a5452009c3b9002517d611e8aca8acf159c2e440c381765242011c8c10c5a008c1d495d703c6077c136885f016e030c2fe85ef0d0a233c0f086f3078a562c43986c10bea3442439cf5504fa3af242fc3a92bae19b40f181df04da026443940239182078c0ef885f2bae45b41d88022914b) (ReplayFast.packedGroup 6 0xfbe1f983ef0a3512762cd849d0fda141a231c3ed07de118a33ac55b0ce9220e1f683f1013e168c24e457187da0fcc2b84879918223ea33ac6750b6e1754460802711d216a443c88828ceb16dc459889b119e223c33a88949137233c013889b111d233e2ed8735122249ac39a80271202193c4678027121a2402467c3ed07de233a451c7351265223e01385db0e6a24844478907114521e64788553114521660d081a310b2220c61688788a3b0fcc1f7851c921b154c4864913808e2082488d26b1225242e1f683f327521ba491849078aa6241a47ec6e71f59230649288c10f5b009c2a989088a371eb428d48f98dca0d442d08c0691eb4694a0948ef8e060002475c4130822002cb2948cf9f023ea49558f8e913f051427544638c9e118a44dc4d7121119d61f683f10ce922662ac93f090db46bc1a895ea8d271b9c5ee449f8e061a4a013c0270a82127c434c8c11249009e013889925ee2252013c49f004e229c4928c1d10aa1f3c9d288bb11c92176213874f1e1250ec27a84f70d8656b41b5840f03c5200e2ba8be0893f23ec44c849f1006217443488a30a8e32144364803913230b447d451d8f5a200c28e4899804e229a42ec02711f6127c1f683f1113e217443c85a927a64744a0d88990132226c2d094130ce621443f784a2913f23ec24f869f078a30c442c449f91f603fc475889f0b76249446785db27fa1cd424f48cf8a82228e2d283ed07e64e543719230913f169401383ed07e6227c9ca86e3109e1ff4282854124d6176c44d8735119e228a475c02711cf229c34f889491a71cd4aad48cf87da0fc426f8674916716a42ea47af858e16843378be4804f157c01387af0bb61cd447d47af8abe49ac3d7450d87da0fcc1f8859d0dc614323d7c5b911a6239c2af81a307e60fc42ea85910b521ebc467884911660e9444a48b39166340c49048e78abe16bc2ea85770aea16d4494842725064cd417e853701da05cc94c48d38abe48542d48895093f245c1d283ed126621d426f849e919f243444483a51165009e2af80270bb5127e04f849e91670fcc1f8859d06631ebca7540279166233c2af92150aee15d42dc83cf0e7224a4213933525060bf429b86c30d361a5cad68481004e01042ee85eb0e020cc433248cf8abe48542c883b90732068c1f983f10b6a1ebc3e2884929421c641ea48c781120472459c8b31252231c49248c98cde26ba463c3ed07e61b8c2ce85050ffa213c8c188b70b52225233ac66f0ce923061f683f30dc616749188c1c916716d40d188918a1e2492440c399077258ba287c59d0a1d15c6371859d0a09143e1f683f307e21b8c9c985708a17142c2b2850e90f7224467942fb84c20bea14bc29712ad21de161836090e708f41b982d504de46d4022801e90e32f1450d91c1168521ae158899c850f0eec0fe82ab050d1eb61f883f30f59183603688268c133a8c306441f883e1822430c1450cf120be1088223204111d60208475262520b61ca9628905316cc53a481b8b9a172c2d988118aa229d2406d4670b99202690c81b28ff3170424285ab03c61fe41c08379094a000c0df47f9834a24742c747df875620323cbc681239d1dee4cd8b2a8ef3090c04b4767876207023aec34527cd1d6e10b8df280b316e496f4011802201623a2c011191d1c560088bd88dc300445ed46d780221fe2334c0110cd11a7e0088bec8d0b00444884679802223f233bc0111215000e00880028c930044aaa462980221b5a300c011155917f60088a8e8bef004454645ef8022288a275c011129909de00882768913004449a442380221a7a203c01109110dae008892a851b004449341e5802220a20f1c011103503be00880ee83c3004433c4175802205d20efc0110ced01960088744805700443cb402780222042011c0110845007e008802680331aa4359909e802300443bc81e318fd00460f081df03c612c43b385fd0bde0044011801f00321924aeb80bb0d8a1a1200fc01f0046077c0f19254804700440f081df03c612c42fb85ef0c020dc41bc802b0cc20224375828d0d29007e469801103c2077c0f184b10bee17bc330808906a60192008c1e103be078c2588601003e008c430801107620ebc4598cd7080d004600f81e3002207941b5862903c2077c0f184b1003e008c430836b1166335c300840791a654bc0f486e11fc10dae0f081df03c612c420395d6804707840ef81e309621d9c00c83a915e21b14aeb401f83c6007c0f081df096217dc2f7802306d61972011c1e3003e32c40f1801f0492008c0f081df09621804469952f0dc20d4c3ad8fec880f1d9c2fb85ef1191007e008801f003222cc062886111020adc04e8ce083c71d9c2fb85ef0022078c0ef801f09d61dec4048c150cc245b441687df018a1d7423a84b70e2a22cc430840711d60adc73f8e8709263a0a38ac767101217dc60a882d0ef6077c0f1916d0022007c3ef80c50bde19843ae8475096e1de47b18e630e2a239c43d89608fbf17dc2f788090cc202243aec4eb0eba1f7a416c77b0bde18040f281df075e0534a63480983c2077c90f477b89d61dec3bc8023057223d415088c71012234c0f485ef0c021bb44698cef0dce23ba404c4eb0ece1b0c1af83c72a0113ae3b385f700320ea427588088ef717bc30086ed0ef61b8466d48098ece0f74015477b8ef6)) (q (ReplayFast.packedGroup 6 0x165c4448daf0fd6484427e83d709ba1f148ba8a7b176a22540e49003020a245450b488983a6222244acb410dd22f02444cbcb02ae26c448487c70edf45e43b795c2901b0edc48347df876256d23eec3ab2302249ca4047c3815a15d42758277026d055e0ab8b870f2f0f0c8b7876f2b111e2626e823d07522ed4060c6810f2e09bc0608ccb25e1043e2cb810f114e172a33ac597021e46fc40a85cb0b9a16ccb16410f8b2e270408788c087cb165c2e5832ba3ae504a0abc80d02ae0cac1f28bcb0cea0d744d88789161519d64d886750f8628d454285b30746226a3e1c7c3074a36bc4418a7117d21e2c564877f28f51f0e3e190030f111f0e6d788e48ceb2c2c1d48daf22d626c450b86750f13165c53d8b410f122fa233ac6810b2e14743c5881517d258b42e4451d8efe33a21f2c3e529da23a21f2c9b107ca147433a835d159254c45a04675878a45bc7ab94ed16c20d1c5a0451d87ca165c28e835b06ba0d0433a89d313ca23044f783a303d21b9442782cb286d19d61ae83ab0b56474c77081450306063405f899900d61f7433a451d942e12861e28cf087cb0f141d483e10b820a34ad880c124010cae4d88b8315ce0cac52c85b317d245d44098bf716f50cae40689b106562a940e289f9094233fa195d16b13f20e945c19485119d07162e095970b56147498788891755055e4068b8707ca26c40ab88f3160e2f2459e86e506560714562432b99ee08ecacd8a12838b26c44798b3d0dca0e7c53b8b0701aa45ac50991af1092213c42987b30eae306404c962b038908e632883530e4907161d48b0716be0714165834704724e84176415793621f0c0ab832b146a289c11d8cf70bc2270442891d30f4e026440e47c38b2e2c2453c83bf01aa4bd42a88bbe82af0ea44d8916b0fbe22540ab835b0f8522568b588cd0fbd1f0e27385970b661f0c2e5881522f2228c44a48cd89ce233442987f1125d23369ca8a7082af0e9427385970b661f0c44185cb119a2b7440a83bd071a1dfc8bc966b02b6055c8d781f2925f58b42e64921a54651ea3efc92114290f961e289b10e6e50fc65e87df142e0f945648cf719fe1b9459f43e5878a0a342e084a5075203041f28e71030e53ea406cb87101a26c442088f312575614ac44841908226c2494c3a3110521062cb8a7b161603541df946725e920364d8880d125223cc5d88a1310822cf2494c9b1176a13747ae480d93620eac4068eaf11d1249e2b98706901b249c5da84dd101a20548bc941315911d662d9875917d1249e1e28917051924960a681989243276c3e189c0923b19bc3388ab4922f052c05e8420818b031435d4911876a2d82486c72723f9242e09b801e8fd70ee453d40279a1a3362003c027000d07ce01381f28bcb009c2f24009804e00223a1c0270e851dc63b78a4a8d7733549f791f8883f107c35d43db87b630623b7c6e3178112863718b7a822f035408b876f0ee245d43f584a1085524266a38b0a920f0ed456e4901876e2c2a47dc3a3119d23c6077951291d32d7c38188e7aa4a0002472c9d30746220c50648df873e0152467c88316f50cce1cc83328207245467e81030222576a460d1cd13c9229e8df881491470b3c63a489b91062bfa010c6d300410cae2d987c306562a1244ad1cd15a505ee372817a80df50f4102806f133122461e58c3b094a058c077488f8dd21674a00487383c221ca3e0d4cb231650c40a68575015a09dc3e0837b026e13aa1a4c1fd06920aa480e4889815e09da441d39723ae2fda43cc05701ae1d8e3bf91790ec521a63e2881310920f548b987192b851d8e01383a50b4a36cc0d98d03025200c43b148598b4a1df44248d31135d19d6ade8f2c8c0f1cd4303450d994a320a283c6792b650fce3e684d52b8d009e01388fb0cea21a21f8c77d1026212460c94b10b95009e28388a7190a24a442c850d004e16640d083f307e2152c5b545078cea141c01348758c42104233ac675004d216601385b112511fe636f8c608fdb0ee491247e9876e5592286c50d004d02fe05780bf003d1eb6219874e8a1b24942a8850c8ceb1544492459b811e065c9ff803b003d15c60a68a33286219e40b8807d032d147607887f88a370ec49de450f99421722286c895004e141c45385970a1a21d4492857112161fec46f88152006173426e89168a1b30b443488fa8a0f068c2d9889082df05940b78678893b2e4406ec0e301ba007a231c3c5051907361e580ef03990fbe2cb8c8923990fb61e287c11dc10c960fe8324804f24bc23183ef004e143c43c8925112a16a49ba8ee1013204e428383ed07e60fc424e44638f5a24921f7c7e910f2118c28685b50a36057c47283c102aa24942cf81a1004e0d6c9b7837307de0ce228dc9250b3e068428e450d8a8e2492231c8a7004e143c43c8925078a0d94616943f122e21d446f809f11064e049c340278a1e143443c89250cea009c4948909112a228c2a293950a36118a286c879124a06b42d48ee102721fa447381a30b6a1432287c879124a19d4013850f12522424451854509ca135c2b886e310ea245c3fe941b109e460c44a450f804e2424287928087df1bdc1f7450f8b4e245c2d387e9118216a42cd85db0a82136443c892510ea30b428788a68fd319d4494459b8342222426c88588a1f16d4287451ba2f21fa2283c365122d) (q (ReplayFast.packedGroup 6 0x37dc34780bd12e23f1c4748ad1111215444bb49078aba241a4b8c0bd0bde034c4b891f31bee02f44ba89778aba3ec24bac551155925c66fb868f12e223a47e34971817a165c4b889a90b9a205440f91790f9e521c4ba49718aaa1a8a4a0c4e30d451d6626e87588667277c19989c491132ebc53a8889142124de5b489f323822c6a174c6a309c6165c59d8b0514220abc1db8cfb14960ba417592251e6a02645f845ef92ee26b225ec71906be3dea069caf101a6157425e89370bde3ec249bc16d0aba521c55a40d3817a2bc47d595e701a629e449b85b30b91034e57895e7017a3eac0ea894101a61f1c40a85cd09c225f44b88991076e57b24cbc4bf0a4d25de4a291c112fd25064a08997238225da581cb03161210fc61b4b099f2211646e44b039efa3e0c2268dc695e71c348a349958aba2652578c4bd0d1e3f1c4748ae785823daa568c6a309c63e9a562c1a928e92af6020804b032d2ad65f084f5084e14ec41b8f08932b265425e8fa6955b2ebc5088b810fd22c12547cb2d140a04fc5cd494ba4e24b9249bc937129647044a84a8d890211ec30b8418950b0ee4af64a798b2e2054069d17901a64904a5041c38762007c0a881c2946b0ec40a886030387052c0e14a279c2a40bc10c905e94470ec40df49f98b662f9a4f7c1510375241e213890693370b1c157899a93cb1544572497592ea52824e9cad9068e2b424bad1cd07321b8ca998b1291d31b943718b1e88ff139c26e8b7681a726349d48974817b034c3b380d3017a51fc70b859708fd1a0e2ba933c8caf385c23fc5c9102a0c068bc821d932630744d640bd8b861cec06980bd043a0c0205ec42701a602f423f85c30e76579c7d8421d8b861cec069916b043911fe06880d30b2e15044748e170b9220548bc865707b3254460e894e843b0f647c589a7135a0ffc4cf40bd8aba02f48b580d3043a16fc5f7918102da1a0c3ef84f509ee14ec05687010dc211fa10ec21d0bdf17bcaec47678aa226b2341cbef0aea1d9a2f7c993192225fa10ec68f0b861cec9209156817b15742e1873b286202b405e821d146605842cd447f8bce18e420c847e86031a3c341421d8bde01840358dd71eaa08747bd830104263d02341d2411f8d19ee341867b0045270666587b908fd267690e86d309ea14fa284c6e30a11266e2a88b0287b30ec462b83d8933351345924961898a1d3a497c54f0b99235e2bb80969103131429f48418aa22eba3b9c4d30e9d1d0e0568160895b0b0461e4321872655ea0ecc81f0f9e57b20b0c171125d0546056884081a725844cc83b90b6645ac0d685c30a221f7c2cb88d705ba462c0a68a3328621cec2ba8573015a3b7400f804f02e23c04094899b0a821574a3885c902a2034c4098815103e3e2c3db91790f9e00dc0a08773095a1d0c0b081d903ba0d2c4408320933705c429b8067032d235e4b08999077216cc46b85c9102a207c8bc87cf2bda307459d48d7877216cc8b58551175e2cec26e839311ae172a4ccd16b16f213742e1873b1f4d25b62a88a5692c345ac4748a5f14de29d426e859510363b3c40a494d869a4efa49ac4330a7524ce26a920c925f059c00f4927815a09b2491c42f08f524569d4897e9223059c0a281989213157400f86e128b5241e93b81711e1123f62b4838a91d31f7c472d47d06f651fc0b680f109d6227ca2248cf878633c2466c70d1f450bd611e82f5237523064ee9410917b0d4463493e50efe0da4a3248a58aa61b9c39248a3802e10da404c3971011222604f8914910f0abc4914841817a007a3cbc4e71f4d1e262a88abc8ceb1fc45fb457f8e7e3e9a087cc9f051d02be05789b10cea043c05789b10afe1e5c1e188d3058a2f323b8c2cb068e4f92087c9b1015e043c33ac2b71591043e5e587710afe0ea405789b10f2e50b40e986751b5e1e240874675a85a0ea433a84e7022228544528b3e8f2f02bc4d882ab16151dc62bf8771120623a23b8c57f122e118c8b589b1108250b444a868f176a13747d1457f815e26c41608b8681df0f2c11e83b10fbe00940e680ef04ee15fc8bd402582c6051401246bb80561f7c00b869d01f222f442144ab873a06ca1edcbe922ea204c2d984aa8373154447e41578bd64be2082c06302fd02be0ab8797020a055c0dc85a7274e06e405781050ee22f342d389b1110e0344b0983fb0d7602645d084e507b5221e2d383fb161629ec5d080d509ca3ad23b8c1050372169c0ab81a70b760f14b3494cd02c61dc401c84850b1e13ecafe929700b11fae16593e48ee3157c9fe41b9820a055c0dc87351ed506e65e689b1015e0e94ad38bb4815f04140ab81b90fd6285c039d45526ea4e34303959722d602bc93e8145003e169c2dc926b07f607943778191031e198c0398dd8837304140ab87eb0ee2285c9c6814526ea51542d385b9275e12141fd879500724a5c0dc47eb942e04140ab89b128aa16a49d783fb176a2d045e68ba1073e193c41a47718d3e285a0abc10513622e1c1cc888702ae22242d293a512221dc20abc8a30fd6055a451d3a51222055a443cb87020a221c50b81d30fd6226ea2a889a91131fac4444887820a26c45c388a3120251cc48487c7110e2ed20abc5a528e6055a451cb87020a285ca2a890111372254525859d1781222665483d682af292c3718ba8820b2f2c0ab83991362) (ReplayFast.packedGroup 6 0xfc3794b1b992a4532379c03d121e343a21ac43501262c6c2ae86f29637198c7dc8651136d2c461d28054961314d40b98c26912f0e9428ec5b311050cb64b885bd0fca4b84196853e82ef05dc79a40c1a7921472049c0bd01824f14049413b8466086482a4093818202f41d48b092aba04ec03080932992302caa1413b827631c444b4b09818255ba2c3d4d7084e161a556c6b5227d1c26af18708827702f406083e902763f0c7b583a907ce0f041e283b30b7a52bc7aa827f2ae20344a7f8aad120e5742556c9f9147129e639381e11a1524be36586c9099a184c213892e90e72ab429d479782c21e5a0e1c48b0aee161448b8ee102c2063c0a287ad038504ee09d80c1017a0ea4642961310e6018492192710126187c60581f690e702f409d8c852c26131c439855d0b0e1204a5d948e90e702f4060813b190a0ea4439863710721984573861904de4f5c1be91e690e702f4060813b07524dbc7f288d082ef53940bb4093812629e22c3c55d144d05de8108215211104eeab980c1817a0ea40bb823d285a04ec060843485af080416b84bb071d04ee0bb813b09a202f209dc0bd02ee04ec2e1858710e521fe0fb86c104dd161e1d491bb285a08f41e185870b7a1cdc34e801b259e369429f818b0a6921ce934887f0c8652cc52d413b80a604ec3368bf485af0b5c101887295e31b8c51f4ae78c2654fa56fc57325352ad61c181370c05289e240847b0c2e48a20bbcab5017a05dc21a8a2700c22bc2513c0bd086a05dc5138ab511a21b0c5734a278b7a50f4a438ade82ef2ad421380bd02ee4bec6bf8a5b144e3b840c0879695e316f41d48c85120e1b04a644ae78b7a32144834275a45209d255ac5bd017a225c55a83a90b861cdc6739201190a49c4b09806b00da01a446886c319962b9c7849265298606447704ae78d8a1b0c66582711ffa498256fc7e51dde01ac93b4adb8bd6471244bc0bd0752225c52d4ad1858a0aac58848978b7a35fc01d808b002a018c03386ef232a50ec44b9562956b3214a624aad89ea1c0236ec4f50db905de213919480bb05dc02e46dd8df61b72083ceb91ece041c6e94a79a4e209b2513c5bd18e2132c245956294133d747ce821b1e8d21ee43d8fdb204608548494273aa8e09ca4a0ca272c6608bc4a0475b8eb6380a500d029214a08547f149f38082498a4f7c23d07524f448e749d98bce3b2a4d4c5890b0d266e2638c78932b313c7d685031f0125f6939930a92ef49b44ba91350d5e44f24bac6ab0d6a44da120c24104e125c68f4943d27b60814a2794ac92974fbc3c94941842e37d249bce051bea086c71e4935a4e201a449a461f84e6187c13645878b0e55f41c7458b8b164cd401c4889803e054404b482382e206044f747978aba2f8232bc46108aa387a05ec0bd132637dc05e8fa709c6195c7d8855d16dd195e05e857e885b10b40f0457f8aa22e0207dc47900821202069c69d108502f63cb857f0a8202f407d8fab01a6208c340865714660eb4a3e947f06fa466c0f148238afe37dc07d855d2c4e3e9a3cbc7970afe150405e80fb1f56034c32b8a33075a51f4a3f837d03c607b4ac14797932a15fa379c7671f6115fe6fb8fb101f61d9a1eac359196909d62138f0882231ceca9d40fb81f61072087c56917ed03ee07d85990f8e1dfcb1887cd0fe2043c2e1881b0222528a0bac5c32781043e08791f301f605d4a43839726b20b041eb4175a90e03ec3e3877f22ce04e42cc96310132043c2df80d3075a0f5434092e5096e05d49ad882304ea352c1be816d06224f1ca4d868282eb31c420680f103c61bcc0ba944487ab170c39d80fb0b321f1c3bf963122ce1f343f89179017a2ab41ea81111ed50f562e685012b85043e0e980fb072e521c9ac810f103e1f3c1eb83d5058e0abc1a58ade821f521c9ac80fb072e15fc08783d50de20d2c5b3457f9e06170c39f8797178d139e2738bc6821f266c1eb83b5076e154456d40fb817a043c07d80d30b7a15fc444869d19ca535c96f8ffb125f10c43304889902a45e449b89408aff170c39f8ae6821f02f44a5859701f620548bc881322ea034c08784270afe24bc11e869d099a4a5433695948aff170c05e88890afd0cce2a889bf17d22762087c5c3017a252ca4f80fb103e1f3c409917501a62804497810f0665252e05e80fb103e1f3c0e9948713be0abc1b0834b13e1250660e89d8926f207c3e78d46925f27145f489de9113139c26e8a08866712b44f840fb8b2e222405e892f01f624dc2738a111282535c34e8332928330344e140fb925e222405e8a1118e203ec4ef82af076e0a4249bc5cb0b9a16cc95d492f817a24bc26e8a0a925f02f434b85cc911302f45028a1109c624ba3f3c2af0fcd1a8e9ca855119351a5e2a88a108207166408144bd8aaa298a259c5990b2627da205cb81164a54dc4ff42e9a6b609c2069c0d3017a222434082e90816535c34e85c30e7625dc34785c30e763f1c63896132b5e054c2a093ff129615d45f081730979102e05e85c30e763e9c4a085ee85d3034c4448681090a16f40d382e9084e535c34b869b02da15745f7853b0aea161c314840b09650ba605e85ef01a6222434791f30d0202f42e1873b05d223a44b8893685d3170c39d868f0d463f1c37382e88d471a3c59d86e30d4625c6271914491131a3c6fb8fc72482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc2d8888312f113f61db82a3248213f203dc07b17de16c415783b70a9622c203dc0bd1aee071415783b700f62ccc3398a969aef02f44f385990f0a2a5a5eec54b015d1f062aa855117350c0601d8ea8817b02f43e083cf1aee358c6ba40bd9aee0e647d583b706022fbc1d685b1110657a42a5881517ba0d0405e894286030f3c6b18399079e0edc1eb83010f8d35de1578d75879e1d2a6b9c0bd102931be2a18bae959716645654c4f81761a0463780c285c30e6c09c82e1189d35c663687bd0e41028e33980a32a0e504a6b7c3ab2b79242e041818d121535b639b8d5285e34ea4374813f05e1055e0ab84fa9ad3057ca858d6a9acf0594aaf4879877247ec3e287c722ea072443c81c69acb0ee440cc5a5103135869fa82219a4a0472109c2131bd240441108fd09aa3195c6a84d5f86e604da6aec00f001605fa109c213042a08b46fd4213a0a6084c7294235846a3574114822b1c9d357670d822d21a908d67f5900d046a379a32bcd5d0cae32f26aec44f08b611747114d559c7a581c2248e2c9aa3388471d4d4d809610526a5d58521bd352611f801e85cf0b9c19a4b8997120b0c1548b0c97132ba41568b88884703b4211829a924701f42ae89229a8706640ca80890ac134360ce8305032d22962de81610a7d1ed651987b500fa01923dac0a9146605844b88d0d00c9073e3da88a481c709dc2ba8573094a073c1bd80e301ba17f409b4d3f810609da69ec1fd069a30a4a5390350316413a69dd51d032905f634e817c9a6f037ca454c9986e6326269ac55316d934b656286769a5718ac33148e7a4fa48ec08d47818dce04fca9b87812869227646e93e9113904f638188e716c9001e094813d000d34a62ae847a9013347404188089a4f147c9048d6a81eb022407a48e3847a238a687c3591a1d22264b8918681d308f4074449d816e037424e816911113496073801e9a4703b43154d1d986230a41be816302d209dc03293f4901330a4075816302d2019408d45a38b46202213ac2750cc5000e001819c9a374e1c9ea88dc81d322e41e580e89a2301f400f4d0f859e547a686c0e700e9340609f8d009a0b1f3c416c3511059340e0a3814f003d34063738d0099fb198c7b04cf382aa530211fc23f27e931f615e8c7c99df1574a554b9189e6151c34941dd9722050a0edc1db03ba1efa676c8dd27aa4e22674c42724ca22da284c4f30a110cc6279833083db07b400f4ce78e9a0022672d2f3260e4652670c065264a049266fc3b702f515662ac847899b70d4ca0b44a38132128a66bc60d099d3346ac09620838318e46b2866082930ebc67681490cf2070260fc5a1183d17ee1db8343059617ec5674cc7868202f2660c559291d32fe16194bc85f30be4a964cbda1de44b422b8e3c985f188c61784ff1e1a145c83b4cb99da213fc7af490f890618ec23d426384c6243a65bc12903e5307e15183b7183d32d639c8fbe99631be465f4c478b2e565254dc3bd0df2311a4c1c983013a2a6a654c243003d123e424848f109d30fe15a8a2a857f0afc61f4ca58486272a650caa116d62b8264dc6df2b85324e1c183750619127e057849f1311323e24f8a5099131a6c36540e981d2540c6124c838e761b2a03fc0e700fd21663e2885925591cce39985cc80ab0e6402a4c7f8b8655aa03fc07f0245272e1e3924e927b24f405089ca90ef207c3e78876838700d40e14c7b90ee2d32069c0ed01a50fc61d2859507e131e6076869d125d315e11e9460989f097c04c84208cfb0dac36442e3874619cc33e80a30efa1e0ca6887bf0f4e0b8a61ec2a12b3930de4418a689343220c4d043e58b2a0f925c1d41312d12a0ea098a2c94db504c515428181a20554a55427d9eba0a0413e48318cfe20c213ec0d104fa3d72142ca6d050a3b0c13f8ebe938f42248218217218d09f613e8b82927724ec04f80a1138d24ee541893a982b26944a280a312d129b6846904504fa3b22530ca6d09c22982607d39714d125f6361897c9113180c4444c0d8352564a283c00f0a0d227e0a5889e8bcb00dc96842c780b6179215fc2bf01fe0b1a334d2970cd125d635b8974924b0d744924bf38a862fca43bc35510ed30062d483fa97df024c057460f88d24c62204c60f0811092e1a8824a84bb0e5412e48c5872e23124d1c3b91345179631985e48d0b0eb43424bed876e0ee451c4be7876e25ca5f0c3b917bb165c5edc3990acd2f662cc83970acd2f2637189f6880f0dac2034b7b876e2dea5d8c7cf16d52eae337807a972b504c54c4b918eee00225c1c1231f423f5c7a343e587ca504c339856b26f921fe43f899296f70a8c339807a96ef0eb405e4b6b876e0a8c9564b3f84fa40da567c395180126760328120922b19bc56742bf922a2bac15f8a80922b0acc1528aa891ff593c57648d7a2f60df446b8baa90ff2bb4555944b16f1208e6c38a96858f0b1c47f82bb151119a69398668886b0e940d942d7878608f43d6874f1336537a0e1c23d05ad030611e887f17a902f68bc80c0812702f40498c0b1229024e05e8435122a45bc1d9837d06f6024c6428e170b2e03dc3b38d0f0b92204c8ba85bd146602f41ae8093190a385c1d48955167e07240e18823029a034444484331339245605e8093190a385c2cb89ad0ece172440a917912292cfe4a28b2b935a2c7e1d288828de7) (ReplayFast.packedGroup 6 0xa445bd84dd0ec61732148c29114d10cce9ca884f0ffa1b8c1d285950d46220c3b4939c80f701ec199882f0b2e519c2d985c90ede20523fac35517b110e62d584390172252a03dc33300f6056c417900314661fd41df85b3111221a40e480d111db31c43e048898b2e0efc2d988b10b920a8c40a89d528ae2b0a434c399077e16cc8ba8868905f0ccc2d99003105e21ae5fb8b80905f20548bc8b81272a27fa3dec37d06e24eac5f7433380f6056c03783328ad302ec35080c2897b17344aa84e314cd0cce1998a5905520edc538859305210cce2b483b70b2e400c51987f50f7a1d8c5b582a30f8a292c8ba83332bb20d9c5018cfb0a0212f2199c78506651fd65f780c306cf15741b347bd8b2e15a41db87bd105235ec51647bd876e22c41518a2c8ec715445124569a00626ec1d28a5728d6220a145c5990b2626fa0f9c5e113710776424885322ea1d5c0e38cf31b6505d6af1935081b302ec138407b83e62f340ad807b00de05d42b481f3170e0ac41df85b30516360c2cc839719f60f5c3e287c722ea1dfc0e485cf2c62035c06c81290062154448d81dc85172e1c15885b3077e2b2c50b40578b320efc2d98fe925ea172402b80d7102a45e43b141f382b615a4037807b02ea07cc14587bd0fea0e5c1df85b30aa215545cc886922ea07242e780d102aa33ba3fac5b30732220c50747bd8b6628742cc94710b92034440a877f10ca58c2145c3bf0b6603fc15887bd0a820a2c1cb886b07ae13843e291750392173c06881552956154415889051aca21e2145c2b1077e0a2c2a88bab140d0a2e2d98a03077e31c4a6b80d10d2207243c791750f561f1414547bd856205e20f9c5b303e627f41d2888316fd07ce2d981f3172a1ea42a887bc8fbb038426547bd96222dc23d4c5410fc228cc1b3c427011231c423d80e701c20d9a0f9c15b077e27fc2cc8fe925ea015c2d985990b9220543bf81f3025236ca0f9c5990b9220543bf87a911da07ca3d4c5990b92515c40a4763a32e1d8a2b4c06f14f601bc0ad807b02ea15a453f85c30e821ea22c3c0890b0d1ea61588f6a8ad326ec4b68a5d0b320e9452b8883272e1b8c3518569109e13843fe8a530a0a157404483fd291d1c8e0378a5e82eb312c0ba46db903e1f3cb0245ff8b7a510a0bac1750b8617fc3a086db20061a2c7df891d158e2dec5d946db8b6623ec55245ff8b861d0451994310ae219e42ae807d1bae198c7b582331f7105d60ba8c4b0bfe0ac41518a2a8bff29741538a2080f7170c057809300f5146e05d86a0881b0ad437a415b82d62b5a046c3bd0b66165c2e48fe925ea20540ad877f0ec6023460c43c9875a35cc8b9416f859e0ebc0a6943102de34ea003c599077216cc409881522ea1dfc0034367881a007a003c5cf0392459c003963086c745bc1bd835d074e546a001c08906ba0d8c638855d029e0384001416b82d601bc51c83670b660f24625851a879316cc9ae916f1b160dec1e4851b93be0e946ba43c986ba0e9c0a684211a76029c058816086cf05ac1b3806f079228e21b1c55d17a105ae0378a390b6635dc4f2806f147216cc2cb85c9102a45e41b1814d02d62b946258fef17de25ac28d8ae28943015c65b81b087db057c1c643c98b662a2c1d18d7486cf024c9ae8d8a86c7275c9ca8ae485070e64441416b946216cc0b541798b2e17fa0b5cae52b8a220a03dc2bf278101be037807b15da3214a768d8a80df01bc616836680df01bc049828317de53b438180010df22c62037c06f050625fa08ac6db05b501be1f68367190a0a0c057806f079212842d89477152d01be1b383c505060fb403785c122f6034423184e328460d8c0bc89e725c601dc043811480df0d9c1e282830b8201bc0bc94232b624592037c367078a0a0c1b1872300de4b040b54723928248ec82f882f1e690fb61b38283038a0fb4250c4dd16650fb63ee83ab094256f40379165030e06341f643c99392512c4f04367850601ec59241798b821f940bc92de86c70a84155895885131be41a683250f7a1c8a141c07b050630b46be959f0e062e1c2a58b4d2b3e2e1c37c8d3c850701eca748282850f1be44c4428393260f241b38bef0b3257a440988150efe0a0c6be8b4c85071be43db87a9035a0aac144894d05061a441b180d1036653c492242838f6e1ea4155834d05120a0c14343c986ce2aaca3d877f102a23fc2cc95e9015e0f244448b4c879305b41e4948106b259043fa4367a9d20d9c4ff4b958aa227da1b3d00313262de45c084dd28960d9c5f78aaa968f2e545a3451b89ba0d9a283c9d509d724a4508407b80f6360456b40bd869602f203dcd8100f62fc42cc8c3482d303ac2e08c3118520dc40b181690cf2141c46b84ea893b146c66787df028a15dc24e4bf19852058c0b48bf10cf2279a61ac397076e2fc404c96310efe1f1c15483d697e330c41be8c29186a4fd469f40c381761a045f880c29b0301ec6c08d7d2b3e362e381800115c21be45854d8596ee20526c1c54b0aa228326c0c3cf0b861cec1548f6a9afb0f24167835902d535ee15182908b470e5c2cc85a317ca125c9084c97ab3e03ac2e08c2902c605a43778677257a231c983407b992e01ec4b94c9780f6325c5f785b11aef0e646bac8831609325e54582bb1ae913f60c78a5a817b1be464b407b817a01ec1cc84fd12b2)) (q (ReplayFast.packedGroup 6 0xb3ca8e4051805a01441f2828b17ba28cc1dc85b31f560e6438a95cf2bce1b6c37089a1056a0f5c3e287c722ea1dfc0e4963101a2026419943e580a20e6414585b30772040c1608c1b07ae1f148ba81c901a2152c0578a0318e21ed2145c05103a60a2c1e7835507c901460288fab045e10ae1aa88a0845f074c4aa405180a216cc1dc82c1116101460e989c50b4628b2016c02d045e0d641ae834103a601442a0842b029a462c80181970aee16440aa86330b661d8c48287e10ede0e3423f869d26691d8e2d98399134518ceae6896d0ec6361caec442b88560144016822f06ba0d042bf85b30a820e641dc962113461f143e3815522ea1dfc0cb81c9027203448b394ab140510ae028822f06ba0d040e9828b07cb4aec4b6876316625762028c0510b6608bc1ae83410b86165c2e4881f0f9e588439d89071ed50146117835d0682074c43380512862400c04c81411442253c52a84dd07c905061b087cd0fe210ac5374051845e0d740e9886706820144a3581d305160d843e3877f01bd0146433828b0b92207c3e78361123500b616e822f06ba02bc1ac81d304f2170c39d87031bae00042a583411f62062c0c88f011dba04a40288519005a3e649678f55063a18cc0ff879b0eea05042cc881a923728844a3894e920f2aac15b8992920b15445a448a18b660ee45ed481b8b62206c2e48813102a45d48bc8d2f17c22d244508a989037219c2cb85c9102a207c8bc87cf1a66206a47dd2cf256618f424047bda59e1ef495948bf859e502c4398d02911342f428c90ca845f34e4117487383563292117c5c30e76375c2e1873b1ef608bc7b5471d8caa1c72434c1290bcb10248f185e4813f027c4c1484180023bdc28c8f8c905f2aac4508b80903728841d1939714ad121e53a934b1459037e4e2895528da28b204bc24301be121c05580968f7b191c29d47aba96a048a3c7c677096d1da60768c708eb3280445f8d07140117f6223911e827737f409d95a52149171665494de8acb425c2b286ab0d5e45222b2d1510d6a452a1b1c8730a6d0cce1219310852334bc0af917510264e8caf485650b8a2a6a03aca730bc22892001c00300ea0e9c037829117de0d7441785971b5e0f841bd83b314f6285c63a878b102a071c0e485c902aa03442a0819d0242066403e80a90bf90a460018075074e01bc1ae80af22de36bc1bd83b314f62b241b18a171c3231d45da878b038e07240aa80d11a76051c348427d86ba535203dc27d13f1000e03a800300de2104199807b18164d74148835d0ed216cc3ac876791f627523acc5b31c32141a03dc06f02b60ccc03d80930b2a1d644b480930b2a1d642d986db9c321c5203dc09302b601bc19985950eb225a40ad859500de0ccc3ac94310132024c0a683bf03460d741d3823b17060e8c339807a86670d7436d8c0b26ba0ccc148ca3301ee020c03e829086671da419946db812610ac40a9179150510ae2ca881b09ba385caec85c8800701d41ae815b0006210421587690db616cc5058b1f175d1b6e8b7837d06f60d746058a33077e0e9c3de85970d22034497a85412ad219dc07b93f51a065472348c123024201f433b442b82b6000c037842b012616cc55d8929175d10ae801859710d222242de8093077e16cc3b387c108560354483878f0d221eac36d88fb963e2b0a444c5b31d8a2caa434c0930b66141a38ac7151285210603a835d0b8653523dac9cf1252281a3b4ca33029a50c405380b10cf2058403e81948e4712840e34715925224e237ac1df25c91b6e1529274800701d40ad806f0005097e0418d108007097c537835d14660e9c0018c0b07c20df407b808300fa007c33b93f480070d741d385c30e6e4dbc7bd800312e2198c7aa821f1f711b3e38a819c84bf097c53746978d9e30da12fd00301260d741d386972bb21d8c95d82a519fe51ec04e823b0746068436f877d0f061e9c12c81e706160b24167825f0f7d1a5e8018093138a0e9451685670b4733fca3c86e3105107ce0f989c28acf25441f8ce171105097e1dd8a5080f7212442887bf0f4e0b2495c825e80eb01d4057815b00de01ec1f88a7b0b660edc2b385a3142d159e6258c1f15910fc603a8b8680f701d403d806f14d62dcc2d9839911062ea2199ca2d1c322712148c7b51a9101d6148807502b60ccc1f88595077e16cc2b386970b470aa42d145678b661b6c2e443f1905e28cc3b485950eb20e641f88c1f2b9d0fc66b186f486670a4403a815b00f60ccc0ad83f110820eb42cb8399077e16cc2e48567102a331c50543f18b2e0e6442086f505462aea199c14d077e16cc51983990b2e314c4d085712862150433c856700fa05c41a0819485030e942d992f51fd217248ec84a080eb01ec0ad829100ea165c1df85b30e460ccc2a087e10aa227dc1f8917503920a040e34333877e16cc0d192f51fd2172440a877f13fe0e94199836f09411c8e5b88b1f13e901d62cb87230eb201d4417cc4b17dd01d60a683bf0b6628cc3b7918b0ae250c42ba85410cf24bd403e817101a2065419680748edf2574494898c8e47165c2d98b710aa2220c76283a31316312c551429180de056c03d8723052229bc408876e87932f641a083c88edf29d419989c4852328cc1488769a31650c433c80e708664652148c597076e024c50f91fb0f8e1f348bc87f107b2) (ReplayFast.packedGroup 6 0x54dc3bf88150aa2043c34942598dce0f9208fc259068616642508c8503a6047c2158b8089430d0c12c811f17822b0c2d8946728f110ae56187851609047e12c811f13590d0e5088259823e0d0c250802108561e0c3bf87a7102a2fcc25e839d03a602bc6428aed13262aac11d82a5013a07a412c44bd964a32145a044a18686047c0e9806f2a6e1dfc3e3813f072e12843f382c1117a2a2a250c3cf17ce358c67d442baa6e25fc6348a96868753b41a1842b190a27fa215c5c10686285c4ff8bf3078a204c252880102aa101461543438b8246040e9806f068615b44ea89f10bf6277a1a1c1d300de0c841c983cf023e25148b483d70cea1f32190c3b713bd047ea02811f03a60c84616806f192e2e045618b5d175e0ed41a18c768643074c037811f2a6e0e743bf87c7102a325c2158bf300de0c84480954e8643521c03783211941047e61681d32b3e501408f8a16890f152c1b0442b985a10ac236d59f170d10ae0108b79155633b459244058df227c208fc11f185205544ea89f113fe277c1a18acf27da1f121f2c3470e410dbe5e0946716ba0d861a38cb085130b2c14440e5942e27c437483470df20392145c54308090a261a3889c8507057c144416b869a3b0208fc1d300dd039641f930081bf025c34880e5005b19dca03801e80430b74016806f000616c401080df023e400c2cb85112c5a172440a917915061a5a08fc9bf125226e206fc2dd005a000c2cb854b023e037c16e802d02d60efc01080030b6217247f48815103e057c8bc87cf05160534622816f168e2dac141428b85162dac417428b93a230744e6411f85ba00b400185110b2e2f7416e802d02d6000c06f811f06b20b3c01085b11d8a1c543b78cdd0dbe322a06fc2dd005a000c2a5828b05ba165c016816b077e008400185b10a22170c2e48fe9102a05540af87fb01be04e40a6935d0a1227b2145c2dd0b2e00b4001828b0a222f72145c2dd06ba00b40b583bf0042000c2d885110b864bd47628fe901a21c540aa814d231624941b7846d0ac1047e2d8811f0b260a2c148898519f22d22145c2911539047e1df85b11fd21724762836102be207c5d8898080430b7401680030a2201bc010962d189220548bc848680430b7401680030a96047c16e802d02d60efc0108599000614442e18c491fd2205440f81550efe45e43e7965116d604e406f882e823f06b416e802d000616c43b340df86ba350a010c1ad05ba00b400185b10a2201bc010962d01be0e84a3c888312a1037e16e802d00de037a010c59905ba00b400185b10a2205ac1df83e5059e0d6408f828b17ba31247f48815103e05543bf87cf2ca22dac09c876f074e0082145c921256d047e2cc81ad0a22047c1458ec5102a515c4b143e5877e166428883e517ba31247f4881502be45e49ca8984881b152c14043e58b32152c7624361877e144408f8ec51fd2057c4ad41c79092214c8ba8757038d07ce3bf81f2838f071c0f9d175034607240ed84a0828300d43f14051902a45e4a098a6e805b0144016918b0ae615dca078051005a05bc0a68c4503e60f3c0a081d30b861d043458fbf07ca29241b082c3187d0f960a68c450f8e1f348bc87f107ca15c42a0855d0b9a298426d8a6c87cb165cb168de52c3907ce0a081f286df067c0ca85412c3d0506028802d0282517c8c54333922a2aea141cc1d15390506141814082df0d640b742838a820144a338571005905060a0942d0506165c1f242838b66165c2e4881522f217845c641418b6650b40a08aaa83bb16cc0a0c2831585047e2a5878880eb040c1dc87c1135a02241aa811e80a3074c0288a2d00a2275402888971585001e1dc83a50b66068c2e494711fd220543bf836f000e1282028c1d303ba27140ee805103a601d4199814114ea3864767881515f229bc2d78485281d0506a1681dd03a60502199c3a103ba0ccc0e9856680eb074c199805103ba255470c80751b5e29fc537876914ce1384351882880eb165c2e491d700e90506a35814083bb01442cb81dd285a0e8c2d983e5110627da1f2c39508190776028942d0b2e0e842d985c9102a1dfc8bc87311a621d2a028c05103a62042028c0510b6613aa028c3a11c321544a16805107ca1f041dc85b30a82022408f834103ba1c648c143e596e21ea4aff433381fe00b2140c5b30b9220540d183a511060dbc14040df8b2e289419988530eae037a199d39513710a2e6248bf313a100b6016805180a250b42bf402d80a2074c016942d0ede16cc4a7402da85a0a2c2d985970b9220548bc881322ea00b419983e500a2170c39d8aab26021b7c2158a33097a064c7d844bd87ca05341d7951d28c6324c1bd803f03ca52d2215c0af1a5e2d321f2c14d075e0b3c1ac951c86670a2c2d9833328f2141a185c30b006a22fa199c5b30ecd0a2e02881f383a607cca16946a83e7074ca16814194ae24a4510407580ea4e540f9405183a601440a095d9077216cc2a083992b9e579c15a83d70f8a45d42e781c902aa0344a558bdc80a30a2c0a080510a9602bc2d982c10772232c1cc83d70f8a45d42e781c902aa03448018541295658e2145c141079e074c02890030c6505060a08051269e10aa0a0c051029a0ebc1e7802d03a6219c14583610f9a1fc48b985b1015e28cc1b087cd0fe2050496381e518e212f2145c3411492))) (q (q (ReplayFast.packedGroup 6 0xe8c28e8a4687e316f41b1430780a202bc2d889288517047c14583f114cd0a2e14585930a9e138c18385b30b8e20548bc934a865707a43298f38860f008414584e300260cac08f8a470dce10ac09c8ee1084216ac04c83070ad6505453743078a9e0c1a215c54f11fa0c1a145c0510aa2004c195811f004225544bf85b3051658ec183428b8756069401c85ab037e04e41c5828b090a13c493789b0874310cc452432b8aa2047c01083a10746147419543a18742164c2718733090e0fc62d989288743014408f894507420fc2195c5671479093649e89ea8417082caee82551cf1082e80386a7212903969bc923b033d0146009802100a21504072820b2836240c195842b011218ac17684a11ade0b84126420b802601442a0811f00420cac21580890c560494068809904160d6c170927d049a278c51f8b130b660ef41cdd0d118310e46367819e849b07a46df8f2b04323cb2105c0890d9e2f420e3c0890c56049404780cd0086011c0cb948f1ab90396028801300420394a0d868f0d1635bc0e385511672599410541c78656096c0108b3a81cb014407281c707220cac1cd87c10b662f1c2868587049910ae3e0805087370cac50841cf86ea073a1c8c11f14ea0cae2a88050838f519c02840e580a2047c010854b0aa215544f18a3f166a2ce45948599074216cc2868b2f0bc2071c1df876902b501462cb80510b66143c07242ed811215743158125011e02c40b0819710c2248c21784190cb21202170c06b11f50396072805180260cac02889032836047c0108a4714de504c339884f10a21ecc3d386e50736034c0f48a3b085650d451782ed04760b82072c5b300420e8c28f40518b2e004c028811f08720d6c0b983c11d5e03d41b9839106721bdc07285b30a1e047c0098439078201440b9835b01ea3abc1c8837306721bdc07285b30042147e4418b3a81cb00840728a3f147a4e5c371884f0ea61c7221cc11f0872147c2d985970a1d147e08f832b0872165c01080d302b60efc14089e68873165c0108439148d0cae00980210656506c6b7851f0b861cdcad0451f8b861cdc345802103ae3efa284d58703290cae01085c30e6e0cacac885b30b2e15b45a2432b8026170c39b80210d1e014408f850906b605cc19580f50ace198c32a86e522bd142601089c5148e0e840f48a3b05e229d221cc9c5068729d4528813f0eb90cae08f8342849b2ebc3c08a0a843b043c5e341cf81da4e3a072c9c514ea299c09f81ce80a303942ca832b01ca1654246811f1b5e01442e4420b8dca07a480a41698a3e2c62072c013023e0084072941b12062ccc5378bb502d214245ab40e5823e00842cb821d01ca043c1f7843914e103965088021023e004c10e86e70d1e03941ad8a0b2846093410540e58b2e039210ec9e7074208742cd8b3a843b29042d9821c8b3716c4441457f86a607a43288fed26ee435a2b8c291163115b63a885e08acf26f48e08a6283bb0e7c441401383ba2aac0ee857f0025126e1a981e9056e320221cc5b30a1d004e0ee811f0042165c009868f11d23eb421c855d09360cae2d9832a8937126c529443983ba004c2cb811f08720cae19585c880270774009811f0042295458e8b710b660e6c441449ba82621443f788530fe219cc24d84d5242616cc52b41cf8dce0d4c32a81cf2869142637383471ae1141e373958e89d71a7498e44398b6216cc52c442b873607a421541dd89d610e40ee44eb887212f608f8a2c8967089c1128e3c887310e425982b5184512ce21c811f0042291ca0988550f9e22a224dc4d50b2a0ffc499856b093510e6010811f002629bc2d983951922220c59740758b6201d210ec883166907261da960e80eb152c49840138042047c009946b10d620548bc89988027004c08f81dd1459004e21c8075004208742d983b900261f148ba81c901a21f343f882bb02f20e5462984bd28cd08761dc821d0966215225ec8ed0de22be45e3862d160912ce3e795ed12fd12ae5a78bf2887301d408f80210b861cec4aa82bb0d1e29d437190ae88570d14abc407580ea102e6028375188a0514acb80b927ea3584370843886c32e048e08b24869f043c5c042df877e2bb2126c1e913cd07660b887ac80eb01d45c0855100ea12cc010811f081501d621581d900ea12ac0d8c021152d01d60ec83610362043c1cb807483670d3c63541b1872e16641dc85b303462b2c5ec85c9102620543bf81b103660b7c12687be86c307640108b3b0aa20ee42d982b51595076650885b317ee0d841dc81d88957043c56144a18a962cd2215c11f08560d0a243c11f1389102ea3585c9102a1dfc20543e58efe0f92215c11f138a043c53a43e590ca12aa1b0c02113cd0d0e0108a4685c7054c0d492da84ef30544d341cd847606841714169890e2d5208fc1690686074c08f89ad15862ebca258b0482c7003c0a5859b0fad0096acb802502c623c413b4025879607342528145004a15f46af434382d2047c1a18361190a075443f4361823e05a405785b10a86074c03794ed06c24ea4183884f09ba1d4c12c8b5686c3150c1b08988868705a41cc8343015e51f40ea9487076601bc1f282c107ae2bec3e343e5879e0f921a1c16903a6150c2d883cf0b2601bca76935906860f964b98d632b52262208fc1c5023d0d0e1cc82c1241d05a60b4811e821f) (ReplayFast.packedGroup 6 0xf6c6378ec486cf0a340578597135a25cc00984ab17e6150c1df83b112fe20547f4814d22f2057c4c4890318c2326c4c9434f835603f20f6c3ad06b221cc1de82cf0fc6502c0f6421d877e08721a1d16b00250a36049801285070fbc5f741cf8b2e073a13ed1b1000109e631e833a83c709e40a2889f03c600540a842798fbe0a341bd83b103761f0c0df41e38b82052c0a2889f03c6235a0b1d47f11ca05b40b1424d880a285a04fc09f049906f693e9379037908860b09447003d07ce076862c83bb0dcc235410f93aa0a844ef40f78df22d32075c69d02fa03b443140a982fa03b434e84cd0c5620ca03ac39300e901ee087836680af2bb41dd8b4c800f001c6918007002601ec0ad80570152000c5a0823f021e138a054c3bf015216642a592f501a218aa02bc07b0026077402b80f70b8609f4523407b8026015cb1580f7000e02a42cc80eb03e608fc27186a1001e02ec25e8bb5179a362c26d83bf00f507ce07580570026001c11f8c2d09c629ec087c00f097903ae054801300ae58ac075810f05222d72075c01300ae58ac0548c2d14a20a2453a405781ee02a41fa80ff00ae07cc0ad822100062c942d98b4511b603aa110c2df043a02a20f9c1f300ad03de00380890152166407b85b3024a048c04c80d11126056c1df839a843b166420641f385be02a40038089069e0d4445640f7800e004c04480a900ae049404c81f303ba03dc52341f38b32224a02bc0a9002607cc0ee815b14be291c001854b0b62015a0f9c0130152043c4048a7481d70ac443c40e983e61f1a02bc3b70791001e054800700ae03aca1680e881d7001c13c85c30e7e2dbc5d38663197d015e00380a90026015cb158b53185a299c148800301d30d0c596408d8d723ee202bc221000f09e400985c300ae55ac13c801300ae03a405483f501fe155407584e1043a173440f87cf000e31ec45d88f70119001e2aa80a904f2015c00980e901d6138410e85cd102a45e432785c30e7e00e407f86630a1e367c003828f1649087600980e914be21dc2e640eb971a29fc2d983b90fe9015e054827900ae004cb1580eb0502087432786630bc508760548a7f16ce0a44001821d16890a060ad810f160903ae616805784f202a400980ff0aaa0a0c0758aed171a23dc02b8a5e81d716645f680eb05020c82075cbed01d50a0e2e1873f0026077414183ef08d90a0e2aa8fb1002607741a88ccd1ef509e6009831f04f202a41418a670b660e944418b9a850730b413c8221815216641418b6f14ce2fb4648828104422cb21a1c10f17350a0e404801284f3004c18f80130186202413c828302b602a42cc855506860efc1404343802629bc52384d506ba36142e64283815216642aa82830b6617248de881484f309e40098809015216642aa832105be0a02190ca47068616c400142798026030c40480a90b32155413c85b305be172497a881501a20f9213cc55514be29bc1f98320800f09e42cc80068a1f46bc054439d86ba2dda1a1ca5f148e2fb41e4432197da57b2141c0132c5620240548599068502a600981c9015103aeaf6918d289902a614180130112049405d8a0b0b2a0a0c00980eb0112049405980a909c612f418f88090c560344190839d13fe279c07bc0f718150e762ca80eb05060224009862b01a2202418f8125016602a427184bd064227144ff962b13be285c4f881fd07390c8619089c528e208844f34321864236bc1c983512baa2712141ca05002603ac2b48a0b002603ac18f88090b2a135450189c50b66171c40a881f22f21f3c0098809138a277c32a960513fe58ac4f88283000651344f3450d86b21a121cec2cb068a0e7218fc23d0d3a03b4a3083c7108503ae00980eb0752143450e80eb00260ea418f850d8c6202dc0dd891702360514278c23f1a490c7e00980eb2c5627c428785950a1a0b2c1a384f10dca51349e68849109e04e43db87a10ea60c7a278c4f113bd143e286801301d658ac28789eb01761b94a2686a1109e27a43a9855504710c7e1dd82ad0ca207f4b1f8237063e150403b93dc8a1f143400986e5289a213c5058753017658fc3508a028a1b03ac2e1873707d20d744f344f1802631fc07544bd89ee1e5a110c54b000503ae0758013039302dc1d881bb028a1f7c3188179847e0882075c9ff143a05e46488013138a325c07594052b3e347425e80b309b6231c0e44179943a13c40bc85b300a905e64f384f10a1a056c2868003056228442a181788a1b004c50580bb25d913c600981dd1389138e350807f00c912760b085388393004c0ee849d01d212f42ca8a170b6228142a485c7103e1f3c0e444bd8026127450543bd86b222fa04fc0ff013d0e761de8d6885e30e7417840a38746028a17cc38305f1128616088fe890f150432b42df87720b7a0b7cc4b02dd10e607385fe885716ccaab442182b62b521fac2490025000e16e8002822b04d408a423f815208fa183c5bd110100460c78010839327fc1c989df13e20ac40e441dd81d201ba0e7c5b107e906c63048f3480a31b848bf801e8027004c561801300a216cc0ee81b0823f073c92c4051897a004e0108013023e014459d868f07560084ade828b837232ca028c11f00420144508947b0f0e21548d78b3a80a3014408f89ac837307a459d411f823e0084145868f060e10842ae81b88843)) (q (ReplayFast.packedGroup 6 0x15fc56140a184ba01540b48281045e1b941a885110e061a3c14580ef004a028416586f9076a02f46d38ac304962eba050caa101422d5a145ca51017a29d2140c16904ba0ee41a883232bbe2d7212ec16904ba02fc9d2828112aa1b949d285a914ea070c60e8139109e21448dc81bf0f661e9c04c83b1093628b2140c3b900aa02fc34783510b523134aef85a1175e17d456181bd051505a605f89930dca0e7c2d4816917022aac0e193970272213c42891b90f661e9c04c849a84bb1ce4ac84169876206fc09c81c3170105060a087c8827b16d40d1859d066102fe19080bf0a220356001813c817f240c0018055017e03542fa8025039e03cc0b482bb06a21ec4601821d80062f120b4c00314520d441dc95df157d0356372800301e6073c06a815b06a22092050c2bb0ce6028412e941282b7000c56640d5800601540e7839f01de1ec41a8831b23521cba05fc0030e82570202ac15b00aa515456b805528aa056c05f897f0d3e515448180d4817f0154a2a815b017e4e940b481e3967602f458c416980aa056c0f140d5948e4adc3c6880502d22cea05fc05502b603540f1805528aa056c5238399017d078ea2a8b2481ab0154a2a815b12fd0156001815b00aa108415f896e80ab0154001828080ab000c5e2815b043a0a4402a81e300060d740a685110e06080cad580d51822293a06ac00301aa349c5b241e38006078a02ac00300aa2cda148c1c505210876481800302b6087447980f28643000c5a1429180060a4215fc00311e50a4610e88f3051b000c4d5428380062df210ec0031646000c1cc897b017e290a02ac00312f62c5c02a8a42838b071400188f303c7254c4578986838b000c58b88af1485056e0e2815b1609071610e82830dd2078c16e859d02b61a7c9d293a9109e1d4c0e2935912ae05ea0e2cad913a61c820adc21d02b60a340e283b7135a0abc47c8bae851f5994338866f15650a360ad81e3043a0a0c0e28c010b3a16a49d4884f0ffa48542a0828d055e0a8caf7850712bd0a362ce8cde8507000c10e82818a2253b409e41e383c6087212cc003182d087610e825902b62fb41608351180629d212cc5b502b62fb41cf8351043a314caef8b04843b08742d4815b17da0d441e789ad0386300c09c8a231ac508760018a7d02b62fb41cf8351000616d40798c532bbe2c020adc21d04b24ebc0ad421d843a264c25082dd11d2562210ecb81043a09660e780030a22240c09e42038006549a0e7c0031715056e0e7815b04064e3409c81c31609080e0e7815b15d6080c12d8a808407087457241cf839e056c12c820305024e3409c93750132070c561823b0dca1cb2140c28104072f1c101938c850345ac9c68139073e070c1598baf106a193c6008b9a84b3073c0ad82dd11d21a3c12c82bf1ecd09661cf916b043a2dfc5b882b3106a193c6008b68843b16a41d881bf040704e40e141cf92e6056c0e7938d0272070c4d641cf82b626342ce89910b5247340e1885102721e9c8dc81bf01320ec415f895d047620720adc0030b02056a0e1c4f30a8e0e2a0adc0030dca26cc4d593a90a8e213c0a0c7530471040e0018b0e81f30abc1db83d1256d03ce00189b4817f16d4629405581aa349a010c0031aa5004e9d486e9091d001e07685bd0872121469681208007000c0e98013017e000c01083ad000e46fc40a80f91891001e2cb8013017e16c40038003285a01544a289c513fe0ee41cc82c1241e150c5084013800e040c009814101f203ca0a0c15b00aa279a081c05502b6000c4bf89e7164a040c0e98a4681f3152c05f40f380062fbc1d488a71891024e242926e80df069434e806e80eb06940a683590fc600d44e5405580aa000c00980ef00ea45ac537407580aa02fc2d88003002603bc07c81a50b2a13742e58815102e207c8bc87530f9e01d452f8c470cda342c0498a47051e12b45284093839e02fa03ac01301de50b44818a4714ea09645284055868603e42cb8003002602fc049805500ea03cc69791750f8a12b2079cb5707320b0460d407587620694079405581260ee405f85b100ea01540af8fe9071a150c273405596ae01545b3407581260ee400180130762069403a81c3029a0a3c1ac814083872d143d78b3280eb0ee403a80be8127004c1d881a50006087404980f381e61a740e14093817e000c101942d012615c2101cb79169a13741f6409381fe004c04980bf09560dba0e1c23d078e24348e4820303860784137421d817e16c400983b10006087423f8b79171a172c33788df10262054592917522f2053469792230ff22d3210ecc7f002503e6003800302b603e4a16897e81f3000c00980ef047a0ec405f81a512fe264c07c814d19160e1c01a8f3281f3000c4bf895513960a444c4406f8b7a48b407c806e817f004c0038bee80df4b7c2d584850b162b14218858f017e13d437a4003800601bc0adc013000e0a0a001c00702b6000c51c415b82b6000c4e2800300262fbc2cb854b07de57a41908a47073a20520adc00314ea004c0498bef02b6000c5f9881f0f9e351c52f8903191d056e4aa800382b6000c14089de8007000c0ad859717d23b143c5877f043a2844a3d8ac30126519a10ec5430519000e0ad85ef12e6251416e821d0005056e0ad8366851b2fbc009415b86860a3405785970736056c2558b048737) (q (ReplayFast.packedGroup 6 0x8ac10f8fd08423414c808821121ad0bbe39c938d0e6d0b5e04781192ac5052e2d4918b02950ac686981b4851320c436486cd0d361982011c7270e52008a04fc0ff013d08e630c865c83c70dc496241b980ce10da0d7c00316ca0d1c5a1417b99c6094c12a8e7482831304293411d839e004e0018013023a050459e8a1306a246bc42488550f6e1f3c0f58acf14ee2c1c45c8c2516be080c4054141823a004c0a08a17270a4e940bd8351034220341ca82d7054608ec56787c52716300c5ac417ba70a4e944068b1515a60d2c15185a5112a301a0a0c11d07162d0208ec11d00261cec15a8054823b04740098141270a4e949ac831b2a6a4e1415182888283078c08ec013028205ec1a88239023a29d446e889d0ffe0da4682411d857a0d44352839504920ee42da81eb18fa2e4465689a30f8e03440aa877f175e04742af8b9b2846198c195411d849204740dc9423062504760d7811c847327141dc882d0f921d4c50885470dce08e20bdc1410026279c52382bd077216d495687c50f8e45d43bf8d4101a22cec2cf886520c105060a083510662004c0a08a1d138a0ee40bd80a913bd05ee1a882a3180628420a0c9e7148e0ee42da835501d1004e001814117960bbc009814107164e149d2880d06a20dbc2d2817b05620b5a1b7c9db05620dba1c5c351142e46bc42a87cf03d629ea1b7c351180628321a1c5df07f2000213dc0890cc5050600986a502821d0413d43238006286a13dc2c300a905061778351028206848d78849109e21543fe87cf11ba07ac13d8a7482830c8c009814105dd004e177801300062f2c50b8351235e21543e781eb109e1ecc53d93a516c234045e0401385de004c8d7884f0ffa23741a1821c86cf020c1654343802646bc42787fd11ba21543e7884903420d0c13dd385274a1edc1a88393160a2d749ac92270df209ea1a1c35100260cc68d788550f9e07ac42787fd11ba29d2009c0031436004c191d3a50637284405e89f080271a3c4ea89c50b6a068c3728a1d142215a42ce84f30a8e070c60e8a0b0026213c89887fd0abe141c54740e9abbe03a2177c2ef0d4a1ce418d42ef9682000c1778b4281d30ee42d2839703d6268c07487c485df279c17781e3a74a078a18dc68f231e2cea177c2ef148a0ee459c83552bbd0bbe2d2839703422a5c5238c4f0b6a2ccc59d868f0dc613cc2a39397091e3e8a16dc3550f8e07aa16bcaff0fd62b720a0c9c514220ee42a386e702820fda144cae105122c12165c06502490aee3728af085234edc7af428d851a2c6c64a90d70e264572146c6df101e32548a7871921b1086e7d6821b1f690a2e001892a850301cc060421b8e1e00020f2c0031a6a2df20ebc003174907166a88487038a32f422990fa838b117c834415180062c8c3738b7c8183000c3478d4a80e7000c1aa8353164500ae0a58917004a02bc1d8802b047a0f0c48189a913de02b40b082d7029600ac9e291bb12060ec41e1823d122e009405781a50ab615740c88039037e1cdc1c7857700e60b6c00b94df133613aa039c5eb0be60302015c14b004a02bc039855b0b6e16a401585d702e21cd4600866308664ed40a894a925321dcc03088d082a3240c0a540bf8dca2cea039c0030296009405781d7043601cc3479585120652a456d8847017d01ce001821b03ae052c48b916b004a02bc1d88903290652a456d841903ee561411a81512ab60dec1be826d015a01cc11041518502245c1d883dd03ca07140a8814502ce3b8c55a842d04dd05461d8860302a209b2140c91707622444678890906fa249a11ac0031ad907960f280810d29086e00181d70296245c01280af0aba240c3479585289e2b6c0fb88470962064c10941139f46374c0898f6683af052c48b8025015e0ec410d81d7028a08d40a8860323a21a0c0c193d125fd08d610d8025276602ba10dc003046a052c3479585004a02bc2ae821b1206245c1d8820501160a040c8818b037e06ec2ba80ad02a22ad4452822105b210c40f0827311a10a0600182350296245c01280af0aba022c34795850436240c10283b119e20fa41be824b297d08d6001814b0d1e561401280af0aba086c48b823484bb05c40c78067037e15d4461424b8d8a09ca11ac015120616f42198971074215d42c28ee10322063c1f484c90d8652fa10dc00301b6198c7da41e5885e02044e041d78fbe0ec40df81bb0e861a0a0e2c3b10aea13dc51a89a8817f02fc7da414b80ea03be2d480c9804a4ee405740bf9ea2086c7b340a18dda19fca96407580061a3cac2873b1f8d01ce21980811a51015600195ba804b01540e98003004a5154479802528aa01d4687807280eb000c0129455075e015411e80ef00ea23cc039c2dd038a0a32012c055017e00940398055017e00941d5938d028a052c9ba8607014216a40f28707037a032434581d718020f0c331808b046a0d6c2e2402581420154125802504ba0a04523916b07722a5c59d82bb26890a06050897e84970284125825d12fe208c599425d81422c92125c055017e1aec05081e50d16075c65a422f8e7250820f2c0a1017e25fc02a81e5285202fa0f2c02b002e1f7c0f285a9076213f40df41698b762242050c0a100aa02fc9c681390d3e05a41cf86e503862d7453a82cb068e0bbc6364169a71a04e430384d106b61a3c37281c3178e) (ReplayFast.packedGroup 6 0x1d6a0a3c3bd06360d241fc407f875a202406080a1004208fc315807f09c61a840768d030e8a0b440ca830d061252740b2860504c2598205bc741016d03d61a683f68183022403e823f014218c4008811d0bee0eb4010808315de0c34a4e825f0ac2578c0cc84370cc2059423283e5077a0fe405e83f280230284010823f0b7a051c07a81670106097c51984f70022179c21888a50dfa211c31f8c830181059e11f8021028e02840ca812301ce340c03a4147847e059a060c741091e0302050c23f0142051c0b3c17102c2059c1b3414781420ea401083e106f608fc0a3944504be06520a3c0d9039208fc05080210b5a0ea41f0837d07d21cdc1c0837f2c56051c091812501ce02cc0328d0309ee0c1c56d824b03ee49fa0a3c021014203d41d483e10b7a0e041bf81c901b208fc03e825f096a063c2fb943b08620042050c3a900424964b1582030e06529c1fa8c11020500860508809028e0084b158caf294e080c1fa836307b610ac255815f02060d040fe83251e161eec0c3879128ba048a133d5e3250907be89c8ead092a441a010c14700420724050811d06b2529c40483cd0e76080c381905b1b5a42c410c820f1cb6406c04482f305f6099c1444147863e0086050814703de238c39b8021023907be11a81ee846725d44bb86b10d7245620f7c74109c201520a3c0a106b20d743a0814703de04ec3828d2b01da138410190b083df051c1ae8741047e022412f81870cc6036cafd8759214a13e40f7842309c1051e1ae8359014208fc967814704be061c6ab94b32bf603b432184d2828f051c106c63d1b2e048a0a3c74104061c0c8b08e5b046642c2050c0a102e2061c0b382ca816f198c06d8fb88143051c2de80d9024a048c05080b3016e03b407382cb0e8a28cc27b82730322511402e868f09aa16b41c38c0d060e130c10682810d8e332c142428184d21a52139c1470246039c05082cb09ee1d1409280b701b2065c3a7829b086229e2103c039158902860a380d9047e049409180b3016e03b4073801f0e8a28cc25e84f70502342c14d9445156a0a141b9805d05f209cc10384d50142036c729821920a50a6e27b81910b5a2582142c4f7288a2ad41b9826e8503051c09180ed024a09a4059823f01ce007c25e84f7065a198c6614147847e097c0c6805d09ee16f40c98539288a0b643a784310e01028606d84d52141004611f825f0106058427b807d028e0044a22805d156a0dcc1bd82d907c2028426a8284802308fc12f808302c2036431885ad028e0c7c27584f700fa1d14008818f025e1d3c1408d0b0b1e12fc36486c717fe1354195837107520a6a195c24b06fa0f8414dc335050b123c7bb4281863e13ac33f95430cc212c20a3c23f04be198c0418161028e063ca22805d01b61a3c26a837306f6435c1f0848e828f08fc041816104be13dc3a78147259e58ac0f3c73b0501051e06c823f0106058412f84f70e9e066431885ad0cc601f43a284b1006a07dc2c784b50bd212fc14d84eb0cc6051c2588119047e097c27b808302c201f43a2863101b2079c01a95452a861ee49a08265093251140c785ad0e9e163c25f82852be618c4270962b06560e4c1c5836f06d22d141a282f08727159435b86b1089e442a195c31b055a0caa142c28512ee0e4a24cc37b05aa0f8424784e11ead051e11f825f09ee020c0b0807d0e8a18c406c8121028e126401a9543096a511455a957e896b13dc25a4499847e097c27b808302c201f43a2863101b209c427e861d288a126425ac011031e16b4297874e828f07dc2f640d9847e02ec0a3851b01864f7c03e808304be03642f585f305b2197c25a84e902c2511400891e101b6135439b915e89d3121411f93df04be036427c8727017613a428d80c3028e12d42c7807d05b213b42fc85f3081610dc932811d0752497c1f044b58bd6020c2b9850681b3146c06c93df0106146c05d85e7096a141e964879289fb0dcc6ad44b5a7be020c0a385e703ee01f405d840b090a08fc2ba84b5023a0ea4136838306fa0f84276c187121512d621888a50c7e4c7206cc67b0176036425b41478176051c0924179ac6e57ea0a3c23f01761214044808304be13b4519814727de12d47f9857512ca57ec0c483db043a05e47d481d70e8e216c8714147847e02ec09080e70112097c51984370be6051c0418aef075a121430784b50aea57ec0c3921c82f315140eb4147847e053c0a3825f02f113d6001839927c513b605d84b70d4203669ad80d889d701f4104440d88aa1f44403840c89cf3ea428a8f908007000c51b44e180062e2226ec00310e1136e001877a81b7000c06d44d580065612256c0030f6112ae00193c28943000c55b449b80065562247c00325dd121e00194ce88ff000ca73446d8006261a235c00312dd10be0018a86885b000c49644218006263a206c0030aad10160018bbc87f3000c5a843f780062d2a1fac00316c90fce0018b9687df000c5ad43ed80062c021f2c00317390f6e0018bca87a3000c52143c980062dd21dec00316d90eee0018a928763000c55343a180062afa1cec00313f50e6e00184ec8727000c586438d80062ba21c5c00314310dbe0018bc286d3000c5b14363800629f21a3c003179d0cc60018bb88657000c5d1431b80062bd2189d663033909f61b1869b1e11086e13e821a843f))))) (q (q (q (ReplayFast.packedGroup 6 0xcb4183406f83aa01bc57b8b9b076e4d120eac06f05522bda037c29b03ae01bc2d393b880df07b40378a051c322e4a037c1d503ae01bc5c985a1189a5154596406f857a2e9c037829a857b07541dc81ed057a4d145cd41d58536075453341ed95620fac0e98a6703da0d2c5028b2d077255421a5c1d701fe0f3c0a541ed83a6299c14d8039146607b45a983b90696102a1f5c1d3133e2ac453381d727a6281401c83b92aa22cb41d68cd106820d2c3428b52877f16742d08b8e85130a64972828919b10a6e20681d7084228145d08161274a0d6c5338429174e0fac4cf962b01462ac457b91970ce238641df88490d1a2e4c8ba80990b4e4b9414d8d4487d7075c1ad93a514ce10a45d394dd19ee2e4c55884d115ee0fac95b4429a49a075a206c40d16dd10860b0840d12062dba206c1d706aa103453393a502c110361dc840babbe2e6a04ec9a5140e027455943e78642087409f8322879314547ca42b3a6b64cda14fc6b922b50976336939a82c323bc5d086f916a505361d182b511e9009601280112c560aca00dc3a92a9220e4309801a815b021c23140258022245c1d4802b004a0534a18918b12060d7405780ad0aee28cc0b0801f124a065412e80610da60b4c41b829e875f004407942b386460fd407982bf06421dc410e41178566045a1cfc7351a110e2e3728b448713156c0cb4387873a0f2470c83b086db03c406a43538dc6151ca1340a186b20282140c23d0501006e632801a861301f427642f3870e0e2c1c483af1c5d0bc67de83090d561aa484742b987860f9c1ba828181460f0c07687aa846b17ac48f40a386b6028c9ae868f0dca0d4c7bb411b8ca20d4c38f40a386b6028c9ae91bb249a2a5c5a282b90ca2046a0f4c55f0d4202241798122823703b43158cfc8147028c9ae832081474d7411a80a3189e046c205815b064607a4178821c81470cc45db82350786315c0ad811b109e1ecc1cf86e506460a040f4836d0145046e11a811b078633c4197817c846b4d7411a440ba6ba0d4c190408d9f4e02347b544039eaa083c7a0429582764ddc437411b86b6046a08fc1f124fa00fc092411b8236047a140ccdb02b5046e08d83e882f705eca86411b878e49641b9833706720a5414080970dae359c12f811a87f3169c24287f685034d741e3925906e60cdc14a83a911ce0a041fc840310fa08ac947846f08ee0bf2201d25907520fe439a82728457100c1158fdf04624032115c22b044642721fcd4d524b20ea49ae83c706e60cdc14a88e70d860fe2201d06521aa089c7f543f988522992140c6c10d1509de124828104ed0f56902963486272b6c423427d9ee251a47b6416da4ca4a020b1c73b09aa5022078cc8501e2156c03a80f10ab6567c06040f182c603c40b68c8511322174633416381e2058ca3f93a52b3e05b464285bf06664fc413e8adb23c20f54300835f06250f56a3e837106f64e940b68c85032e3314a91831106bd07ee27f840c81e3321403a80f102da51fc300819681e351fc03b8a332b3e075407886e1190a0fe416e80d9057e136c210846b2c0a19543e587a3046e07ec0fe83d508d90fe62438421055211aa1fbc08b268610cc265419b8e92104c020819a84db0e5c5d687e683c709b4aa181e287e713847b543e5854e1b9485343bd8cba243c33143af8716111472443939e6a595cad18df487170e1c1c4845b088638c21c4c45f08ba17f21c3cd552c0e11842259112870315d49964377916e4b2210ad033042a08421b7c5272bf90b7e1dc82de86d3289c93243678fca4d942404351827a2efa16fc3992655037606e932683970b7c0e5434f8aee2e7a1a4c01311d10d162bb8ede86671a0c9dc428f8ab627f450a813d851e04f45e3828f0b6a167c1cb93971092214c8ba87571a8258c40688864851f0ccc53f413d943a0d1ca2a93d307322d141a8840b0d161b941dc868f051e13cc2a38c030386167460e813d0272213c8dc87fd0ea61414392927d056a2ae4248822720290a3e1dc8ac1051e0ad46514333978e501405e8b66865b16d4391432b85860c9615c83b0863f42a4adb90a48637011c783430b81ee2e1a184d0ab0d6e4502174cbd305d108be352822e860f0ee48bb8d4485f30b3c18593f28537034414d42f382320e4216cc6e50dc62a4214dc4850b72211433484ce8533169c4608cd4851359749838844850b179c2f841a7834e0d3a141c5a728210a0660a809d141509ce199806b8ce219cc5dd402985020d6c1c483c300520a645ea806b0f3a18f425d8bf9182500a601482730d3a198c06d8ca680530a041ad827306ee0a0c33180291fca1a22014c37704e60a0c331879f07120f0c14c8ba7050209cc1bb82830cc60d6c0d481ab00d64b3c00f8029008e100a141c73527210a061bb925884e70ddc1e183e101da0d740d481ab0dc209cc00f806b17c6332c639427380a619b41c48377001600a425d8bf504de163201ac387006a0c220b8d37f0e55059e6428c2d028f0094057411d97220a0a06cc1cf01820d4419040c1857e03ca050c2cf004a05341d780af0fc61b4c0b988ab067606542ae91f080ff077c3c740218c2e18743664011814200440e4811d00fe0eb406080110142008406c823f0246049407680e7016601946818aef032a0c240b287db294e051c4a094bf0c5e10ec413946908a6) (ReplayFast.packedGroup 6 0x3e042108f7e83b3029439c410f877e3e7207bcfb11f1611547dc40a5814a03a418483d3030e064c0c692150aea15dc235810f01ee01f412f81d708ed043e1e98193031a061c90a857508d60294074830906821a0c0ec92e9021e022c01d831103d624fa188d26b16f2491422e8e66821f176c12f80e110ae1b0c0908f490132117c1d28c190f0e21549cb8b80814b0c241e98187032606341a083b9014a48542ba859108d60cf434192e906a605f412f80e1047e048404c9225021e0c421a9c1eb12890cf60c980e906a6019c4138437067a578c10d435387a6064c2ed80e924d64ad4184818724ce0d841a986c308da11c21b0c361088a11547be43619f1e10ec7c043538326061c057834301d208d4423840d08ad029607483d3030e064c05285b727fa03fc1dc8341242a15dc34185db07ee4ad4974803b06a6117420f86c514110d4eaef8bae814b03fc18483d303260d0405785b524d60294ab1835301a235fa1a9c2c1195903a618483d3030e064c0c683410112122405785b5091e0e0423586e101ee03a4052c887077258843e287c722ea1dfc6a080d1014a12444ef40a5868a316c0528c190cda0264664877915f903a61dc85b5128a554407440f7815e27fc1a08b8106c20d6407b835289231a7442b448f83264fc41e9448987a6061c0c9848283d7264c1cb81eb0f8e53e44d6448390064852240c5b708d20e0429b447d88fa120487a842f2261120621f842921fd11f689090e7077e446223bc5b90fb9075e98381d688e30d243479105229a10bc89241d781c2215a0d8c1b1041610fc0eb446d80fa022490a83812bf6097c0708ce488d757ec984835e88bf116c4fb43cb8a2a144c794430987a6052c053c18d0b5206fc1b991b90326029c1c0830882ef06340c9818707a605dc22f4311986628420bbc18d0326061c1e985bb094a0f2c01f808700824e946ab837106f611ac188826702ed11ae1e993a506bd117e2dd84a506f64854ae5848888af139c77d440580020fbe11a884687a70f4c1ad835900e90f4e0c9845701e602241e9802506ba48ec1f7868f09aa1034202914d0d0e1182202c45b089610121f7c45701e60fbc12f845f2519119664e8cea844f0fb47fc822720e91186804904d041e426222fc45701e60fbc12f819300fa061c3de83d306ba009491d8089023219dc048936102ee198c23083130a76117c31d857d281e0ca494284d512fa45141df8fac88c3064c22b80f301120f4c012835d247601f40c387bd07de19dc9b081770626064c22b80f301120f4c012835d247601f40c387bd07de19dc9b081770a7618ec94284d51ff241d4107903c82ef21ec0bb8421077e0fb21f7c45701e6022427b83ef0626117e2de88d487df115c0798187032601f43de83d306ba009491d921e87db40ec839820f1fed0f4e22b80f30022115c07983d30112034c05b43d3839e115c0798089068201dc24d83bd07da0f4c1f743eda68a0fb21e9c3bd03fa126c1cc83d30f961e8c206823687df4d141f7445788ae009422f82b702b5117e1ae828a88af0afc1af406f88ae01ba22cc45900dd115622a806e80f301e4037445d89b201ba22dc55300dd114e272806e88a3114c037444f88a201ba226c45d00dd112e2a6806e889311340374447889601ba222c44900dd110e223806e88831114037443f888601ba21ec44100dd10ee21f806e885f10f40374429887601ba212c45f00dd108622d806e881b1954037440b8c9e01ba13bcc1504ed0cce2ad833280bf18d402f43ff88e24812050c16f01410ba69b082e885f30d6417c4013879e004a180c119060108e631e823887d703fc0a54057a6b2015a01ac379006907460c48c208047008c31441a7834e074202fc05f084a07fa1ebc6171a990efe227806e877b0ad4154842e876f188c28a85131e290d0e1a188d8874744a48908f230a76145c05743779e1e188c28b908286a308f41d483c3071d0d2e26a8f76865b17741bb427784ee2aea183c161098e1b2a182c63b05eb050421b42f399723d6215ec3bd038909f613e806e838b0714241806e85630504afe429b89ae01ba09ec30b027a2f32143c35116fd0a066498a948467107c5dd82331ec63e7c35c8fb284670a1c1404019846625dc00c8f62850f1acc35a8f5c85033e0c7b08f9d0d6e124c5dd425580fa495a128c61d245d02fe37180be83db0a1c4d841d79116075c73b82531d3d075e12882551ffd069624082f300dd059e01092c882c311f4581806e822f0ffc03740c98f4a1dfc158406f80de2dbc0648c0b01921a3c9d88fc68193032439a81d68193032439b811702c216dc2ad93fd172503260648a051c32045c5a9816115622e9ca6e899f05022bdc4b88d16822f045c5c981672c562ac20b3c0c91c32281208bc1d70b4e4ee414d40c9822e16ac0f6941b0192075a08bc1ed03ae4ebc5d381d7034a045c15e86a5133e4f4c3458166834b2e4c11783bf022e4dd404c938d057a1a944cf8b9b27a61b8c3458ab1034a3eec1d18851060a1e9c4679418834b504c39586e3155d059e34793b11f75045e11793750132059c15e811717260f0c9c68039034a168418394130e561b8c9d882f5155d0c1e26f88510eaa4f2a08bcb9309be299c57b85a1022d0af63378b9283db01bc5b741d587ae1f140d081db0b4a21b43e3877f22ea)) (q (ReplayFast.packedGroup 6 0xa3200dc01b006a03bc0008113035e041c014951901c9041e01a80f101fe0d74052868f02a2374c083810d126a39b20d7c01b0611044e08e803528a103be08e803528a2006c01a8adb184e4784077866506ba0f740a88fc681df0aac1d4916f07c20544052811281cb46cc7bb87131f5900a60008c590e261c447d4401b823a0f0c8b7868f003646ec926803501ca05447bb82231e79006e077811d078645bc01a80a5035e0ea411e88d300360adc2db89a90052065c02488d080530ea411e83c31352060cac3853929be4dac172802906a106be05280ef078645bc34781af023a00d407f8dd3021a39b493580ca856f03fc057870300020b1417f41af814a04748b782c507161cd41cf80791bad03be08e80ff01dd0546162838a823b054415b802502b500d601a855f01fe030419080350abe03fc2ae8147035e02bc160811d073906be17980ff006a15740a3855f0182009415b83a1035e2752179c0350aba0bca0d7cb91077500d617c80ff018200d401281af1206135417b8cff06450bde1dd83a1238227520d7c2f905ee03fc060868f09aa06bc7bb42f9806a0bdc926855b05e64a3c1a1800105f20c248dd82c5056e1be454f42f981fe051c75783c106e60ea419b83391066062417c4343806a0bdc947924d0ab603fc0a382350e063abc1d4882b05f248bc5f591f90d1608ca17cc0ff2402296c4ee816085ef00d40c9835d00f21a3c05f8dd285e703fc05742a59c5210a471b4297a1ee446c21e8e4484633e7422c8f7e830b38d42148e4282a303fc085c0c100e9033e1d682f8806b033c085855b006a01e40a88dc506b20bca0a8c231042e088c6e78dc1269236fa01ac035019e0d840a8410b81fe030401a80cf0216054603c8dd282170b040a8403581fe00d4060868e806b03fc2ad80cf006a0bdc4ab82f30d1e0b3c1ac940b2bc64a1421b85b90d3a058496f83d4806b1a3c2ad80cf01e203fc1d680352bc64a1417982cf06b20acc9008a5b1812058201ac55b2bc6042c0c58185006a1434179410b8ab60bcc286852d0e4e1bfa067c0ff031e06240c983430ab60fac08582972bc60a94379808b2686019c0678845018d0a9607f895705e64b4c296429781fe0c3c6498d4f23e20a941b883ad052d0a969f982f2821703fc347836102163ae49a1803b0549042e0858fa286c30b04474434b9f0e3e5421d8fb4868703fc06c80c103261a3c1a5433d8b720cf49839328867b16e4377931f248d09d69758274854b48f47d140f181e20d8415293a50b76074c2ad93c7078a0d0a078c33d054a4e940e983a30e6a03c21d1c5db05490d86152833d249a4e940e980f181e20d0e3818d8b00020abc18542ab858a0aac15b8a88867b074c56843098556362a152c1d3054a009424342a583a6056c152810285ff1be45b342f785820b1415b8aa885e71c0c00082c106150aee15d844d077e380215dce0500de41ba13ac833067507fe3cc81fe84871d047f1410f9f06043c7d44179832606240bc4227a5e64a020fdcc8d23561f548ef41f7884e15620f1c29b08161af20ecce5708a2110c8849127191a4b3c20041d782b6386419841ab8062339a07ac35501e9061e2dc80f282e3156c00940a587a6029407b839f0102021c1ae818d030e0d6c0c981710356144424087bd07161a3c1998adb04ea07dc232846119ea089c0fd90a083570f4c05280f702e232bc044839f06ba061c0c980af07161a3c0d583a308de086a0d5c3cb17f645520b8c0a501ee05c4044808706ba061c1ad8193035632bc32880af0d1e1b940eb81ed22ba3ca48aa91f70a2a0e8a0ebc2c51f5a3c4c28b90ac83570f4c05280f70102021c1ae818706b6064c3de83810666223456d846f03ee487a0b8c3d3014a03dc1cf835d168a194405283d306ba03dc1cf8b45031a4e344f380f70102022404380a506ba061c1e9835b032606340d5859f02e2075c2418cae83af03dc04480a506ba061c1e98193066602bc34785470dc645320b8c6a5068247dc8058381111a02bc34787050a8e30bc37181710d6e44c20d5c97924d6537459740f7814a0d740c980f70cc605f420581ab1f52116c59d41ab814a03dc331817d08160d7434786e51f6905f6052835d01ee198c347838b081a3ed20bbc37d03c503de05283d303265142052c1ab01ee06ac0bb848f014a0f4c0c38193031a076403e85db070207ac235825f03ae4ee434192e902fa038411f885710961b0c7b041d783ae03a413382f283b30f4c0c9921507a6169c0c68193061202940bb834306b206ac1e9818706820cf41a982672936578c0748333037106ae0bb80a506120f4c0c38193031a0d0404481ab070211ac37081d90576090c1a1835906c215e42d3833d06a61b7ca4d82f705fe0004199838f061609341d988c486c30fec1e943438d1e0bce1a98a7483b3064c1e9808902ee02940c38469090202bc1a1870306b21a3c0ec42bb811202940bb8949031a064c1e98309068249ac17983590b72175415d868f0b220d4c52b8bed180d0bce4a4834105e60cf64df8a57067a29321a9c53d13290cf61da839711761f1c8bc83d918b6303a0d5c1ab03521b82188c2350d31076615d8fad07923bf207bc3d3032649ac95a40e986c23e447d4842f1f05029605280e90cc60f4c0c9926b256a076407b41eb83d6113c22a8f9a83d7) (q (ReplayFast.packedGroup 6 0x3061b8926b00fe05dc08f80930d8a0172049cc5f054101d610588e1157500260048075014a024c00880c10e7631e40858097812e0282060c00900ea0304052809300fa05cc173837d02164fd405580d88217097c51981e681b30024052807501260044050873b0182020c03e8119125e213406c80910442033206cc1730012029419d80750182024c03e82e706fe00e42de84cb0a6200840f340c1814a024c00885bd07060b3c16a825f091603849fa80ab09960284a0787e50611028639e82cd05ed01d600480a502e60f040fe80c100e9024e06c951680130024060800900eb04740794009801200941ad81630b7a05cc9ae8c551d5e065434784d506f207742948523024a0574254876c8013042c008873b00120d64347810b09aa396485782cd052a089463c9373203100260b1873b007205cc11b800903ba01d41678021269a0acc1bf81230282066a004c07502c6148c39d80390042028465d800901260e1a0b1c1e302e606741ac835b021600440b1805503ca0b3463c83bc83c705cc0f1819c846f03647bd41e7814a079a0fec07d01460bfc75741e386b61cea0e1c661108e09e209fd29d0329046e22683bf1c4d03961b0924080ef26dc4d388c910a21d5442787530f4219bc4d686e3023625fc9ae942d06ba26244b980e5055a0d3432881fd2c7e078c39082370a8226c403b948e82371b8c07981ad027e070c4d8855b111e262419286f702350c961e0835b02e6359c455819d007a47fa18ac04702490b6e138896885170f3c079814b128a1694626897f075a0d641678c7505b5047608e828a861301cc39d810320d62cfc7634305843a045c198402ba8aa00aa17fc37305cd091612283068377142c28281390ade128c0dd42f98cee049210ac2151fd90b8e4b3868b1f79039607980e50abe433a072d35f26ba0b8c3b2804b0832185c07242e3861e27cc0cf4259876e0dda053c0a704b10b7e08c84c7096e1b1c11942cd86560d1a161c2c3059a448c2149134859b113c21d91148587440c872844121e10aee229845d17750ade38c8f948543107c55d429d853a43d212bc2571efd093e1278e4084b70a846fa411384b641ba037c11300de111c7be42af9f0e374c0378fac84b3096487842a1a07210f481f424f849e43ca14ece4300de44c212dce05087a41ea12cd115087a38fa12bcdcb087a3e32117cdc708863df20dec4511ba1052689484292219029e053842908863892053d0e508a238ca035c5a9045e029c0de86a5199e1a2c0a494550d1e2c2c5648b4100d60f920a4d4290b523b840c792a4814f029ca0d8611037a16a46678148845f08bc0dec0a7179a4ebc5c341b386ea0dc4a5a829d2512359a0a4caa504b62c82053c5a9199e2b240538a7b03a6240458582a31135029e0a481230b52333c56494551682029c0de81b2829305245a08a8502922d0406885a9199e2b241ca87c50f8e45d48bc8d410ac646b20a4c0e7029108c608782311b8e113c6e74231884a08c2127c43d08a2445a118cf8308a208c20a4c5a9029107ae21e8f2083b723a43478212835706ac21484431c5506ae71c845121d505760ae91191c8610f487a41a1878e20cca1c8e8e809316dc96780491119066e6eb8f8b087a3e620c2c19f0e9207120a2c06d01c21304681801f028a0b8a0aec15d21ce110c713415d88a206120acc12d164d04ae17f8bcc822311246e5410f8462372a06bc0d7220244cc2288e4c81af035c87c844d1c55035e1df806f1c8d03267c58fa708523e6203fd361256a0492010c0210b4e156c1ac8a3302e6066c03f819d04be176c07088572332017205bc2bb20e2421c2288e0680ff00842ad81730aea15cc1ac8537033a22ac033944080bb07ac0874021818203249ae873b00ba10c401086cb0d92184c3304021819201749ae873b016e05cc1ac80a100421f9419d4021886610c451986fb06d6008403f85ac81934d7439d81731466017405085730aea14fc37e86fb0b5a077c33e8439004201fa05bd45f00b9026e15b809b1f0610a47c8409b889e11047be405d8af21cdc1f1805d068e198c06d90a509c21434161832480bb0d5c05b404f877a0e3415083b080630c8c08882590012169425682dd072e0c540d0842d02b60d8c1ed81d710b210ac8ba8d411a2a05740ac83590062040c1518b6b0476035c52582df0f8e1efc36f80c90da206aa018c2b50099002606082bf04b212b416e8323072e00c440c8859068e00243e382b5255900c6088815a801306840ed8e190b4a0c543bf91791b6630648c18731027200c404d8257049e1b7c698805d1e5a1efc36e812b0da20b343a687d30fe60024204839b009e41bc8ea862501c2101a088c11109ba0966a0280c082230be41d7830506120cdc12c8681055e0444081433786460f9c16f430986460f448e08a74860b004406042f9895a0c8c1d782c128e60cc2161c3470e820b0cadf42f78d16128485442f3a18e42d421d90bc85cb112c2059092856f3e347bf843b1f39031600e800f01890aae0368304853f1adc14f404d8b4a0e541dc954d17ca1f1c336877f086a026412b84b7009a3cb20d7c79318a248bc0924151aa4612c2089cdc9085e371a086c68f0519041e021926b240d03be0778ea51d3a10bc74c40ef81de3a5c21d8e9a81df111422a8e9481cb2b6c1464035abc6) (ReplayFast.packedGroup 6 0x3640a08031056a11e423e80ed0e320a0a018c6c500610ad6299828c856705dc0f180f505662f4cab382b303c6187407a8bd302ee050411b81ad08ce1b1434c8534856705dc0a081e301ea0714362861313b2523c32d42ad80963172047c6a1011e048a151cd5d08250a7e0b7808881db0a7c151843f01d90a8e85a842f21790a867c08f8f08523e6a01ac64500690a7e85f90c5085242da141c28321da438c22090fa85070a0c888843b22590a0e214844f223d000e141800280930124001406b80d6000a0fbc1f700050a761c4800282e305c4001429b8906000a0fdc1fb00050a661cf8002820f041c00140c5818a000a113c22700050a5619e800285130a24001428fa356000a13dc6ad000509e61fc800283d307a4001416d82da000a125c29900050916199800281bb03740014243865a000a11dc34f000508de1c0800284670d140014229a7e2000a112c28f000508866898002843f3424001416982d2000a10ec3eb00050856674800284233304001420f87f6000a106cc010005016602c8002841321140014207a7fa000a0e8c1d10005080e664800284030d9400141fd9876000a0f9d38d0005079e66c800283cb515400141e3a772000a0ecd24d0005075e42b8002839f46e400141cd85fa000a0ddc5dd000506be8fc8002835b16dc00141a38ba2000a0bbc55b000505be2dc800282cb157c001415b8b76000a0a6c735000505062ed800282771764001411d8baa000a085c5d30005040e2d4800281eb169c00140ed877e42ca044c00301da4ff404480f51f1e3e6c03f84291f0103d600180ed27fa022403f80f381e63e342178f7e81e710fc1df8f7c81db000c044808301da45f431d85db00120e0407986c30cc2215c56d80e1093903ce13d80ed80064ff4044807f00b9039618f829f155a44ea06ac44d2291025e935800280f7009c033807a811b000c24280e50119009e001926b00e647e403d8119012d001e00180390b72169c0768007004d025e9838cd8811b000c2d388b723be12e409793ee80f7000c2d3879302322112039c0030b4e183c4228119035d015602a80731c8a113c72a407388b2114489c4055a20e38a421290f6809f3354001404d896e08ca017c1ed05c500ae90a8002804b4f640014011857600ac4d340038022000c1a387370119004608e80f3009a00bc051802506b200440018741059a0152012c003004a18f4026802f0cba080408e80f30146013c42f9511012e340a027c003023a03cc0268025005e028c3a0823901ea01cc8358ff1044a3872017c0f5009a009431e802f26ba240c1ad820924921422017c003023a1d04012823901ea013431e87e5249219742708f170c2e090c707908520f208a4017906b065e42c2026c11d01e60094343820c804b0094001807b0c32013c3a0804d245255dc1f9407b804a000c39e84031ed50096012804d809a035403d40f58006047413d80f281b70f048b88eae81ab000c39b407b80060d1c7b58fbf0d6e3e9a037c06f1b9a3e3c21e8f80809b000ca82403193b24a42016c2550d22038401640038006013c08e80f300620c8ca0d80d5009a213c42887fd0fde0474079941b066216841d5802505da056c10e83050ce61b8c22d81ba809b0cc42d0811d01e6473403d8c4b064100c6026809918321e1c42a8030809b000c027814106c60fd4026878b1a5e0f6c07a8103074a06b425581a3023a03cc06d810b02b608ec26e821d074e4e54a01884902721efc164951d0249042e012804e81eb047407983c303e61a7407691ef03ad036e00181ad009e0d7426e404da2f200c69ca821c8007000c9ae811d000603cc051810302ee00c41918321009a050423f815b039a0cc2026c0030782047407980a306b609541f08373009a0384016816505cd013609086d705cd00c608e800301e6028c0818177075656f41908c3d02b5000e0e7811d01e60044001810b02b60cc41aa814c8007000c1e78141009e1cec1b1815b056a036c026832280070f3c0a08003009e1cec0ad81030546036c191955100620c8206dc11d01e605bc02a40a18d9a048c122812480f7056ca098330809f013c0f1811d0e7603cc00880a101ea0b3403d909120d6198c06d83d303b1013e0f1811d0e7603cc00880d301ea25c4027909120d60d7c1e98a33027610e417c413b81ea1cec0a081cf066221bc09d85a11e0a13d424b8e8a83c7047439d80f30022080c38190b103c6013e08e80f301a6013a0f1c203023a03cc39d870321620044166407b98e2038403d4177823a0eba0b1c12f2625052ea6c818918510506a76836c825f010418a411f885236e208ec2bf0239042e25694ed093503962d384850b7210e445b82070ced036630e925081834d7c138861d25a900ae14d82bb136d008610a821f04210026004802b00424ee2015c0090ab649ac060817301b206744559663288216a40a5802b075651ba06cc0090ab649ac0b980a5032e1d24060835b0666071419795f717fe02dc072810b1bc50306004855b0b7a05cc1c0926b0666223403f80d90fca030405280b7038a57dc08dcde322ca11341df8ddf041e37c2085c11b053903062de80090ab605cc9dc80d90042095445985db033a22ac0418153003a04bc06040d9868a028ca0793f0818349ac03f88b305ce0dc41be83c127e20304066824b00b9)))) (q (q (ReplayFast.packedGroup 6 0x32244ec4135889e10a4893413182ca00a40bb818d12ca05b2090c1030275039e2288dc881cb039421484511c050396700844320d9029e02786b30d6e00647048443247e41fa04ac095014e006409184c702c205940538019012a1a94091807f025e4b2493980e7000d025604680951956059405382c30032019c98380e5021600e44cb40a78d4a05943314095812a02360b28073a56a0234039409582ca029c00c80950d6e1acc690907301ca347c214810b024241fa04ac165014e00e404a86b51f3904860338997260d025600c80951a32019c98380e50216265a053c6a50cc5013e090804f0262029a090c04f024238cc71f84411c9d048609084250886448a090d1350892445206ac3d7033d013e02780d5037a38fa06ac04f08a23e7a027ccab024204d40a58137009e000c0238151262603520a8c003090a03d4293810e829736546ac86170c9104de7c28135024203ac90280d581aa44d209ac1211c4a393c098c6170822185c20b804e8243048471281311c96108471f413181d604c42908bfd195609e2098cbfd1956043c4754121884a3e7a087c04f04f2011c96485eb0bce228c27d40eb82ee23aa070c47325690376033802681a70a5c05fc2a508a2110c87440958506422202ec16f00ba081c03f405d80ba03cc20d818d04ce001408d80bf055d024677b8ef508523bca026c493089e4272021c043099a048c03381a3099e0484048803b003e0ca4014804d019a05dc0c78189086e04dcafd8ab50bce0dcc45a404d8086048c0c782ee8087010c331807f0135010e07381a3021600e42608043098a12ec0bb883319ae487a021c043012a038408580290072162415582450bce0134007841505de033416f8124809b042c01c858901ce0ac2021c0e70346042c01c80430b0a1624098836f0991010e3a4810b005200e402181190099010e3a480e101ce0494021801f035203aa04ac0e101ce042c01480390e8a034c00f80dd012a1d2409880eb898a043a04ac02901ce034c04a80e101d6007a087c66302c103ae01480dd01a61d14085803902ee065420980eb1886198c00c816110661314631813500aa0cfc09540eb8cc604941328261021600a401c801902c22eec41984c5026a0e3c1ee8287022e03ac7bf84251b8d03ae711903b043241ca06ec11904e24d7c026c6630099034e0078ce0812b039c3a280e1021600e400f8133098a062433182e902c100a608780218d8a008412180290312062c5e98161006720cca5f40218486043c3628bd3004200cc0148193013620cc0a84033821e2f4c01486c502c220cc468402385423e1a010c243021e00a433680530d8a05340d1810b0072008c419814b01d6095421b866b2bc619140e4823f0042049409182cb016609ac13481452b920d2410940218392064c0c7808306760f34019954306920082019c3ad0501008e121810f00522f4c36086c5029a00e40b08193031e020c069834b004623a4187876b18c20c3438182d30065008e03e818f032600a433680530346042c06e8703046a05e437f81d10bf220ec12f899d012a008a0bcc66b0c8e072464c8c610025037603e818f032600a436086c50346042c06e803302e2550c0e481cf037e12c433581190cf206cc2754033810601f418796190ed6078490e8c610c960dec0198d372b55037603e8029107655d40e4825f133a004c04a83852c21034e041807d031e064c3368053029a186c96c86d50d1e4a4caf186eb04c64d8c1d68d79067605e406980dd07990ace8379073088241b2150cfa3089e3ed2147cdbb1b6e113c6de410f97a6043a141d07b087641ba087c10f0493198c04d4247a23644e421d90f6821f2764087424580da0bd2087c243021619b401c810f00a6091c1228122848f039c17a424588360912087c41b021e091600281b8821f00443318bd3021d090e5e9824300b9090612083df075a0d7a121c6c5187108ce36291c683ef1b140a0418da2fa183409140f381e60a820c0c63700b105ee14c8093010e001420d8177035a08dc29b8173029f06b408e823708f206ec56d85348127001420d8177035a08dc5848536811705dc04b408982ee03a2006c2490d16032c0bd400582ee06b40028237014a00340fb846f0a6a2ffc7c782b71edd00563618214801b05dc00a8005035a0224004808b007e053c02e827b02ee08cc014828f035a022400695630c7608cc147866115ce024a0a7c237035a14d418980e8802b00140bb806300ce0204004801501d100160a781ad02ee022400280a51edd053e23a81ad02ee02240028f910e3606b40bb8089000a11d488f820713e61c5c890407584e201d200ac53b0c720fc2006c00d002a022a06cc11b084e036208dc0d90c76198406c8177035a046c05280672a220224a20411b81b200240bb8617259e186408d80b681b300a40bb81ad046e078c29a80f517fe036423a935f01da04bc02382472402317c4b440d9835a05dc11b853501b22b6c0d68177046e14d45ff8639029e036438086d90cc211ec052830f061a0eb498b414f82ee06b40a782370a6e0604076847b00dd03b630b824281b305dc0b982370e9d00a60bb814103c603d401881e300520ab40bb81c5031a060412292d902ee1992014c1e301ea05dc0a0803101b205dc15980a525b200a206cc2b3014a05dc0cc81e301ea) (ReplayFast.packedGroup 6 0x1a3c027818d07de101446690c91e36222444a4021805a0084013816500fe064c03e818f02ee0134012804f8142026a012c30f004a4db41688064809b05940bb80728043009c0b2802100fe00b40c981d9010601f40c7801302ee01340278073abc6099c039404f861e324c8c481f5266208d40508055048e1c341a5404d839e004c0bb868f06923e8a013c02d00fa05940bb8026805b049402780b502ca030c07a8123007205dc04284c70c1a05bc01684850d8e05140d484af0b1e04cc0ca81fb009902160b28013010a4d6c0b180e51e6902160b2804f02c201ee100919900b1013e0b2817700fe045c0c6804f04ce0572027c08502ca01fc0bb8117031a01ec0928013033605343628349009e072405894591e6a094c16c408582ee059403f8117031a066c0bb816500fe045c0c68013029a4664362824f009e199c305816502ee063403d812300260fbc069870d04fa062c1ac80a7061654e415482c704b5003e0468443084a3e42005c0f5021e0c9c9f78085001e002c1b740e589663814116908881bb3e340888f9c817f12140b78cd700b102e6887912b08524512035c06b015d02ae9398058814f029c78f81eb1b75029e053844308a23c72019c059041200cc777833480ef151c03b8942806700cc0c4818b26b649fa042c4a717a501a60198189024a011c96485eb0a4a4d84091803900d2021413c40338312062c0b0852b0065029e08f8db6811b373c2208dc880ab0154179407b81ca044a02fc22f0852039a02dc067026d01560538429089e430201bcf6d08523dba012c30d061e0eb49b6401382ca05dc01b8013004a01540b1818d00b6076403d81890d0e0704000830b06aa417478c90b320560aa418e851900bd01ee0b28177011a015202dc1650cc60156012801302ca015403e805b26b648bc2f392b30961016e02a807d02ee059402d807b014303749838109026d01ee0b2809a80b7015401b817702ca016c03d8119096e028415982c30d6e2eec24b8e9908823a52050c16502ee015402d82df00f705940bb805500fa01ec04d93070086089a03dc17702ca01ea02dc05b13b201ce0dc809a80b7037404d4055802600dc0b2817700aa05940098025024602e42f38d97297d0096012801300b605dc0b28073017204840b280a10346042c05540b9825e4b22055c123024a00e408b8161016a1b5c0a2819480e7009402d801302ee05942f585e700e6049409180a1021608d4055811703be5042055c07f0c3a1b5c9fc86c680e7179c012816502ee06e4039809a814f42e422090b2804b004c02d81d9006e05dc0b28163014e063c0c481c30c2a544430c80ab02e200941f781dc815723a47fc90bb044641d2053c16502ee02360c681630251016e0b28663002600dc02d8eaf0782028c1b9808d017e01f40c482e6811b3abc0bb816500fe04bc964823503ba062436b812480b7004c0b2813126b601fc097882127de02340928123014e026405c80ab0dae016c0ca964b2bea340a098c013006e05dc0b280bf0243062413a809a817f05dc0b2805582c220cc317401382ee05940c9812502460264009807f017e04c402a866306b2058403684c702de010c21b812113b2025402d4055826202fc0b2801300fe064c09181770cc60584036843713b21914053813d00a904c60b28193002601fc0bb8117031a04a601b822e824f1b8c37c8b5c822f048c0b080a1098e042601486c6817f0594009807f0326048c0bb835b0176053409a83068177059403f812302ee198c0b0806d086e2764322809502560152009c193024a048c0b280bb016a004c1ae835b03e202fc257931312264b2404a85e71b2e04241c58212821305340b340bf8026064c09280b501760d740f88177195e0d6c01b8165017e053410040bf8cc6058402a88330256102c1f640138326049405a80bb02ca004c9ad942f0005004e0c98125017603d409181650072004c336829300a602fc3318161050a091205fc01302ca064c092829302ee01340c686bf00b101360c9816502ee05844198cc28027064c09280b50322311404c812302ee05940019313014e0134009805b0d8e3bbc0ed405b82ee004c1438225168a346c5c2404d82ca064c09280b52592179c989812306b2365c661403787fa00dc001816502ee00dc026844f08523e4402d8165085200dc0bb804d01ce062477a8193031e02fc30a8ed51f2a21a47b740bf82ca064c0c48661108e070c31e8b57017e0c6418b9040817f3104816405b82ca05dc01b804d0852124c7c9404d889e0ff40c6883304aa000c98384370d8e00642f985e71776108c0268493022e41440849158806f0594227845107fa00e40bb80ff0cda014c098848d01ea04ec0928123006e0634419806d260e10dc2628e091bf219dc72886270c8a09fc09986b100aa0a3c1cd831d00b607fc3f9403782760494098848d02ca114421483fd0296057405f8db5006e102428187d90eee049c0c58db90252050c16e82eb03f23782093cdb50246049424681951c2601a42f281270ced02fe0b2813b07fa052c0ae813108a210a40c88e1307fa0584309820104661c3405f414b82760ff40b08131024a02ec2c18200827704c40b283fd02ee01ea09bd17d260e1b2a098c1650052113c22883fd02ee04c472b8135831a06aa098c165005205dc09881350372)) (q (ReplayFast.packedGroup 6 0x480200ac0090cc5001600280090cc600240028093002a0852002c025004e00bc002841b011100be045817b2569009e01a802706ba00bc3dc835b02ee08dc347804900764904109403b82ee009402e4035804e0d741ad801b2b12009c1ad801b02ee0a42017c1770389009e0bb809702ee0614012c17702f6559a011c1e900b900760b281e9028e00743af815b078a081c1f083a90196007c0569200803f0534017401d803e0594277801d033e04b40bf80710399007e0b281e9028e007c038802309de05fc096819f08d2025c0a6956d1afe07b44db89a70ca207ba011c1e902ca1d7ca74810c803f07a40b280fb039a118c3af401d83d205940318105003a03f423781cc802b198c91486170421002600480150532009452f8035004a005414c8023003e009c10e80ff248a2de460c877d0f0e45d442a92b71a5e2bb45a68e19230646bc55586df019e2c92013c023002a0a6400f821d13fe00961cc8025004e008c00f85b5002a0a6410e803b06aa03e465689a313be03440af816f2a2a1a744f88a0b078e361c8f789d48077008c1dc934503a900960048023003e0e64012402780460b0400f402594ea10748c693968013005414c8023003e08740b2800902b653b411080f1040e1c0c2c88025004e0204043816900ae08140008d8b049a0c2c3f4826d14962ebc09c86df0a020d4c643960a804f009400a82210b220024a7687030532008c00f821d02ca067c09c8027072207f4000824d061609b46c540278046480400f4025802a0024a768023003e03c414c8341014a1c0c10e920100020264126830b1b123062011c015001202bc022801500120a6405786a1013207a41a0806b14f62f0450b859f0fda2e1a00fc01502ca00ac00a816500460a7c31581e9004a0d6417081e501a208dc350808f0532002407a80a9004e01140e380b3151a01b400f8d0308d6055401d884922ea015453a854729b500ee01d8023004a00540b280f503d20d640f28009015201140e383ad0d4202cc14c829f011e009c2c8862b030613c4ae486df294100ee00a80230d42059407a81e9004a0d640f28009015201140e380b3068218ac068829f05320c2c01d86df1a1a498c0aa81c50c9a016c41e871e80b745d452f80558b6a072a022c165053e536201dc0150532008c0f4802506b200240b2829f011e1a8407a80a9004e164431582e103ca026406881c70d2a2f2401d878b14be35ac5a6403b874a1dfc8bc81b5135e04e412e402781ea15ec1ac81e5008a033407183cd05f5009600a86a102ca18ac14f829900121a3c012810301ea0d2405483670d2a55149af81c4804b083c00a4023804a008c4d38009004e2554a768989017a26b2013c147128a127c1dc8cd3051625a2012c0150532264a011c01502ca061c103402184e2009200ac023004200543528141007605f403781a50d8a080c90087db004d00ee010802300121a9402a817d007501560a0860d2332075a01dc0090042071404b88ea806b008404b402780ba06c416d40238042017401380150012008c057844b0076071401a81b8807706bc8be863b01ae1984014861900e9008e0118027804e00ec010800900aa321c06a4055834a010420a8621009b08d4146403b804e008401d805d00824d0c104403b8042009c0d28181255d009e0108097001223aa011c02101e500560108015004603a404b93608047008c01d9313004e03d40fb8adf0239009e011803b001201740a380c705ae0a52011c009002a008c0d2804d0281008e037831b03490056004805d028e025c02e80c7086e209c2f39615038a0b5c01d8294801306b40bb82070046005443a920502ee00242088adb043500961058968804700540bb8023038a0094074402382ee078c13d801500ba046c3478023028203cc8cc841b0a664bcc002829d055e02dc08396012481008e0bb814102ee005402e81e30aea06b429a841b000a1a3c1579241029a0d8405b401582ca008c00a819f084e069423d804b01d900560b282370282021c002841b0e9e05cc00a814e804b106c002402382ca0a6c052816502e6559c14c80d906bd008601181770042051c0b28027004a013c902800f801e0372027c07b041201640078f9d022247b2013c03902de009c075800b0402327c5eb8425194e2f7c05f40278462209c3068027040201368cc80be804f08c40b780c70202269c20f80290d7e08ec267402580be095a011c1770042051c0b28039004a042c011804d0372019c30780270f2600ec3ce404d80460094085818902ee00840a38165009a09449ad820925ca016412580610d3a310c0d3404d80460594016c07b0135009e03393070c1e05443c981e70d020c02011c1770042064c0b28023004e00b401bc1b922fa578cb01402d82ee02bc0c48840804f03840b28026804703840b28023004f4bac04d817702ca0fba011c0e102ca05dc01081930312008c01395e3250a026a013c17702ca064c0c4802301c2009c0a480af012214647ca402782ee05940c9818900460384000870d006d008e07080af037209d48be95e30046049c0004025832605940bb802525d606e48be8708804b059410080e1019100860b28177005a008402d802700fe064c009804d004a0fbc8668af30171009602a834b0e2e44ea010c165004e01fc016819300fa062400981770042) (q (ReplayFast.packedGroup 5 0x76336805304f204541a880c502ad006e07a91bb18aa0314144815704f1005e757800d02ca001400b835b00320f0c1b981a10065005e00681650029001e00c800d02ca037c00b8006803300340b280050012006400980a3057250b4014868f0e060254095838b228500660068165000a0024008801909a2127c00d8f5c80330024006816500221a2c0658f9f1cce259c4d2809d17761b8c2058fa302ea3e72006c00500320a7c0a38009015e007400680211d5e0ea44b489b7012e269c34580cb12ce007c7349095054e24ea010c00d0012006414f801d136e001405283e9015e051c38181ed012e269c00f909b0042454c181866f1f79008635786ab229e00c47de401f812e01da006c019053e007405291bb1a7200140a38009012e1a2c4b3923b001a0c44115401d812e007c0b7801c803f001400c829f014a02bc0a3956d01960b5c1d484ef1d5e1c0c00d810504b245f4851401d803a001400c829f014a0fa405781470012007c043803f007a198c0148271033200844d28bbb058a0b92010c0050032029401280ef07823abc1b99438803f001400c829f014a0fa4057801f00524bfc010844b1cd100860028019053e051c13b401f80320014052801f0046009c381801b0041009e00c80a500124d743478e8d0d32319406d402580121a2c00d82731d0d008e0028019053e02941f48147001209dc1d492ff1d5e00c43b087030519007e00c8005053e02940578147046a007c00d8021004605ac04f40238752221430f40219d123a143898e7c803f001400c80a5046a179c1e08d6701b60144a879642803b001400c80a50082321c08e81bb24c6013200cc02100320d6c9ae8903033e05640ce4019803a007c00c92cf0349007e0028702803300740d28021012e007c0cb8765157a0074011835d0f720014004802b11d6040c156801902a5007e010802306ba1ee404b80050012060c0f98025185a118c023814111d6007c2078240804b008c0c181f300e2008400e835d0f72025c002800902fe3574151802b18ba1a3c00cc027098e00640958024804f087c04b8021000a002431581d72ada030400f4023804200140cf819d009604b4038846302fd00860e2801d801200740118662801b1a2c065896905c60084389800c80470da4015401d800a002400a8467041a007411a82bc803b00540a080050012009c0ce809700461a2c8dd962b0039008e00a8005004e06740388097033e04b40a08023015e00240178eaf26ba036c1d481b70472480403b8020805f00140bf81d30039009e00a846700120d6ca8c82bd259e186400086950e16536a012c2f107161a5200fc01f0196) (ReplayFast.packedGroup 4 0x2059400a800502ca00e40018177001e08c4475816f0016327c2128bd6800b05940048039000605dc7ce80130022329c00780170461000600480010451000e00080090e7200141008002800b0a7c0098fa6800700240a0816500223e9a000c00107d200340b2800500120064003801b0006062402740038012001400681650032001c00d8003003a02ac917401d8012001400681650002001c00d813f001d006e9ad92ab1066183c6614007803200340d18007000605940028009003606248f2801d037212140d786410f2900760068165005a00660028007001a00040b280090022006400d80370491006e331823080330ffc07080eb001d00061ad80030032529c0004019800a32ba000c00d0012059433180f706b6001c002800103da04ac03c8453126d005e0b7800a800f000c00681650012004c003835d06b603dc05d866302464f7ca11943d0725001e003800d0026059400280090cc601a400b92c30e060064095840b138d00668659047042e423a00bc195000656aca5b8918800f0fa4001800d02ca00240c781230cc652fc3f28eef00b2010a001c00d000607cc0c888ce8007005c00681650072001c00c80f507860014004820122de006c1ef801d0512000c11e935b04dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33117 : (runProg 6 (evenMask 217) (s33117,get4 s33117 0) p33117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h62 h63 h64 h76 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33117 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7536,(R u1 Z3 1)⟩,⟨Z979,Z5148,Z979,Z979⟩,⟨Z1733,Z6016,Z1733,Z1733⟩,⟨(R u113 Z2519 113),(R Z6819 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4146,(R Z7655 u88 88),(R u76 Z176 76)⟩,⟨Z1158,Z5420,Z1158,Z1158⟩,⟨(R Z1869 u104 104),(R Z6246 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2776,(R Z6973 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z354,Z4555,(R Z7753 u64 64),Z354⟩,⟨Z1347,(R Z5567 u106 106),Z1347,Z1347⟩,⟨Z2152,Z6432,Z2152,Z2152⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4838,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R Z6620 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,(R (R Z7446 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R (R Z7570 u88 88) u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z999 20),Z5211,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1788 u39 39),(R Z6054 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),Z6841,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,(R Z4228 u106 106),(R Z7675 u88 88),Z263⟩,⟨(R u20 Z1202 20),(R (R Z5453 u63 63) u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1948,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1948,Z1948⟩,⟨(R u103 Z2832 103),(R Z7009 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4659 u106 106),Z7779,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1382,Z5602,Z1382,Z1382⟩,⟨Z2217,(R Z6472 u88 88),Z2217,Z2217⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7362 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4869 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5778 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6672 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3510,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z7603,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z5241,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z6092,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R Z6859 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,(R (R Z4366 u63 63) u127 127),Z7699,Z292⟩,⟨(R u20 Z1218 20),(R Z5490 u106 106),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2016 103),Z6352,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2868,(R Z7107 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z480 u12 12),Z4758,(R Z7813 u104 104),(R Z480 u12 12)⟩,⟨Z1413,(R (R Z5642 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z721 u80 80),Z5067,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3591,(R (R Z7484 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R Z7636 u88 88),(R u65 Z115 65)⟩,⟨Z1127,Z5268,Z1127,Z1127⟩,⟨Z1838,(R Z6168 u64 64),Z1838,Z1838⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6933 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4468 u63 63) u127 127),(R Z7732 u64 64),(R u103 Z330 103)⟩,⟨Z1315,(R (R Z5531 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2047,Z6392,Z2047,Z2047⟩,⟨(R u62 Z2952 62),Z7208,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z536 u12 12),Z4804,(R Z7842 u64 64),(R Z536 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6564,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3359,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5118,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5980,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6797,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3645,(R Z7509 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7549,(R u1 Z18 1)⟩,⟨(R Z985 u84 84),Z5161,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1737,(R Z6026 u64 64),Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R Z6823 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u76 Z185 76),Z4155,(R (R Z7661 u88 88) u104 104),(R u76 Z185 76)⟩,⟨Z1170,Z5427,Z1170,Z1170⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2783,(R Z6980 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z360,(R (R Z4587 u63 63) u127 127),(R Z7758 u64 64),Z360⟩,⟨Z1354,Z5573,Z1354,Z1354⟩,⟨Z2159,Z6440,Z2159,Z2159⟩,⟨(R u60 Z3054 60),Z7318,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4848 u63 63) u127 127),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1496 93),Z5743,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z6630,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,(R (R Z7451 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R (R Z7577 u64 64) u88 88),Z35⟩,⟨(R u20 Z1003 20),Z5217,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1797 103),Z6064,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),Z6846,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,(R (R Z4252 u63 63) u127 127),(R (R Z7681 u64 64) u88 88),Z276⟩,⟨(R u20 Z1206 20),Z5460,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1957,(R (R Z6328 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2843,Z7019,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4691 u63 63) u127 127),Z7794,(R u1 Z408 1)⟩,⟨Z1388,(R Z5610 u106 106),Z1388,Z1388⟩,⟨Z2223,(R Z6482 u88 88),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7395,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4883 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5796 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6704,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3536,(R (R Z7468 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R (R Z7611 u64 64) u104 104),(R u65 Z69 65)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨Z1826,(R (R Z6110 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z6863,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z296,Z4386,(R Z7709 u104 104),Z296⟩,⟨Z1254,(R (R Z5498 u63 63) u127 127),Z1254,Z1254⟩,⟨(R (R u103 Z2024 103) u104 104),Z6360,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7148 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z491,Z4770,Z7818,Z491⟩,⟨(R u20 Z1418 20),(R Z5656 u106 106),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2247,Z6536,Z2247,Z2247⟩,⟨Z3320,(R (R Z7416 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z748 u16 16),Z5089,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z5853,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6784 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3616,(R Z7489 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4023 u106 106),(R Z7641 u88 88),(R u65 Z125 65)⟩,⟨Z1140,(R Z5278 u106 106),Z1140,Z1140⟩,⟨Z1848,Z6182,Z1848,Z1848⟩,⟨(R u113 Z2708 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z334,Z4515,Z7739,Z334⟩,⟨Z1323,Z5537,Z1323,Z1323⟩,⟨(R Z2052 u39 39),Z6406,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u62 Z2965 62),(R Z7231 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4812 u63 63) u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1473 29),(R Z5710 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z6576,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3382,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u20 Z894 20),Z5128,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5988,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z6803,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3653,Z7516,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7554,(R u65 Z22 65)⟩,⟨(R u20 Z991 20),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1759 u106 106),Z6036,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2532 49),Z6829,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4176,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z227 65)⟩,⟨Z1191,(R Z5436 u106 106),Z1191,Z1191⟩,⟨Z1930,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1930,Z1930⟩,⟨Z2787,Z6987,Z2787,Z2787⟩⟩,⟨⟨Z369,Z4600,(R Z7769 u104 104),Z369⟩,⟨Z1358,(R (R Z5583 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2189,(R Z6452 u88 88),Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R Z7336 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4855,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1500,Z5757,Z1500,Z1500⟩,⟨Z2329,Z6644,Z2329,Z2329⟩,⟨Z3465,(R (R Z7455 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7582,(R u1 Z40 1)⟩,⟨(R u20 Z1007 20),Z5224,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1808 103),Z6074,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),Z6850,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z284,Z4320,(R (R Z7687 u64 64) u88 88),Z284⟩,⟨Z1210,(R (R Z5472 u63 63) u127 127),Z1210,Z1210⟩,⟨Z1970,(R (R Z6336 u16 16) u80 80),Z1970,Z1970⟩,⟨Z2850,(R (R Z7069 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4708 u63 63) u127 127),(R Z7800 u104 104),(R u65 Z441 65)⟩,⟨Z1396,Z5621,Z1396,Z1396⟩,⟨Z2232,(R (R Z6492 u64 64) u88 88),Z2232,Z2232⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4893 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),Z5802,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3563,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,Z7618,(R u1 Z90 1)⟩,⟨Z1107,(R (R Z5257 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1830,Z6126,Z1830,Z1830⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6870,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z300,(R (R Z4420 u63 63) u127 127),Z7715,Z300⟩,⟨(R u93 Z1286 93),Z5510,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6368,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u49 Z2902 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z502,(R Z4777 u106 106),Z7823,Z502⟩,⟨(R u60 Z1426 60),Z5667,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),Z6544,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3331,(R (R Z7420 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z773 u80 80),(R Z5095 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1627 u16 16),Z5954,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2467,(R (R Z6788 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3620,Z7498,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R Z7645 u88 88),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R Z5292 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1858,Z6192,Z1858,Z1858⟩,⟨(R u62 Z2749 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4527 u106 106),(R Z7743 u104 104),(R u103 Z341 103)⟩,⟨Z1333,(R Z5544 u106 106),Z1333,Z1333⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4822,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1484 93),(R Z5718 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6600 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3393,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5137 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5998 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6808,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3677,(R Z7521 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7565 u64 64),(R u65 Z26 65)⟩,⟨(R u20 Z995 20),Z5183,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1763 u106 106),Z6046,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2552 113),Z6833,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z4195,(R Z7670 u88 88),Z247⟩,⟨(R Z1196 u88 88),Z5443,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,(R (R Z6312 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2817,Z6995,Z2817,Z2817⟩⟩,⟨⟨Z380,(R (R Z4620 u63 63) u127 127),(R Z7773 u104 104),Z380⟩,⟨Z1370,(R (R Z5597 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2209,(R (R Z6462 u88 88) u104 104),Z2209,Z2209⟩,⟨(R u60 Z3068 60),Z7343,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4862,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5770 u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3498,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7589 u104 104),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z5234 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1818,Z6082,Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z6855 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z288,Z4336,Z7691,Z288⟩,⟨(R u20 Z1214 20),Z5477,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z1974 u104 104),(R (R Z6344 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2859,(R (R Z7079 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z459,Z4753,(R Z7806 u104 104),Z459⟩,⟨Z1409,(R Z5634 u106 106),Z1409,Z1409⟩,⟨Z2238,(R Z6502 u104 104),Z2238,Z2238⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7405 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z715,Z5058,Z715,Z715⟩,⟨(R u29 Z1556 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6770,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3575,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3979,(R Z7631 u64 64),(R u1 Z101 1)⟩,⟨Z1116,Z5262,Z1116,Z1116⟩,⟨Z1834,Z6148,Z1834,Z1834⟩,⟨Z2666,(R Z6882 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z317,Z4452,Z7721,Z317⟩,⟨(R u93 Z1299 93),Z5521,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2043,Z6382,Z2043,Z2043⟩,⟨(R u113 Z2934 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,Z4800,Z7833,Z525⟩,⟨(R u76 Z1442 76),(R Z5687 u106 106),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2273,Z6552,Z2273,Z2273⟩,⟨Z3339,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5972 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6793,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3637,(R Z7503 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4123,(R (R Z7651 u64 64) u88 88),(R u20 Z160 20)⟩,⟨Z1148,Z5299,Z1148,Z1148⟩,⟨(R Z1865 u104 104),Z6212,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2764,Z6952,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4550 u63 63) u127 127),(R (R Z7747 u64 64) u104 104),(R u103 Z345 103)⟩,⟨Z1342,(R Z5552 u106 106),Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6424,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3009 60),(R (R Z7300 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z555,(R Z4831 u106 106),Z555,Z555⟩,⟨(R u93 Z1488 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R Z6610 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3422,(R (R Z7442 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z934,Z5142,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6006,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3707,Z7528,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7537,(R u1 Z4 1)⟩,⟨Z980,(R Z5150 u106 106),Z980,Z980⟩,⟨Z1734,Z6020,Z1734,Z1734⟩,⟨(R u113 Z2521 113),(R Z6820 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4147,(R Z7658 u88 88),(R u76 Z178 76)⟩,⟨Z1161,Z5422,Z1161,Z1161⟩,⟨(R Z1870 u104 104),Z6254,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2779,(R (R Z6974 u88 88) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z356,Z4556,Z7754,Z356⟩,⟨Z1348,(R Z5568 u106 106),Z1348,Z1348⟩,⟨Z2156,Z6434,Z2156,Z2156⟩,⟨(R (R Z3048 u124 124) u127 127),Z7310,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4840,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1493 93),Z5738,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R Z6622 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,(R (R Z7447 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R Z7571 u88 88),(R u65 Z31 65)⟩,⟨(R u20 Z1000 20),Z5213,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1789,(R Z6056 u88 88),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6842,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z4239,(R Z7676 u88 88),Z267⟩,⟨Z1203,Z5455,Z1203,Z1203⟩,⟨Z1949,(R (R Z6322 u16 16) u80 80),Z1949,Z1949⟩,⟨(R Z2835 u127 127),(R Z7011 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z4670 u63 63) u106 106) u127 127),Z7782,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨Z2218,(R Z6474 u88 88),Z2218,Z2218⟩,⟨(R (R u60 Z3077 60) u64 64),Z7367,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4870,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5779,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2338 45),Z6680,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3512,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7606 u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,Z6094,Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R Z6860 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z293,(R (R Z4368 u63 63) u127 127),Z7703,Z293⟩,⟨(R u20 Z1219 20),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2019 103),(R Z6354 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2871,(R (R Z7110 u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z483 u12 12),(R Z4761 u106 106),(R Z7815 u104 104),(R Z483 u12 12)⟩,⟨Z1414,(R (R Z5646 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2243,Z6524,Z2243,Z2243⟩,⟨Z3317,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z722,Z5069,Z722,Z722⟩,⟨(R u93 Z1581 93),(R Z5843 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2435,Z2435⟩,⟨Z3613,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R Z7637 u88 88),(R u65 Z116 65)⟩,⟨Z1128,(R Z5270 u106 106),Z1128,Z1128⟩,⟨Z1839,(R (R Z6174 u16 16) u80 80),Z1839,Z1839⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z331,(R (R Z4510 u63 63) u127 127),Z7734,Z331⟩,⟨Z1316,Z5533,Z1316,Z1316⟩,⟨Z2048,(R Z6398 u64 64),Z2048,Z2048⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7210,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4806 u106 106),(R Z7852 u64 64),(R u76 Z539 76)⟩,⟨(R u29 Z1469 29),Z5698,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R Z6566 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3372,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5120 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5982 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2498 49),Z6799,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3647,(R (R Z7511 u64 64) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7550,(R u65 Z19 65)⟩,⟨(R Z986 u84 84),(R (R Z5164 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,(R Z6028 u64 64),Z1750,Z1750⟩,⟨(R u49 Z2527 49),(R Z6824 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4156,(R (R Z7662 u88 88) u104 104),(R Z190 u84 84)⟩,⟨Z1172,(R (R Z5430 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2784 u126 126),(R (R Z6981 u64 64) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z363,(R (R Z4588 u63 63) u127 127),Z7759,Z363⟩,⟨Z1355,(R (R Z5576 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2160,Z6444,Z2160,Z2160⟩,⟨(R u60 Z3055 60),Z7330,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4850,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1497 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z6632,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,Z7578,(R u1 Z36 1)⟩,⟨(R u20 Z1004 20),Z5218,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1798 103),Z6066,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2578 49),(R Z6847 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z4314,(R Z7683 u88 88),Z277⟩,⟨(R u20 Z1207 20),(R (R Z5463 u63 63) u127 127),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1967,(R (R Z6330 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2844,Z7024,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4692 u63 63) u127 127),(R Z7795 u64 64),(R u1 Z414 1)⟩,⟨Z1391,Z5612,Z1391,Z1391⟩,⟨Z2224,(R Z6484 u88 88),Z2224,Z2224⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4884 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5797 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),(R Z6708 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3540,(R (R Z7469 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7612,(R u65 Z70 65)⟩,⟨Z1096,Z5249,Z1096,Z1096⟩,⟨Z1827,Z6118,Z1827,Z1827⟩,⟨Z2626,Z6864,Z2626,Z2626⟩⟩,⟨⟨Z297,Z4388,(R Z7710 u104 104),Z297⟩,⟨(R u29 Z1255 29),Z5499,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6362,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7174,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z496 76),Z4771,Z7819,(R u76 Z496 76)⟩,⟨(R u60 Z1420 60),Z5658,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),(R Z6538 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3321,(R (R Z7417 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z750,Z5090,Z750,Z750⟩,⟨(R u93 Z1593 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3617,Z7490,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4024 u106 106),(R (R Z7642 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1141,Z5279,Z1141,Z1141⟩,⟨Z1852,Z6184,Z1852,Z1852⟩,⟨Z2731,(R (R Z6941 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z335 103),Z4518,(R Z7740 u64 64),(R u103 Z335 103)⟩,⟨Z1327,Z5538,Z1327,Z1327⟩,⟨(R Z2053 u39 39),Z6408,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7235 u88 88),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z544 76),Z4815,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1474 29),Z5711,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z6578,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3384,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z908,Z5129,Z908,Z908⟩,⟨(R (R Z1658 u80 80) u88 88),Z5990,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z6805 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3672,Z7517,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7556 u64 64),(R u65 Z23 65)⟩,⟨(R u20 Z992 20),Z5178,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1760 u106 106),Z6038,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2549 113),Z6830,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4186 u63 63) u127 127),(R Z7667 u88 88),(R u65 Z232 65)⟩,⟨Z1192,Z5438,Z1192,Z1192⟩,⟨Z1936,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1936,Z1936⟩,⟨(R (R Z2808 u39 39) u63 63),Z6989,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z372,Z4607,(R Z7770 u104 104),Z372⟩,⟨Z1359,(R Z5591 u106 106),Z1359,Z1359⟩,⟨Z2197,(R Z6456 u88 88),Z2197,Z2197⟩,⟨(R u60 Z3062 60),(R Z7340 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4858 u63 63) u127 127),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1501 29),(R (R Z5760 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6648,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,(R (R Z7456 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7585,(R u1 Z41 1)⟩,⟨(R u20 Z1008 20),Z5226,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z1809 103),Z6076,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),Z6851,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z285,Z4326,Z7688,Z285⟩,⟨Z1211,(R Z5474 u106 106),Z1211,Z1211⟩,⟨(R Z1971 u104 104),(R (R Z6338 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2852,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4719 u63 63) u127 127),(R (R Z7802 u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1406,(R (R Z5624 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2235,Z6494,Z2235,Z2235⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z695 u16 16),Z4894,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z5803,Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R Z6736 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3566,(R (R Z7474 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,Z7620,(R u1 Z91 1)⟩,⟨Z1108,Z5258,Z1108,Z1108⟩,⟨Z1831,Z6130,Z1831,Z1831⟩,⟨(R u20 Z2647 20),Z6871,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z302,Z4426,Z7716,Z302⟩,⟨(R u93 Z1287 93),Z5515,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2029 103),Z6376,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4779,Z7828,(R Z510 u106 106)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5671 u63 63) u127 127),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2256 60),Z6546,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3333,(R (R Z7421 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z774 u80 80),Z5096,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1628 u64 64),Z5962,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2473,(R (R Z6790 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3632,(R Z7500 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4046 u63 63) u127 127),(R Z7646 u88 88),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R Z5294 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1859,(R Z6202 u104 104),Z1859,Z1859⟩,⟨(R u62 Z2754 62),(R Z6947 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u103 Z342 103),Z4536,(R Z7744 u104 104),(R u103 Z342 103)⟩,⟨Z1335,Z5545,Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R Z6418 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7297 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4825 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1485 93),Z5719,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z6604 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,(R (R Z7437 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z931 u84 84),Z5138,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6000 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6809,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3689,Z7522,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7566 u64 64),(R u65 Z27 65)⟩,⟨(R u20 Z996 20),(R (R Z5186 u63 63) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6834,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z255,Z4219,(R Z7671 u88 88),Z255⟩,⟨(R Z1197 u88 88),Z5445,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1945,(R (R Z6314 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u103 Z2819 103),Z7002,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4649 u106 106),(R Z7774 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1374,Z5598,Z1374,Z1374⟩,⟨Z2210,(R (R Z6464 u88 88) u104 104),Z2210,Z2210⟩,⟨(R u60 Z3072 60),(R Z7345 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z615 76),Z4863,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3500,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7591,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z5235,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z6084,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z6856 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z289,(R Z4344 u106 106),Z7694,Z289⟩,⟨Z1215,(R (R Z5480 u63 63) u127 127),Z1215,Z1215⟩,⟨Z1975,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1975,Z1975⟩,⟨(R Z2864 u64 64),(R (R Z7080 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z466,Z4754,(R (R Z7807 u64 64) u104 104),Z466⟩,⟨Z1410,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1410,Z1410⟩,⟨Z2239,(R Z6504 u104 104),Z2239,Z2239⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7406 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z5062,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5813 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R Z6771 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3578,(R (R Z7480 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3980,(R Z7632 u64 64),(R u1 Z102 1)⟩,⟨Z1117,Z5263,Z1117,Z1117⟩,⟨Z1835,Z6154,Z1835,Z1835⟩,⟨(R Z2675 u124 124),(R Z6883 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4465 u63 63) u127 127),(R Z7722 u64 64),(R Z323 u39 39)⟩,⟨Z1304,(R Z5525 u106 106),Z1304,Z1304⟩,⟨Z2044,Z6384,Z2044,Z2044⟩,⟨(R u113 Z2939 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z529,Z4801,(R Z7836 u64 64),Z529⟩,⟨(R u76 Z1445 76),(R Z5688 u106 106),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2275 76),Z6554,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3351,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5109,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5974,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6794 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3639,(R Z7505 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4130,(R (R Z7652 u88 88) u104 104),(R Z163 u12 12)⟩,⟨Z1149,(R (R Z5302 u63 63) u127 127),Z1149,Z1149⟩,⟨(R Z1866 u104 104),Z6224,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2770,(R Z6959 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4551 u63 63) u127 127),Z7748,(R u103 Z346 103)⟩,⟨Z1344,Z5555,Z1344,Z1344⟩,⟨(R Z2133 u106 106),Z6426,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3041,(R (R Z7301 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z556,Z4833,Z556,Z556⟩,⟨(R u93 Z1489 93),(R Z5732 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),(R Z6612 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z936,Z5143,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6008,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6815,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3708,Z7532,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z7546,(R u1 Z6 1)⟩,⟨(R Z983 u84 84),(R (R Z5156 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,Z6022,Z1735,Z1735⟩,⟨Z2522,(R (R Z6821 u88 88) u104 104),Z2522,Z2522⟩⟩,⟨⟨Z180,Z4152,(R (R Z7659 u64 64) u88 88),Z180⟩,⟨Z1167,Z5425,Z1167,Z1167⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6270,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2781 u126 126),(R Z6975 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z357,(R Z4561 u106 106),Z7756,Z357⟩,⟨Z1349,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1349,Z1349⟩,⟨Z2157,Z6436,Z2157,Z2157⟩,⟨(R Z3049 u124 124),Z7313,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4842 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1494 93),Z5739,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R Z6624 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,(R (R Z7448 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7572 u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z1001 20),(R Z5215 u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1791 u39 39),Z6058,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z6843,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,(R (R Z4250 u63 63) u127 127),(R (R Z7677 u64 64) u88 88),Z270⟩,⟨Z1204,Z5458,Z1204,Z1204⟩,⟨Z1950,(R (R Z6324 u16 16) u80 80),Z1950,Z1950⟩,⟨Z2840,Z7016,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z4671 u63 63) u106 106) u127 127),Z7784,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1384,(R (R Z5607 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2219,(R Z6476 u88 88),Z2219,Z2219⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7376 u64 64) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4872,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5782 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6694,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3528,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7608 u104 104),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z5243,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z6096,Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R Z6861 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z294,Z4370,(R Z7705 u104 104),Z294⟩,⟨(R u20 Z1220 20),Z5494,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2021 103),(R Z6356 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2877,(R Z7112 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4767 u63 63) u127 127),(R (R Z7816 u64 64) u104 104),(R u76 Z486 76)⟩,⟨(R u20 Z1415 20),(R (R Z5649 u63 63) u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2244,(R Z6530 u64 64),Z2244,Z2244⟩,⟨Z3318,(R (R Z7412 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5072 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2446,(R (R Z6782 u16 16) u80 80),Z2446,Z2446⟩,⟨Z3614,(R (R Z7486 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4016,(R Z7638 u88 88),(R u65 Z117 65)⟩,⟨Z1138,Z5271,Z1138,Z1138⟩,⟨Z1846,Z6178,Z1846,Z1846⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6936 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z332,(R (R Z4511 u63 63) u127 127),Z7736,Z332⟩,⟨Z1321,(R Z5535 u106 106),Z1321,Z1321⟩,⟨Z2049,(R Z6402 u88 88),Z2049,Z2049⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7224,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u76 Z541 76),Z4807,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1470 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R Z6570 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5121,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5984 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),Z6800,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3649,Z7513,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,Z7552,(R u65 Z20 65)⟩,⟨Z988,(R Z5172 u106 106),Z988,Z988⟩,⟨Z1751,Z6032,Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R Z6826 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4164 u106 106),(R (R Z7663 u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1186,Z5433,Z1186,Z1186⟩,⟨Z1924,(R (R Z6298 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2785 u126 126),Z6985,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z365,(R Z4595 u106 106),Z7766,Z365⟩,⟨Z1356,Z5577,Z1356,Z1356⟩,⟨Z2161,(R Z6448 u64 64),Z2161,Z2161⟩,⟨(R u60 Z3056 60),(R Z7333 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4852 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1498 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z6636,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,Z7579,(R u1 Z37 1)⟩,⟨(R u20 Z1005 20),(R (R Z5221 u63 63) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1799,(R Z6070 u104 104),Z1799,Z1799⟩,⟨(R u49 Z2586 49),(R Z6848 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z4316,(R Z7685 u88 88),Z281⟩,⟨(R u20 Z1208 20),Z5464,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1968,(R (R Z6332 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2846,Z7025,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4705 u63 63) u127 127),(R Z7797 u104 104),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5616 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2225,(R Z6488 u88 88),Z2225,Z2225⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z671,(R (R (R Z4888 u63 63) u106 106) u127 127),Z671,Z671⟩,⟨(R u93 Z1531 93),(R Z5798 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6710 u64 64),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3553,(R (R Z7471 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7615,(R u65 Z71 65)⟩,⟨Z1098,(R Z5251 u106 106),Z1098,Z1098⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨Z2628,(R Z6868 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z298,Z4397,(R (R Z7711 u64 64) u104 104),Z298⟩,⟨Z1278,(R (R Z5502 u63 63) u127 127),Z1278,Z1278⟩,⟨(R (R u103 Z2026 103) u104 104),Z6364,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7176 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z497 76),Z4772,Z7820,(R u76 Z497 76)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5662 u63 63) u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2250 60),(R Z6540 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3323,(R (R Z7418 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z771 u80 80),Z5091,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z5859 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6786 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3618,Z7494,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R Z7643 u88 88),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z5281,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1853,(R Z6188 u88 88),Z1853,Z1853⟩,⟨Z2734,(R (R Z6943 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z336 103),(R Z4525 u106 106),(R Z7741 u104 104),(R u103 Z336 103)⟩,⟨Z1329,(R (R Z5541 u63 63) u127 127),Z1329,Z1329⟩,⟨(R Z2054 u39 39),Z6410,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7280,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z545 76),Z4817,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1477 29),Z5712,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z6580,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3385,(R (R Z7434 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z926,(R Z5131 u106 106),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5992,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6806 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3674,Z7519,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7558,(R u65 Z24 65)⟩,⟨(R u20 Z993 20),Z5179,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1761,(R (R Z6042 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R Z6831 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4187 u63 63) u127 127),(R Z7668 u88 88),(R u65 Z233 65)⟩,⟨Z1193,Z5439,Z1193,Z1193⟩,⟨Z1937,(R (R Z6306 u16 16) u80 80),Z1937,Z1937⟩,⟨(R Z2810 u39 39),Z6992,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z374 u16 16),Z4608,(R Z7771 u104 104),(R Z374 u16 16)⟩,⟨Z1360,Z5592,Z1360,Z1360⟩,⟨Z2198,(R Z6458 u88 88),Z2198,Z2198⟩,⟨(R u60 Z3066 60),(R Z7341 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4859,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1502 29),(R Z5768 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6656,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,(R (R Z7458 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,Z7586,(R u1 Z42 1)⟩,⟨(R u20 Z1009 20),Z5229,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z1810 103),Z6078,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),Z6853,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z286,Z4328,(R Z7689 u104 104),Z286⟩,⟨(R u20 Z1212 20),Z5475,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1972 u104 104),(R (R Z6340 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2853,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4720 u63 63) u127 127),(R Z7803 u104 104),(R u65 Z452 65)⟩,⟨Z1407,(R Z5632 u106 106),Z1407,Z1407⟩,⟨Z2236,Z6496,Z2236,Z2236⟩,⟨Z3310,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3310,Z3310⟩⟩,⟨⟨Z696,(R (R Z4897 u63 63) u127 127),Z696,Z696⟩,⟨(R u29 Z1554 29),(R (R Z5806 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6755,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3570,(R (R Z7476 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7622 u64 64),(R u1 Z92 1)⟩,⟨Z1111,Z5259,Z1111,Z1111⟩,⟨Z1832,(R Z6138 u104 104),Z1832,Z1832⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6872,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z308,(R Z4442 u106 106),Z7718,Z308⟩,⟨(R u93 Z1292 93),Z5516,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z6378,Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R (R Z4783 u63 63) u127 127),Z7830,Z512⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5673 u106 106),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2259 60),Z6548,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3335,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z776,(R (R Z5101 u63 63) u127 127),Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),Z5966,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6791 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3633,(R Z7501 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4047 u63 63) u127 127),(R Z7649 u88 88),Z139⟩,⟨Z1146,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1146,Z1146⟩,⟨Z1860,Z6206,Z1860,Z1860⟩,⟨Z2757,Z6948,Z2757,Z2757⟩⟩,⟨⟨Z343,Z4538,(R Z7745 u104 104),Z343⟩,⟨Z1336,Z5546,Z1336,Z1336⟩,⟨(R u109 Z2121 109),(R Z6420 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7298 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z551,Z4827,Z551,Z551⟩,⟨(R u93 Z1486 93),Z5720,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R Z6606 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3413,(R (R Z7438 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R Z932 u84 84),Z5139,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6002,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6810 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3690,Z7524,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7567 u88 88),(R u65 Z28 65)⟩,⟨(R u20 Z997 20),(R (R Z5189 u63 63) u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1786 u39 39),Z6050,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),(R Z6838 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z4220,(R Z7673 u88 88),Z261⟩,⟨(R Z1198 u88 88),(R Z5447 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1946,(R (R Z6316 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u103 Z2823 103),Z7003,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4652 u106 106),(R (R Z7775 u64 64) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1380,Z5599,Z1380,Z1380⟩,⟨Z2211,(R Z6468 u88 88),Z2211,Z2211⟩,⟨(R (R u60 Z3073 60) u64 64),Z7353,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4864,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1506 29),Z5774,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6668,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3505,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7594,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z5237,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z6086,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z6857 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,Z4348,(R Z7697 u104 104),Z290⟩,⟨Z1216,(R Z5488 u106 106),Z1216,Z1216⟩,⟨(R Z1976 u104 104),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2866 u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z477,Z4756,(R Z7808 u104 104),Z477⟩,⟨Z1411,Z5638,Z1411,Z1411⟩,⟨Z2240,Z6510,Z2240,Z2240⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7408 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z5063,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5838 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6773,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3579,(R (R Z7481 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R Z7633 u88 88),(R u1 Z103 1)⟩,⟨Z1119,Z5264,Z1119,Z1119⟩,⟨Z1836,Z6156,Z1836,Z1836⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6886 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z328,(R (R Z4466 u63 63) u127 127),Z7730,Z328⟩,⟨Z1307,Z5526,Z1307,Z1307⟩,⟨Z2045,Z6386,Z2045,Z2045⟩,⟨Z2942,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z530,Z4802,Z7840,Z530⟩,⟨(R u76 Z1451 76),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u76 Z2277 76),Z6560,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3352,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5110,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,Z5976,Z1639,Z1639⟩,⟨(R (R Z2487 u80 80) u104 104),Z6795,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3642,(R Z7506 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4132,(R Z7653 u88 88),(R u76 Z172 76)⟩,⟨Z1154,(R (R Z5306 u63 63) u127 127),Z1154,Z1154⟩,⟨(R Z1867 u104 104),Z6226,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2772,(R Z6971 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z347,(R (R Z4552 u63 63) u127 127),Z7749,Z347⟩,⟨Z1345,(R (R Z5558 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2150,Z6428,Z2150,Z2150⟩,⟨Z3045,(R (R Z7304 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z557,Z4834,Z557,Z557⟩,⟨(R u93 Z1490 93),(R Z5733 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R Z6616 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,(R (R Z7444 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z941 20),Z5144,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z6012,Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R Z6817 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3710,Z7533,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,Z7547,(R u1 Z8 1)⟩,⟨(R Z984 u84 84),(R Z5158 u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,Z6024,Z1736,Z1736⟩,⟨(R u49 Z2523 49),(R Z6822 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z182 76),Z4154,(R (R Z7660 u88 88) u104 104),(R u76 Z182 76)⟩,⟨Z1169,Z5426,Z1169,Z1169⟩,⟨(R u109 Z1906 109),Z6286,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2782 u126 126),(R Z6977 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z359,Z4575,Z7757,Z359⟩,⟨Z1353,Z5572,Z1353,Z1353⟩,⟨Z2158,Z6438,Z2158,Z2158⟩,⟨(R (R Z3050 u124 124) u127 127),Z7317,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4844,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1495 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,(R (R Z7450 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7575 u88 88),(R u65 Z34 65)⟩,⟨(R u20 Z1002 20),Z5216,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z1796 103),Z6062,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z6845,Z2575,Z2575⟩⟩,⟨⟨Z275,(R (R Z4251 u63 63) u127 127),(R Z7679 u88 88),Z275⟩,⟨Z1205,Z5459,Z1205,Z1205⟩,⟨Z1956,(R (R Z6326 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2841,Z7017,Z2841,Z2841⟩⟩,⟨⟨Z406,(R (R (R Z4672 u63 63) u106 106) u127 127),(R Z7786 u64 64),Z406⟩,⟨Z1385,Z5608,Z1385,Z1385⟩,⟨Z2220,(R Z6480 u88 88),Z2220,Z2220⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7380,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4875 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5785 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z6701,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3531,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7610 u104 104),(R u65 Z68 65)⟩,⟨Z1091,(R (R Z5246 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1825,(R Z6098 u64 64),Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z295,Z4378,(R Z7706 u104 104),Z295⟩,⟨Z1221,Z5495,Z1221,Z1221⟩,⟨(R u103 Z2022 103),Z6358,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7127 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z488 76),Z4769,(R (R Z7817 u64 64) u104 104),(R u76 Z488 76)⟩,⟨(R u60 Z1417 60),Z5654,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2245 60),Z6534,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3319,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z747 u16 16),Z5088,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),(R (R Z6783 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3615,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4022 u106 106),(R Z7640 u88 88),(R u65 Z118 65)⟩,⟨Z1139,(R (R Z5276 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1847,Z6180,Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4512 u63 63) u127 127),Z7738,(R u103 Z333 103)⟩,⟨Z1322,Z5536,Z1322,Z1322⟩,⟨Z2050,(R Z6404 u88 88),Z2050,Z2050⟩,⟨(R u60 Z2962 60),(R Z7229 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z542 76),Z4809,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1471 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),(R Z6572 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z883,(R (R Z5126 u63 63) u127 127),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5986,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z6801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3651,Z7515,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7553,(R u65 Z21 65)⟩,⟨(R u20 Z990 20),(R Z5174 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1754,Z6034,Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4175,(R (R Z7665 u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z1187,Z5434,Z1187,Z1187⟩,⟨Z1925,(R (R Z6300 u16 16) u80 80),Z1925,Z1925⟩,⟨(R Z2786 u126 126),Z6986,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z366,(R Z4596 u106 106),(R Z7767 u64 64),Z366⟩,⟨Z1357,(R (R Z5580 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2162,(R Z6450 u88 88),Z2162,Z2162⟩,⟨(R u60 Z3060 60),(R Z7334 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4854,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1499 93),(R Z5754 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z6640,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,(R (R Z7454 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R Z7580 u104 104),(R u1 Z39 1)⟩,⟨(R u20 Z1006 20),Z5223,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1800,(R Z6072 u104 104),Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6849,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z4318,(R (R Z7686 u64 64) u88 88),Z282⟩,⟨Z1209,(R Z5466 u106 106),Z1209,Z1209⟩,⟨Z1969,(R (R Z6334 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2847,(R (R Z7068 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4707 u63 63) u127 127),(R Z7798 u104 104),(R u65 Z440 65)⟩,⟨Z1395,(R Z5618 u106 106),Z1395,Z1395⟩,⟨Z2229,(R (R Z6490 u64 64) u88 88),Z2229,Z2229⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7400 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4890,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,(R (R Z6716 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3559,(R (R Z7472 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7616,Z88⟩,⟨Z1105,Z5253,Z1105,Z1105⟩,⟨Z1829,(R Z6124 u88 88),Z1829,Z1829⟩,⟨(R u60 Z2645 60),Z6869,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z299,(R (R Z4418 u63 63) u127 127),Z7712,Z299⟩,⟨(R u93 Z1281 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6366,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u49 Z2895 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z499 76),Z4773,Z7821,(R u76 Z499 76)⟩,⟨(R u20 Z1424 20),Z5663,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2253,Z6542,Z2253,Z2253⟩,⟨Z3328,(R (R Z7419 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z772 u80 80),Z5093,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,(R (R Z5865 u63 63) u127 127),Z1606,Z1606⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6787 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3619,Z7495,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R (R Z7644 u88 88) u104 104),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R (R Z5284 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1854,Z6190,Z1854,Z1854⟩,⟨(R u62 Z2748 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z340,(R Z4526 u106 106),(R Z7742 u104 104),Z340⟩,⟨Z1330,Z5542,Z1330,Z1330⟩,⟨(R Z2055 u39 39),Z6412,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7293 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z546 76),Z4821,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5716 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2306 45),Z6584,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3392,(R (R Z7435 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z927,Z5132,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5996,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6807,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3675,Z7520,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7564,(R u65 Z25 65)⟩,⟨(R u20 Z994 20),(R (R Z5182 u63 63) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1762 u106 106),(R (R Z6044 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2551 113),Z6832,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,(R (R Z4188 u63 63) u127 127),(R Z7669 u88 88),Z244⟩,⟨(R Z1195 u88 88),(R (R Z5442 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,(R (R Z6310 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u103 Z2816 103),Z6994,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4619 u63 63) u127 127),(R Z7772 u104 104),(R Z377 u16 16)⟩,⟨Z1368,Z5593,Z1368,Z1368⟩,⟨Z2199,(R Z6460 u88 88),Z2199,Z2199⟩,⟨(R u60 Z3067 60),(R (R Z7342 u64 64) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4861 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1503 29),(R Z5769 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6658,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3496,(R (R Z7459 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R Z7587 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z1014 20),Z5230,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1815,Z6080,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6854,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z287,Z4334,Z7690,Z287⟩,⟨(R u20 Z1213 20),Z5476,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z1973 u104 104),(R (R Z6342 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2856,(R (R Z7078 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z455,Z4751,(R Z7804 u104 104),Z455⟩,⟨Z1408,(R Z5633 u106 106),Z1408,Z1408⟩,⟨Z2237,Z6500,Z2237,Z2237⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7404 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z714,(R (R Z4900 u63 63) u127 127),Z714,Z714⟩,⟨(R u29 Z1555 29),Z5807,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6769,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3572,(R (R Z7477 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,Z7630,(R u1 Z99 1)⟩,⟨Z1114,(R Z5261 u106 106),Z1114,Z1114⟩,⟨Z1833,Z6146,Z1833,Z1833⟩,⟨Z2660,(R Z6873 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z314,(R Z4444 u106 106),Z7720,Z314⟩,⟨(R u93 Z1293 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,Z6380,Z2042,Z2042⟩,⟨(R u113 Z2933 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4799,(R Z7831 u64 64),Z524⟩,⟨Z1440,(R (R Z5679 u63 63) u127 127),Z1440,Z1440⟩,⟨(R Z2264 u12 12),Z6550,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3337,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5104,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5970 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3635,(R Z7502 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4048 u63 63) u127 127),(R Z7650 u88 88),Z141⟩,⟨(R Z1147 u88 88),Z5298,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1864,Z6210,Z1864,Z1864⟩,⟨Z2763,Z6950,Z2763,Z2763⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4549 u63 63) u127 127),(R Z7746 u104 104),(R u103 Z344 103)⟩,⟨Z1337,(R (R Z5550 u63 63) u127 127),Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z6422,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z554,Z4828,Z554,Z554⟩,⟨(R u93 Z1487 93),Z5721,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),(R Z6608 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,(R (R Z7441 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z933 u84 84),(R Z5141 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6004,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6811,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3691,Z7525,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7568 u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z998 20),Z5208,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1787 u39 39),Z6052,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6840 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,(R Z4227 u106 106),(R Z7674 u88 88),Z262⟩,⟨(R Z1199 u88 88),Z5450,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1947,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1947,Z1947⟩,⟨(R u103 Z2829 103),Z7004,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4656 u106 106),Z7776,(R (R Z402 u88 88) u104 104)⟩,⟨Z1381,(R Z5601 u106 106),Z1381,Z1381⟩,⟨Z2212,(R Z6470 u88 88),Z2212,Z2212⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7354 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z4867 u63 63) u127 127),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5775,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2336 45),(R Z6670 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3506,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R Z7597 u104 104),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R Z5240 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6090,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z6858 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z291,Z4356,Z7698,Z291⟩,⟨Z1217,(R Z5489 u106 106),Z1217,Z1217⟩,⟨(R u103 Z2015 103),Z6350,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2867,(R Z7099 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z478,Z4757,(R (R Z7811 u64 64) u104 104),Z478⟩,⟨Z1412,Z5639,Z1412,Z1412⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7409 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z5066 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5839 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3589,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3994,(R (R Z7635 u88 88) u104 104),(R u1 Z104 1)⟩,⟨Z1120,(R (R Z5267 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1837,Z6158,Z1837,Z1837⟩,⟨(R Z2677 u84 84),(R (R Z6932 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z329,(R (R Z4467 u63 63) u127 127),(R Z7731 u64 64),Z329⟩,⟨Z1310,Z5528,Z1310,Z1310⟩,⟨Z2046,Z6388,Z2046,Z2046⟩,⟨Z2946,(R Z7203 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z531,Z4803,(R Z7841 u64 64),Z531⟩,⟨(R (R Z1461 u84 84) u124 124),Z5693,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u76 Z2286 76),Z6562,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3353,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5114 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,Z5978,Z1645,Z1645⟩,⟨(R u49 Z2490 49),Z6796,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3644,(R Z7507 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z174,Z4134,(R Z7654 u88 88),Z174⟩,⟨Z1155,(R (R Z5309 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1868,(R (R Z6236 u16 16) u80 80),Z1868,Z1868⟩,⟨Z2773,(R Z6972 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z353,Z4553,Z7751,Z353⟩,⟨Z1346,(R Z5566 u106 106),Z1346,Z1346⟩,⟨Z2151,Z6430,Z2151,Z2151⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7305 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z564,(R (R Z4837 u63 63) u127 127),Z564,Z564⟩,⟨(R u93 Z1491 93),(R Z5734 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R Z6618 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z962,(R (R Z5147 u63 63) u127 127),Z962,Z962⟩,⟨Z1723,Z6014,Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R Z6818 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3715,Z7534,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33117 ok33117)
