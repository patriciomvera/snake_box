import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s29031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 158336117096472) (lf 774702704026288152) (lf 158336117096472) (lf 158336117096472)) (node (lf 1564847) (lf 5534689829625983565832) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 8560172052492199690288) (lf 7852564549) (lf 7852564549))) (node (node (lf 1122313) (lf 878307491057238046) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 7084360459103108497438) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 1153051256106614792) (lf 5436416009) (lf 5436416009)) (node (lf 7449944145) (lf 8707800059272789360708) (lf 7449944145) (lf 7449944145))) (node (node (lf 96217938911371) (lf 1008916280780783688) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 6715425586424339398702) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 8707800029585975410702) (lf 6510223437) (lf 6510223437)) (lf 17248936127)) (node (node (lf 118207768879239) (lf 963865987433283630) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 918834387863830582) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1153018272636338212) (lf 1810635) (lf 1810635)) (lf 3457327))) (node (node (node (lf 1335435) (lf 86871082819614) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 7084360455804573614104) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 1153011673687425032) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 9002947953457562779696) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778629) (lf 819749701120606252) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 900806792530427934) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 6789194529629104635916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 8707800060372300988486) (lf 16443662515) (lf 16443662515))) (node (node (lf 792713258540826760) (lf 10939760724) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64325255864341) (lf 900815588623450158) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933397) (lf 8707691946493453205524) (lf 5704933397) (lf 5704933397)) (lf 3547567)) (node (node (lf 31337759301653) (lf 963870385479794742) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 105558754050112) (lf 12416639129) (lf 12416639129)) (node (lf 6510338135) (lf 8707755005684329529380) (lf 6510338135) (lf 6510338135)) (lf 3440955))) (node (node (node (lf 9463472261) (lf 9664315459) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 864774696573861912) (lf 11208532105) (lf 11208532105)) (node (lf 1026930679425286276) (lf 7305739390291907379208) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 860233) (lf 7674728341350577111096) (lf 860233) (lf 860233))) (node (node (lf 909820592747806859) (lf 864790095440904244) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524510351) (lf 8264925065921484406828) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 1153049057351761932) (lf 114912724082885) (lf 114912724082885)) (node (lf 134706416615604) (lf 8781713142954398154832) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1220629) (lf 83572548075544) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1008901982364893230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 8707655918795945803798) (lf 135804116066455) (lf 135804116066455)) (lf 3424531)) (node (node (lf 466969) (lf 112159850397772) (lf 466969) (lf 466969)) (node (lf 1564851) (lf 8265105225299742343240) (lf 1564851) (lf 1564851)) (node (lf 141302345474257) (lf 9003074047650059616292) (lf 141302345474257) (lf 141302345474257)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 810737553325326360) (lf 2617368583) (lf 2617368583)) (node (lf 15637880969) (lf 83571205849112) (lf 15637880969) (lf 15637880969)) (node (lf 4899528773) (lf 8707754990291166740488) (lf 4899528773) (lf 4899528773)) (node (lf 68726792233005) (lf 9003056044246666379320) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11610988677) (lf 105558351306816) (lf 11610988677) (lf 11610988677)) (node (lf 3288719405) (lf 864785694777147436) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806791) (lf 8781388847497343172622) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986815033) (lf 9076897092324469669996) (lf 7986815033) (lf 7986815033))) (node (node (lf 47830836387863) (lf 783720902826508332) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669491) (lf 8265042163909842763828) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510256201) (lf 6789149506826970382372) (lf 6510256201) (lf 6510256201)) (lf 3260709)) (node (node (lf 14765490324) (lf 6641539518842936737816) (lf 14765490324) (lf 14765490324)) (node (lf 1548461) (lf 1098955282677194764) (lf 1548461) (lf 1548461)) (node (lf 1925351) (lf 8707800042780114944038) (lf 1925351) (lf 1925351)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 319523) (lf 774702707113295896) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 6789077433839769534472) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 9076680886557006659632) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205143286557491204) (lf 89620801503262) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 810734799982854174) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1152999579327774732) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726385) (lf 1153035866970128452) (lf 7315726385) (lf 7315726385))) (node (node (lf 783713206245908618) (lf 112163272900684) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282388627) (lf 7896017207143898185774) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 9003056021156922195982) (lf 123709085556881) (lf 123709085556881)) (lf 140753462083774)) (node (node (lf 100615985488007) (lf 864790094165835828) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 8265105215404137693238) (lf 35737953558553) (lf 35737953558553)) (node (lf 122060556353738) (lf 8560118002699601379364) (lf 122060556353738) (lf 122060556353738)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 107213927612460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 810731501447970840) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 8707610875103090622472) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 8781695110963702595632) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 900814488306475052) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486540) (lf 918821191039942686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 8560081960708442816524) (lf 5302231115) (lf 5302231115)) (node (lf 1108019665060905138) (lf 1153035867104346182) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 936845489248256136) (lf 123156242071648) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337364) (lf 918829987132964910) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704818709) (lf 9076861015148939018260) (lf 5704818709) (lf 5704818709)) (lf 3227913)) (node (node (lf 204823) (lf 918839886764146752) (lf 204823) (lf 204823)) (node (lf 12953526425) (lf 105561438453824) (lf 12953526425) (lf 12953526425)) (node (lf 6376054815) (lf 1153030367264423972) (lf 6376054815) (lf 6376054815)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 13087408212) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 864774699660869656) (lf 15637815463) (lf 15637815463)) (node (lf 56630151028807) (lf 9002839845076273135624) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449976939) (lf 9002893914660080746552) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 1008905279020490804) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384971431) (lf 7896017206044386557996) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301381) (lf 6051198666989325418510) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 1153052360450097232) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645284720644) (lf 774706006990356510) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 819754096549871668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 7674728322658879438870) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3277079)) (node (node (lf 101715094462601) (lf 9664364622) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 963882476215320652) (lf 1548349) (lf 1548349)) (node (lf 140752589668560) (lf 7231916401692590342182) (lf 140752589668560) (lf 140752589668560)) (lf 3375437))) (node (node (node (lf 4765048839) (lf 918823944382414872) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279761125512) (lf 8265105198911463276568) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874311) (lf 8560226073697495678984) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307833233580) (lf 9076861034940148318264) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171471) (lf 1008911880586788928) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 7896107278036934131756) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330887) (lf 7231871352502177021966) (lf 61029271330887) (lf 61029271330887)) (node (lf 958521) (lf 1153056760912593012) (lf 958521) (lf 958521))) (node (node (lf 47832447049751) (lf 900814493138354220) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 98961684283444) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704851481) (lf 8781397866791225835556) (lf 5704851481) (lf 5704851481)) (lf 3211559)) (node (node (lf 86441664369572064459407374) (lf 7526983234382605828120) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 1108015258624950299) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 8707908129171172032550) (lf 1990891) (lf 1990891)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 7379481339386699038744) (lf 1466531) (lf 1466531)) (node (lf 141300197728433) (lf 9002686722688942260232) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676933) (lf 8707755012281399296048) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907719) (lf 1008895937332641822) (lf 9731907719) (lf 9731907719)) (node (lf 59926403915789) (lf 7527091324072197799966) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 7231862344203410636812) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260479536) (lf 1153049061109858372) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 97316511015053) (lf 112161125793868) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 819750795330633774) (lf 1482805) (lf 1482805)) (node (lf 123159329734800) (lf 6125057704176870785044) (lf 123159329734800) (lf 123159329734800)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 98965710864436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 900825484228100160) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1153022670682914852) (lf 8389402717) (lf 8389402717)) (lf 3506485))) (node (node (node (lf 2483101701) (lf 100066498052150) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 7084369463003828371480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 7674638242969750470664) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 9003074054247129382960) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 1008900885470511148) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 963857187447930910) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 8560172032700990390284) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389566517) (lf 1153049061244076102) (lf 8389566517) (lf 8389566517))) (node (node (lf 82814444134824463330082835) (lf 774702708455473176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 95663149400110) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667591) (lf 6789140491931134230550) (lf 7986667591) (lf 7986667591)) (lf 3457291)) (node (node (lf 1677893641) (lf 105562780958784) (lf 1677893641) (lf 1677893641)) (node (lf 1007677) (lf 7896125307828606435400) (lf 1007677) (lf 1007677)) (node (lf 15101321375) (lf 9002947946860493013028) (lf 15101321375) (lf 15101321375)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 10939924604) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 7896107267041817853976) (lf 12416589989) (lf 12416589989)) (node (lf 118210990497927) (lf 8560172030501967134728) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 8707755016679445807160) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988683) (lf 100066497888310) (lf 11610988683) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 7527091331768779194412) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 6125057700878335901710) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781975) (lf 1153051262549065832) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876933) (lf 864777999537930270) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 864790090139303988) (lf 31339772698647) (lf 31339772698647)) (node (lf 712789) (lf 8707908120375079010326) (lf 712789) (lf 712789)) (lf 3522847)) (node (node (lf 101165338640532) (lf 117657408553044) (lf 101165338640532) (lf 101165338640532)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 9002803832771928522790) (lf 827427) (lf 827427)) (lf 3539277))) (node (node (node (lf 13355786375) (lf 963877532842246168) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9076734907762302648328) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307430383788) (lf 1153055657374416952) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9961593097067773902854) (lf 105561438314560) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879702673) (lf 918828887621337132) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 1153018271159943182) (lf 1712209) (lf 1712209)) (lf 14020088513050675347548)) (node (node (lf 84023517546408279848181766) (lf 963864887921655852) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 1008905280899776564) (lf 105015642742935) (lf 105015642742935)) (node (lf 598041) (lf 7231916400593078714404) (lf 598041) (lf 598041)) (lf 3326247)) (node (node (lf 122056462221454) (lf 8264852997332330070040) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575607) (lf 6493884492663606050824) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 7231952435987167510576) (lf 1990819) (lf 1990819)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 89620399390744) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 7895990173451506008088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151792) (lf 7305649318299359805448) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369543845) (lf 1153030368069730352) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 86869740642334) (lf 13490004103) (lf 13490004103)) (node (lf 90673421238059478307602444) (lf 7527136360068471586846) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035209) (lf 9002749775282748817420) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990771) (lf 1153051260133146692) (lf 1990771) (lf 1990771))) (node (node (lf 97316510998665) (lf 123158389325902) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 864786791604420654) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 7674584206371291693076) (lf 16309215443) (lf 16309215443)) (lf 3227907)) (node (node (lf 7896026205551422750854) (lf 864791193677463606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 918839882334961728) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 8707745998485074772004) (lf 15101305037) (lf 15101305037)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 109964250185800) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 8264961083723387158552) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 9002803816279254106120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 9076897059339120836656) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 107213927448620) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1008893186271871006) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 1153030365653811212) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443654372) (lf 9076897071433748742214) (lf 16443654372) (lf 16443654372))) (node (node (lf 12013723795) (lf 864774701003046936) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1008901980485746734) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 8560027923010472411158) (lf 135804116164807) (lf 135804116164807)) (lf 3260685)) (node (node (lf 1677893641) (lf 963880281084444744) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558540946620442) (lf 1008916274136858696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 8781695104366632828964) (lf 1843297) (lf 1843297)) (lf 3260741))) (node (node (node (lf 1543577607) (lf 878288798956634136) (lf 1543577607) (lf 1543577607)) (node (lf 15637717129) (lf 8265060162915189489688) (lf 15637717129) (lf 15637717129)) (node (lf 8486466154191170060422) (lf 9076680864566774104072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 8707800052675719594040) (lf 8389501029) (lf 8389501029))) (node (node (lf 112709673787525) (lf 918839888039215168) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715618958) (lf 7527136367765052981292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 7305649321597894688782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913385) (lf 1153056760107286632) (lf 7986913385) (lf 7986913385))) (node (node (lf 810731505810817156) (lf 86871082958878) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633159703) (lf 7527172400960118521908) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272537) (lf 9003074039953478221846) (lf 6510272537) (lf 6510272537)) (lf 3277089)) (node (node (lf 12684796045) (lf 117657408864342) (lf 12684796045) (lf 12684796045)) (node (lf 12953559213) (lf 1008923970718318676) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 7674728331454972461094) (lf 1925349) (lf 1925349)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 89620399226904) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 8264916051025648255006) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 1153049057083326472) (lf 7047028805) (lf 7047028805)) (node (lf 16040911023) (lf 8781541999571487998020) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387275) (lf 109956397858883) (lf 96216999387275) (lf 96216999387275)) (node (lf 106114751766673) (lf 1008900880974118956) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465225) (lf 7674728318260832927758) (lf 5436465225) (lf 5436465225)) (lf 114852565098911132447113276)) (node (node (lf 87421443301511) (lf 864786795630952494) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 900819986267308086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 8707655926492527198244) (lf 761883) (lf 761883)) (lf 3457325)) (node (node (lf 6509813785) (lf 6715389545532692463640) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 6493893499862860808200) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 9002839867066505691184) (lf 7047258149) (lf 7047258149)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 1297089473536049176) (lf 774702704428941336) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1564831) (lf 6789068426640514777096) (lf 1564831) (lf 1564831)) (node (lf 7852564517) (lf 8707746005082144538672) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188963496369373188) (lf 900806791725080606) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055131685) (lf 7379508364282998194206) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1153055654153191432) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944113) (lf 8781587035567761784900) (lf 7449944113) (lf 7449944113))) (node (node (lf 96217938911367) (lf 109959484866627) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 7084360467899201519662) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502292552) (lf 8781587005880947834894) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 140753999085790)) (node (node (lf 118209782161559) (lf 1008901983707070510) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 1008906378532208694) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 7231952429390097743908) (lf 1827027) (lf 1827027)) (lf 3506479))) (node (node (node (lf 1597579) (lf 107212988088350) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 7379508360984463310872) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 6494001586253917896712) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 9076734929752535203888) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 864785697394393132) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936768500368374268044) (lf 7896107270340352737310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747592) (lf 7231916387398939181068) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577880275) (lf 8781587036667273412678) (lf 16577880275) (lf 16577880275))) (node (node (lf 936828446616682632) (lf 8322187331) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 7896107279136445759534) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 8707800032884510294036) (lf 64327135158341) (lf 64327135158341)) (lf 3383707)) (node (node (lf 1677910037) (lf 1008906381753581622) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 1008911876090347584) (lf 12953526453) (lf 12953526453)) (node (lf 6510338127) (lf 8781541981979301953572) (lf 6510338127) (lf 6510338127)) (lf 3473723))) (node (node (node (lf 10000343173) (lf 13087408206) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 864774696976515096) (lf 15637733541) (lf 15637733541)) (node (lf 1026932878448541828) (lf 7674674271766769500168) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257865) (lf 8560172056890246201400) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 900818886352986164) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 7084360466799689891884) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 9003074034455920082956) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443539636) (lf 9003074071839315427408) (lf 16443539636) (lf 16443539636))) (node (node (lf 46732801155093) (lf 963853892805378072) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 7084369478396991160372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 9002803823975835500566) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195157)) (node (node (lf 3825410057) (lf 963882480107700300) (lf 3825410057) (lf 3825410057)) (node (lf 1564843) (lf 963880279742267464) (lf 1564843) (lf 1564843)) (node (lf 123709958095056) (lf 9076861023945032040484) (lf 123709958095056) (lf 123709958095056)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 864780748853870616) (lf 4764852231) (lf 4764852231)) (node (lf 828759099600830600) (lf 963853888913047576) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 8781541966586139164680) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307900154029) (lf 9076843020541638803512) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758472325) (lf 105558753960000) (lf 13758472325) (lf 13758472325)) (node (lf 4362477615) (lf 7527172396562072010796) (lf 4362477615) (lf 4362477615)) (node (lf 44535523106831) (lf 9002749776382260445198) (lf 44535523106831) (lf 44535523106831)) (node (lf 974905) (lf 1153055660864077932) (lf 974905) (lf 974905))) (node (node (lf 47832447000599) (lf 810742500590780460) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 900818889842688052) (lf 105015777091751) (lf 105015777091751)) (node (lf 794709) (lf 7305658340891777351716) (lf 794709) (lf 794709)) (lf 3309861)) (node (node (lf 14765490316) (lf 6715326495137909162008) (lf 14765490316) (lf 14765490316)) (node (lf 1564735) (lf 1062946276330831899) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 9002947947960004640806) (lf 1990887) (lf 1990887)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 6641611576436974796824) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 7231799291609604079624) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1153029268558086192) (lf 15638241477) (lf 15638241477))) (node (node (lf 1188989885655097350) (lf 86867056287774) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 59926672416805) (lf 8264952079822667284510) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 6051207673089068548108) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315529777) (lf 8707908145663846449220) (lf 7315529777) (lf 7315529777))) (node (node (lf 783713206245908614) (lf 112155823800387) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308953267) (lf 8264952088618760306734) (lf 16308953267) (lf 16308953267)) (node (lf 123709085524113) (lf 8781713106670514438158) (lf 123709085524113) (lf 123709085524113)) (lf 135255903944894)) (node (node (lf 118208171532423) (lf 900818891184865332) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 1008906380411404342) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 8707691955289546227748) (lf 1810525) (lf 1810525)) (lf 3375413))) (node (node (node (lf 1089541) (lf 95668451541038) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 7896017195049270280216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663171) (lf 9002758780282980319240) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 9003056039848619868208) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490069641) (lf 918828892922937388) (lf 13490069641) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 8265060166213724373022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214667) (lf 9002803818478277361676) (lf 5302214667) (lf 5302214667)) (node (lf 2007157) (lf 8707908146763358076998) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248239752) (lf 123153624596547) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93091568025196665124454420) (lf 7896125293534955274286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135043605) (lf 1153055654958497812) (lf 64327135043605) (lf 64327135043605)) (lf 3260681)) (node (node (lf 31337759301641) (lf 105562780631104) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 8265105220901695832128) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6375989279) (lf 8560226089090658467876) (lf 6375989279) (lf 6375989279)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 117657408553027) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 7527172385566955733016) (lf 12416508041) (lf 12416508041)) (node (lf 98530627489893313900199942) (lf 1153022668803866632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 1153029269094957112) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 1008913530995081268) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971407) (lf 8264952087519248678956) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 6051207674188580175886) (lf 130306155323589) (lf 130306155323589)) (node (lf 13798700558169410289718) (lf 1153055658985029712) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10268876947) (lf 783713206245113886) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 7379562419573154644020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 1153030366324899862) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359007)) (node (node (lf 101715094446217) (lf 117657408553038) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 1008918473160114252) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652176) (lf 7305703377987562766374) (lf 140752589652176) (lf 140752589652176)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 89620398850072) (lf 9597689991) (lf 9597689991)) (node (lf 1044936280432230536) (lf 963853891463200792) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453641) (lf 8707800026287440527368) (lf 44535120453641) (lf 44535120453641)) (node (lf 1067481769849749676) (lf 1153051259327840312) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 25840603750411) (lf 1008911876090257472) (lf 25840603750411) (lf 25840603750411)) (node (lf 106114751783085) (lf 8265042159511796252716) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028197523471) (lf 7231916388498450808846) (lf 61028197523471) (lf 61028197523471)) (lf 860217)) (node (node (lf 84022336846697872777953286) (lf 918828891647868972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 963869282075787316) (lf 100617327796375) (lf 100617327796375)) (node (lf 696345) (lf 9076545771971115532324) (lf 696345) (lf 696345)) (lf 3227943)) (node (node (lf 105014031999119) (lf 711652309242986520) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 1108015258960576620) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 9003074048749571244070) (lf 1925315) (lf 1925315)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 7527055291976643887128) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 1153003977105915912) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 8781541988576371720240) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499207) (lf 1008893184392585246) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421238059478307651620) (lf 819741999237611550) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 7305649320498383061004) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385143260282928) (lf 8781713136357328388164) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114908697059469) (lf 112163273277516) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579237) (lf 8264961095818015064110) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329702032) (lf 6493992585651732906004) (lf 123159329702032) (lf 123159329702032)) (lf 3187075)) (node (node (lf 7896026205551489900690) (lf 963869285968166964) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 7896107289032050409536) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 7305793448880598712356) (lf 6241820749) (lf 6241820749)) (lf 3359031))) (node (node (node (lf 4630585349) (lf 105564056191040) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 7379517368183718068248) (lf 12282355879) (lf 12282355879)) (node (lf 97926090784102505085681668) (lf 8560081958509419560968) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 9076861030542101807152) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 1008913530458210348) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 1008893184392724510) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 7674737324360576057356) (lf 1679437) (lf 1679437)) (node (lf 7852564533) (lf 9003074066341757288518) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 783709907710230552) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 963865983540903982) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839052823) (lf 7231862349700968775702) (lf 5839052823) (lf 5839052823)) (lf 3178765)) (node (node (lf 3825410069) (lf 918844284810657864) (lf 3825410069) (lf 3825410069)) (node (lf 516147) (lf 8265060189303468556360) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 9076734923155465437220) (lf 1827031) (lf 1827031)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 9664692291) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 8265042148516679974936) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575462789314) (lf 8707745983091911983112) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15772246187) (lf 8781541992974418231352) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472331) (lf 900825489529700416) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 8264961094718503436332) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 6493992582353198022670) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 1153052362060709992) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147957909) (lf 900806796556959774) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508519) (lf 7896071253637961613364) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167513) (lf 9003056025554968707094) (lf 5839167513) (lf 5839167513)) (lf 3178785)) (node (node (lf 101165338640520) (lf 123154966773844) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389107765) (lf 1008918475039309900) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 7674674288259443916838) (lf 843843) (lf 843843)) (lf 3359055))) (node (node (node (lf 10134610055) (lf 1008895936929988632) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 7379472335485979164702) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 1153035862943596552) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863866925062) (lf 107215269625920) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783057) (lf 8265060173910305767468) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750412365) (lf 7674674275065304383502) (lf 53331750412365) (lf 53331750412365)) (lf 14020088513050675347516)) (node (node (lf 87421443301523) (lf 1008900884195442732) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 7379562420672666271798) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792315561036808216) (lf 7305703376888051138596) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3375405)) (node (node (lf 122058542669974) (lf 711652312329994264) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575599) (lf 7674476113383164837896) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 7305739412282139934768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 83572547936280) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 8264925054926368129048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231119024) (lf 7674584199774221926408) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449944167) (lf 8560226095687728234544) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432581) (lf 107212987924510) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 864777995511398430) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 1153011673955860492) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986913395) (lf 1153052359644790852) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697043081) (lf 117653516222531) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538930286629) (lf 7896071250339426730030) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 8560027921910960783380) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 1253401) (lf 900819990696493110) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 918839882737614912) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843421) (lf 1153029267752779812) (lf 1843421) (lf 1843421)) (lf 3277113))) (node (node (node (lf 2483200005) (lf 112159850332195) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 819738703387082776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026932878649893058) (lf 9076590792574226530312) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 1153055656837546032) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 864786796906020910) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 6641611587432091074604) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 8707800028486463782924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 134706416615604) (lf 1153055658313941062) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161207443) (lf 900803498022076440) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 95665833803822) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 8781388851895389683734) (lf 118211661586583) (lf 118211661586583)) (lf 3293453)) (node (node (lf 3825410069) (lf 1008916277358231624) (lf 3825410069) (lf 3825410069)) (node (lf 1564861) (lf 109959484915784) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 9003056033251550101540) (lf 794719) (lf 794719)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 774708756306296856) (lf 2617319431) (lf 2617319431)) (node (lf 12416589961) (lf 918817895189413912) (lf 12416589961) (lf 12416589961)) (node (lf 1035945575395639430) (lf 1153029265873731592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501005) (lf 9002947957855609290808) (lf 8389501005) (lf 8389501005))) (node (node (lf 11611021453) (lf 918839882200670272) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 864785691690139692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 7674584203072756809742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 9003083094431732973676) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 963857191340261406) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 900818886755680308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 712777) (lf 9076861016248450646038) (lf 712777) (lf 712777)) (lf 3178789)) (node (node (lf 14832279693) (lf 123154967003232) (lf 14832279693) (lf 14832279693)) (node (lf 1581245) (lf 117656066375764) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 8560172046994641551398) (lf 1990885) (lf 1990885)) (lf 3490133))) (node (node (node (lf 13355901063) (lf 774708756708950046) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 774706005648179230) (lf 15772016811) (lf 15772016811)) (node (lf 4899512329) (lf 8781713103371979554824) (lf 4899512329) (lf 4899512329)) (node (lf 131407344877742) (lf 9002902928456405270596) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87420906365063) (lf 109964249645128) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460881) (lf 94566322176044) (lf 12953460881) (lf 12953460881)) (node (lf 6510223439) (lf 8560172033800502018062) (lf 6510223439) (lf 6510223439)) (lf 17249001711)) (node (node (lf 100615985504407) (lf 900815592649981998) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 8265042165009354391606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 8781442902787499622436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522861)) (node (node (lf 6510092319) (lf 7084324427007554584600) (lf 6510092319) (lf 6510092319)) (node (lf 12819292319) (lf 7231763262812585050120) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 1153022671488221232) (lf 7852630117) (lf 7852630117)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 158336117375000) (lf 7895981166252251250712) (lf 158336117375000) (lf 158336117375000)) (node (lf 1581121) (lf 8707529810309797806088) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 8781532981377116962864) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143286557491204) (lf 918823944785068062) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 7527082316872943042590) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 6051171644292049518604) (lf 7047028745) (lf 7047028745)) (node (lf 7449747505) (lf 9002947964452679057476) (lf 7449747505) (lf 7449747505))) (node (node (lf 711647915559436422) (lf 109964250021960) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170899) (lf 7379508373079091216430) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 9002947934765865107470) (lf 123709085556937) (lf 123709085556937)) (lf 140753999085758)) (node (node (lf 100615985488019) (lf 95667176308782) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 100063880265782) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 7305739405685070168100) (lf 1827019) (lf 1827019)) (lf 3522863))) (node (node (node (lf 1335443) (lf 94568939913260) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 7527082313574408159256) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 7231871349203642138632) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1153035865627951152) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 864785690951942188) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 8265042151815214858270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249731208) (lf 7305703363693911605260) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880243) (lf 9002947965552190685254) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674638247921714299016) (lf 1008923970718318659) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93089501971846011145191444) (lf 8265042160611307880494) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 8707908119275567382548) (lf 46734814781461) (lf 46734814781461)) (lf 3178761)) (node (node (lf 1677910025) (lf 100065222819894) (lf 1677910025) (lf 1677910025)) (node (lf 106115288703129) (lf 963875879145603136) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338079) (lf 9002902910864219226148) (lf 6510338079) (lf 6510338079)) (lf 3522875))) (node (node (node (lf 11074084997) (lf 10939924564) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 7896071238244798824472) (lf 12416589991) (lf 12416589991)) (node (lf 1630279) (lf 8560117987306438590472) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 8707746009480191049784) (lf 15638241481) (lf 15638241481))) (node (node (lf 1206988890263601156) (lf 98966985932852) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403519221927) (lf 7379508371979579588652) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 9076861010750892507148) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 9076861048134287851600) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 1008889889079164952) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 7379517383576880857140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1153018271696814102) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277077)) (node (node (lf 84122774184073) (lf 1008918476381487180) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 1008916276016054344) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 1153051257985663012) (lf 140752589668572) (lf 140752589668572)) (lf 3293511))) (node (node (node (lf 2617434119) (lf 878307490654584856) (lf 2617434119) (lf 2617434119)) (node (lf 1044936280432230564) (lf 1008889885857841176) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 40136939708425) (lf 9002902895471056437256) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497500845) (lf 1153049060304551992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758734477) (lf 107215269298240) (lf 13758734477) (lf 13758734477)) (node (lf 4362477613) (lf 900814488709169196) (lf 4362477613) (lf 4362477613)) (node (lf 61028331806735) (lf 9076536752677232869390) (lf 61028331806735) (lf 61028331806735)) (node (lf 958569) (lf 1153056760375722092) (lf 958569) (lf 958569))) (node (node (lf 30238650327059) (lf 819749699845537836) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107859607) (lf 8265060178308352278580) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510256153) (lf 7674593222366639472676) (lf 6510256153) (lf 6510256153)) (lf 3326245)) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1062946277337956400) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 9076734924254977064998) (lf 1892547) (lf 1892547)) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 6715398552731947221016) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 8707538817509052563464) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241445) (lf 7674737344151785357360) (lf 15638241445) (lf 15638241445))) (node (node (lf 1188989885655097348) (lf 107212987596830) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 59926672416781) (lf 810734802667208734) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 6493992581253686394892) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047094321) (lf 8781695121958818873412) (lf 7047094321) (lf 7047094321))) (node (node (lf 783713206178758790) (lf 1008918477656555596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 810743598760230958) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734856) (lf 9076861011850404134926) (lf 123159329734856) (lf 123159329734856)) (lf 17248821441)) (node (node (lf 118209782210711) (lf 918833289694380084) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 7527172407557188288576) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 8781478931584518651940) (lf 6510321749) (lf 6510321749)) (lf 3391797))) (node (node (node (lf 872488965) (lf 107214061830190) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109418018) (lf 8264952076524132401176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1728707) (lf 7231916385199915925512) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1153049059767681072) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490135177) (lf 918841537910636588) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 918821193724297246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 1153018271025725452) (lf 13758980235) (lf 13758980235)) (node (lf 7852679221) (lf 8781695123058330501190) (lf 7852679221) (lf 7852679221))) (node (node (lf 1204243) (lf 123158389555296) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 8265060175009817395246) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726246480931749908) (lf 6125057705276382412822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293449)) (node (node (lf 1677910025) (lf 963875883037933632) (lf 1677910025) (lf 1677910025)) (node (lf 499755) (lf 1008911877969543232) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 8707800041680603316260) (lf 15101321431) (lf 15101321431)) (lf 3473729))) (node (node (node (lf 13221601413) (lf 123156242235488) (lf 13221601413) (lf 13221601413)) (node (lf 15637880999) (lf 900803493592891416) (lf 15637880999) (lf 15637880999)) (node (lf 98531217785703672605851654) (lf 7305793433487435923464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 7674737348549831868472) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 98966986260532) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458746023) (lf 810742499248603180) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 7231799294908138962958) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880279) (lf 9003074085033454960744) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190675) (lf 810734804009386014) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 7527136372163099492404) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 9076734915458884042774) (lf 6510272597) (lf 6510272597)) (lf 3440927)) (node (node (lf 828746454143238280) (lf 123154966773838) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 112158508171340) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 7674638259462424887334) (lf 843877) (lf 843877)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 83568521404440) (lf 10134560903) (lf 10134560903)) (node (lf 1044936280432214152) (lf 1008889887736987672) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7047028807) (lf 8781587002582412951560) (lf 7047028807) (lf 7047028807)) (node (lf 130307833036972) (lf 1153052358839484472) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 43433863667727) (lf 1008913531800387648) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524526737) (lf 900814491796176940) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465414) (lf 7305703364793423233038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1693418338862825528)) (node (node (lf 84023517438318590189256710) (lf 94567664304172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968418983) (lf 1008905279020580916) (lf 135801968418983) (lf 135801968418983)) (node (lf 794697) (lf 1153012775078117412) (lf 794697) (lf 794697)) (lf 3260711)) (node (node (lf 122606218043535) (lf 711652309645639704) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 140753326931995) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 9076861025044543668262) (lf 1925283) (lf 1925283)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 783709903281045528) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 869299194305118384) (lf 6493992579054663139336) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 9002902917461288992816) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778631) (lf 1008913529518686238) (lf 10268778631) (lf 10268778631)) (node (lf 90673421184014633310388236) (lf 8264961087021922041886) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 7674584201973245181964) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657385142991847472) (lf 9003074065242245660740) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114908697059465) (lf 123156241842254) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 7379562416274619760686) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 6789140490831622602772) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 7896026202252887867526) (lf 1008905282241953844) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543129) (lf 8265042170506912530496) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 7674728330355460833316) (lf 8389369941) (lf 8389369941)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 105562780491840) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 7527091320773662916632) (lf 11745419399) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 8707655911099364409352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1153051258790969392) (lf 16040911047) (lf 16040911047))) (node (node (lf 80396297311661228071944203) (lf 94568939749420) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026184060943) (lf 86869740781598) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 8707754992490189996044) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852433461) (lf 9076861042636729712710) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 810731505474502680) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 1008901980485697582) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667543) (lf 7305649325995941199894) (lf 7986667543) (lf 7986667543)) (lf 3195149)) (node (node (lf 204821) (lf 109960827093064) (lf 204821) (lf 204821)) (node (lf 516139) (lf 918844283468480584) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 1153035864822644772) (lf 14967038111) (lf 14967038111)) (lf 3195205))) (node (node (node (lf 1105927) (lf 13087408252) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 900803496679899160) (lf 12416491657) (lf 12416491657)) (node (lf 963880284776317062) (lf 8781532959386884407304) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1071986469458493610) (lf 9002902921859335503928) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9731940485) (lf 900825483422752832) (lf 9731940485) (lf 9731940485)) (node (lf 8781442908838841073806) (lf 819749698503360556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 6789140487533087719438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577650871) (lf 9076897090125446414440) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190661) (lf 918821195066474526) (lf 99516071190661) (lf 99516071190661)) (node (lf 30239992635415) (lf 8265006135112823734324) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272585) (lf 1153049058022850582) (lf 6510272585) (lf 6510272585)) (lf 3211553)) (node (node (lf 101165338624136) (lf 9664692308) (lf 101165338624136) (lf 101165338624136)) (node (lf 8389107757) (lf 8322187342) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 1153022670817132582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 1008889885857701912) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 7527046288075924013086) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 8707908112678497615880) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449731119) (lf 8560181070686570725444) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593105864873598982) (lf 918844280247222339) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12953460909) (lf 1008900880974069804) (lf 12953460909) (lf 12953460909)) (node (lf 5436465229) (lf 9002839848374808018958) (lf 5436465229) (lf 5436465229)) (lf 14020088513050675216444)) (node (node (lf 100615582834835) (lf 94567664681004) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 864791189650931766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 7674638258362913259556) (lf 778333) (lf 778333)) (lf 3391789)) (node (node (lf 122058542669966) (lf 6420241640352802766872) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575583) (lf 8559919828922833928200) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 7674674293757002055728) (lf 1876069) (lf 1876069)) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 107212585435160) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 783709906368053272) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620096901296) (lf 8707601867903835865096) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274567) (lf 8707800048277673082928) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 783720904101576748) (lf 9731907717) (lf 9731907717)) (node (lf 130304007577741) (lf 8265006123018195828766) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 9002758782482003574796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577896691) (lf 1153055658179723332) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559501) (lf 123151745450051) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638464533) (lf 8265006131814288850990) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771729391762) (lf 8707655917696434176020) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3416479)) (node (node (lf 1677910037) (lf 918834389206007862) (lf 1677910037) (lf 1677910037)) (node (lf 12953526455) (lf 8265060184905422045248) (lf 12953526455) (lf 12953526455)) (node (lf 1810637) (lf 7674737337554715590692) (lf 1810637) (lf 1810637)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 112161125957708) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 7379562404179991855128) (lf 11879637157) (lf 11879637157)) (node (lf 918844288368394372) (lf 1153018270757289992) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 1153056756349190192) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 1008901984982138926) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 7527055302971760164908) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 8781587004781436207116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443654324) (lf 8707908152260916215888) (lf 16443654324) (lf 16443654324))) (node (node (lf 14161436819) (lf 918817896531591192) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460757) (lf 8265105211006091182126) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164759) (lf 9076536757075279380502) (lf 135804116164759) (lf 135804116164759)) (lf 3162383)) (node (node (lf 3825410057) (lf 109960827469896) (lf 3825410057) (lf 3825410057)) (node (lf 1548467) (lf 1008916274136907848) (lf 1548467) (lf 1548467)) (node (lf 794705) (lf 9076843009546522525732) (lf 794705) (lf 794705)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 878296495538143256) (lf 4764803079) (lf 4764803079)) (node (lf 15637881009) (lf 83568521494552) (lf 15637881009) (lf 15637881009)) (node (lf 1646665) (lf 7674737322161552801800) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 9076734934150581715000) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758505101) (lf 918841539252813888) (lf 13758505101) (lf 13758505101)) (node (lf 1450033) (lf 864785692092792876) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 8560027918612425900046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913337) (lf 9076870070726705397868) (lf 7986913337) (lf 7986913337))) (node (node (lf 17044108140563) (lf 1008893187614048286) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855638) (lf 900818887158333492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839069209) (lf 1153051257046138902) (lf 5839069209) (lf 5839069209)) (lf 3195173)) (node (node (lf 12617678988) (lf 6346391613663047041048) (lf 12617678988) (lf 12617678988)) (node (lf 12685058221) (lf 123153624596564) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 8707745999584586399782) (lf 1876163) (lf 1876163)) (lf 3211609))) (node (node (node (lf 13356032135) (lf 783715955963707422) (lf 13356032135) (lf 13356032135)) (node (lf 15771984011) (lf 783713202218582046) (lf 15771984011) (lf 15771984011)) (node (lf 57729259970569) (lf 9003074032256896827400) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976937) (lf 1153030369411907652) (lf 7449976937) (lf 7449976937))) (node (node (lf 96216999387271) (lf 109964249694280) (lf 96216999387271) (lf 96216999387271)) (node (lf 864788446912544912) (lf 8265105209906579554348) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750395977) (lf 8707745986390446866446) (lf 53331750395977) (lf 53331750395977)) (lf 17249001663)) (node (node (lf 118208171548823) (lf 95667175931950) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 900819989354315830) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 9002803831672416895012) (lf 1827037) (lf 1827037)) (lf 3359023)) (node (node (lf 6510092313) (lf 7379472332187444281368) (lf 6510092313) (lf 6510092313)) (node (lf 1564855) (lf 8707502788712033533960) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 7305793455477668479024) (lf 7315693637) (lf 7315693637)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 303139) (lf 8264916047727113371672) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 6051207670890045292552) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 9002893910262034235440) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188989884648439812) (lf 918841536971112478) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 33538393350181) (lf 810734799580200990) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614661) (lf 9002650696090946486284) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726417) (lf 9076734940747651481668) (lf 7315726417) (lf 7315726417))) (node (node (lf 783705509597364358) (lf 112155421147203) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308936883) (lf 810743596075876398) (lf 16308936883) (lf 16308936883)) (node (lf 114912724066449) (lf 1153035863346249742) (lf 114912724066449) (lf 114912724066449)) (lf 140753998954686)) (node (node (lf 118208171532435) (lf 819754097892048948) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 1008906378532257846) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 7674674287159932289060) (lf 1728715) (lf 1728715)) (lf 3244337))) (node (node (node (lf 1597587) (lf 94567664214060) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 810731501045317656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 7674593206973476683784) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 8707908134668730171440) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268844169) (lf 900814494413422636) (lf 10268844169) (lf 10268844169)) (node (lf 8707655931444491223180) (lf 900806795214782494) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 7674638245168773726220) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 9076734941847163109446) (lf 16309182643) (lf 16309182643))) (node (node (lf 936845489248256140) (lf 1008923977362178134) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337380) (lf 900815591307804718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433477) (lf 9003074038853966594068) (lf 7852433477) (lf 7852433477)) (lf 3211529)) (node (node (lf 3825410071) (lf 900825488254632000) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 1008911876090396736) (lf 12416622745) (lf 12416622745)) (node (lf 6376054863) (lf 9076689887159191650340) (lf 6376054863) (lf 6376054863)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 9664364611) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 8265006119719660945432) (lf 11879637129) (lf 11879637129)) (node (lf 47834058006599) (lf 8707691939896383438856) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541542600) (lf 8781532985775163473976) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1207006482449645572) (lf 98961684193332) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131403519221903) (lf 7527082324569524437036) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 1153051256375050252) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986896951) (lf 1153051260938453072) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981044251920580612) (lf 83572548403224) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 8264961099116549947444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 7674674279463350894614) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162391)) (node (node (lf 101715094462613) (lf 112159850725452) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466222563498) (lf 112155823816780) (lf 104466222563498) (lf 104466222563498)) (node (lf 1153045214564942032) (lf 1153055656032239652) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663))) (node (node (node (lf 4764917767) (lf 900827138058944536) (lf 4764917767) (lf 4764917767)) (node (lf 1044931881714614408) (lf 83571205898264) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436416071) (lf 1153030365385375752) (lf 5436416071) (lf 5436416071)) (node (lf 130307833233612) (lf 9003074058645175894072) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7527046280383705464964) (lf 963875879145463872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381430828) (lf 900814489111822380) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61028197556295) (lf 1153011674090078222) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852597305) (lf 1153055660998295662) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832446984211) (lf 864785696119324716) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 918833288352202804) (lf 135802102669479) (lf 135802102669479)) (node (lf 696393) (lf 8560036937906308562980) (lf 696393) (lf 696393)) (lf 3162407)) (node (node (lf 2080563215) (lf 7379409281792660979736) (lf 2080563215) (lf 2080563215)) (node (lf 4362592303) (lf 1099008059235991579) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1153035864956862502) (lf 1892515) (lf 1892515)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 7084333434206809341976) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 8781325793804024987656) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 8560181059691454447664) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432583) (lf 963857187447791646) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124849165) (lf 7379517371482252951582) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614601) (lf 6789140486433576091660) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657385143260479568) (lf 9003056050843736145988) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 79724190736521) (lf 1008918479804039244) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 7379517380278345973806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912656949392) (lf 8707538824106122330132) (lf 114912656949392) (lf 114912656949392)) (lf 17248813248)) (node (node (lf 6715326495144419672198) (lf 98965710815284) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 900825483825446976) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 9076626836764408348708) (lf 6510321741) (lf 6510321741)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 98966986424372) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 810731504132325400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 7305703361494888349704) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8781713125362212110384) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 963864889196724268) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 86867056377886) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 8707691942095406694412) (lf 15772246155) (lf 15772246155)) (node (lf 8389566549) (lf 9003056051943247773766) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 711652313672171544) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 918829989817319470) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 6493992586751244533782) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 3825410071) (lf 1008911879311720512) (lf 3825410071) (lf 3825410071)) (node (lf 499739) (lf 918844280381472840) (lf 499739) (lf 499739)) (node (lf 1843423) (lf 8781587017975575740452) (lf 1843423) (lf 1843423)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 123158389719136) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 900803493995544600) (lf 15637733513) (lf 15637733513)) (node (lf 98531217821732469624815622) (lf 7674728314962298044424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 8560181064089500958776) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 1008913531129298998) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 7379517379178834346028) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 7674521152677973508110) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880247) (lf 9076861061328427384936) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925139) (lf 819742003264143390) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930791) (lf 864790089736650804) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839167561) (lf 1153035863883120662) (lf 5839167561) (lf 5839167561)) (lf 3490079)) (node (node (lf 84122707067016) (lf 9664692302) (lf 84122707067016) (lf 84122707067016)) (node (lf 8389140541) (lf 1008918473160163404) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 8560081975002093977638) (lf 827459) (lf 827459)) (lf 3490125))) (node (node (node (lf 11208302727) (lf 107212584943640) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 6420241643651337650206) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 9002947931467330224136) (lf 4899528713) (lf 4899528713)) (node (lf 1067481769849749676) (lf 9076897063737167347768) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961448981879698046982) (lf 105564056027200) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953460911) (lf 918828887218683948) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929465358) (lf 8560081961807954444302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1024123)) (node (node (lf 84023517546404981246148614) (lf 94567664353324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 1008905279020630068) (lf 135801968418967) (lf 135801968418967)) (node (lf 794649) (lf 6789194542823244169252) (lf 794649) (lf 794649)) (lf 3309863)) (node (node (lf 104464276177038) (lf 7895918115857467949080) (lf 104464276177038) (lf 104464276177038)) (node (lf 4228243487) (lf 140753327054956) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1153051258119880742) (lf 1990851) (lf 1990851)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608674) (lf 783709903683698712) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231151800) (lf 7231862342004387381256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 9076689893756261417008) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 89620801880094) (lf 110511187370119) (lf 110511187370119)) (node (lf 90673421238059478307651596) (lf 7379562407478526738462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 8560027917512914272268) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657384043480219696) (lf 9076861041537218084932) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 114910844559503) (lf 123151745400899) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 864786791201767470) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 7305649324896429572116) (lf 5839167571) (lf 5839167571)) (lf 3219847)) (node (node (lf 7896026205551489900678) (lf 98965711192116) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11511056563710617616408) (lf 900825486912454720) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8389369933) (lf 8560172045895129923620) (lf 8389369933) (lf 8389369933)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 109962102702152) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 819738700702728216) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 8781442887394336833544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1153052358302613552) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 94566322036780) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 8265105202209998159902) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 9002902897670079692812) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329169461) (lf 1153051260267364422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 819738704729260056) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 963865983540953134) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 7674584207470803320854) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 31337759285257) (lf 109960827142216) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 963880277192065096) (lf 417835) (lf 417835)) (node (lf 1826975) (lf 8707908128071660404772) (lf 1826975) (lf 1826975)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 734173610880778264) (lf 1006706695) (lf 1006706695)) (node (lf 15637880997) (lf 918817892505059352) (lf 15637880997) (lf 15637880997)) (node (lf 1035937878814244998) (lf 9002893888271801679880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 1153030368606601272) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 900827140743299136) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651726) (lf 7379562415175108132908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 7231862345302922264590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1112522164304265398) (lf 1153055660595642472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925125) (lf 86871082909726) (lf 12147925125) (lf 12147925125)) (node (lf 34638307581975) (lf 864790092823658548) (lf 34638307581975) (lf 34638307581975)) (node (lf 794711) (lf 8781713111068560949270) (lf 794711) (lf 794711)) (lf 3244321)) (node (node (lf 253979) (lf 1008923973939626070) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 123153624596558) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 7305793449980110340134) (lf 1892581) (lf 1892581)) (lf 3539279))) (node (node (node (lf 13355835527) (lf 1008913529116033048) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 774706002963824670) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 8781695088973470040072) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 8707755023276515573828) (lf 16040943791) (lf 16040943791))) (node (node (lf 87420906365067) (lf 918844288233209928) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879686289) (lf 94566322126892) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 1153022669206519822) (lf 53331750412361) (lf 53331750412361)) (lf 14020088513050138345532)) (node (node (lf 118207768879251) (lf 819750799357165614) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 8265006136212335362102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 8560081973902582349860) (lf 761931) (lf 761931)) (lf 3440941)) (node (node (lf 4362330137) (lf 6641602569237720039448) (lf 4362330137) (lf 4362330137)) (node (lf 1581247) (lf 6051171642093026263048) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 8707691961886615994416) (lf 7047258181) (lf 7047258181)) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 89620802043934) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 6715425574329711493144) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 9002749773083725561864) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8781587024572645507120) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499205) (lf 810742501865848876) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 900806792127774750) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 1153012773467504652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662547) (lf 8560226107782356140102) (lf 16443662547) (lf 16443662547))) (node (node (lf 114910844559497) (lf 123158389325908) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864357) (lf 864786794288775214) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933445) (lf 1153018271562596372) (lf 5704933445) (lf 5704933445)) (lf 3482023)) (node (node (lf 13745439023113) (lf 100065222492214) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 918839885421969472) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 8560181053094384680996) (lf 1826911) (lf 1826911)) (lf 3391803))) (node (node (node (lf 4630814725) (lf 112159850332227) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 7527136356769936703512) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 7231952413996934955016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 7305793459875714990136) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 1008913530592428078) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 783720898799976492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 9003056020057410568204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 134706416615604) (lf 8781695128555888640080) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 945853788350218387) (lf 83572548026392) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 963865986091106350) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 1153011674626949142) (lf 135804653068487) (lf 135804653068487)) (lf 3244303)) (node (node (lf 204809) (lf 112159850348620) (lf 204809) (lf 204809)) (node (lf 1548459) (lf 109959484964936) (lf 1548459) (lf 1548459)) (node (lf 141302345490641) (lf 1153049058962374692) (lf 141302345490641) (lf 141302345490641)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 783715955561054232) (lf 1543626759) (lf 1543626759)) (node (lf 15637815433) (lf 1008889885857792024) (lf 15637815433) (lf 15637815433)) (node (lf 44535120453701) (lf 8560181037701221892104) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 1153035866164822072) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 105564055650368) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 8707601871202370748430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974953) (lf 1153052362329145452) (lf 974953) (lf 974953))) (node (node (lf 30238650343447) (lf 86871083286558) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 7896107282434980642868) (lf 101717107957911) (lf 101717107957911)) (node (lf 712729) (lf 6494001601647080685604) (lf 712729) (lf 712729)) (lf 3227941)) (node (node (lf 14765162636) (lf 6420178589958019465240) (lf 14765162636) (lf 14765162636)) (node (lf 1548469) (lf 1008923972597448790) (lf 1548469) (lf 1548469)) (node (lf 1876131) (lf 7674737338654227218470) (lf 1876131) (lf 1876131)) (lf 3277145))) (node (node (node (lf 7305658333200028598407) (lf 864780749256523806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 8264925058224903012382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047094345) (lf 9076861008551869251592) (lf 7047094345) (lf 7047094345)) (node (lf 7449976881) (lf 8560226106682844512324) (lf 7449976881) (lf 7449976881))) (node (node (lf 96217938927759) (lf 1008916274136809539) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 1008900882853265452) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1153029266276384782) (lf 5436448841) (lf 5436448841)) (lf 17248936159)) (node (node (lf 100615582834823) (lf 95667175981102) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 9076590807967389319204) (lf 1810643) (lf 1810643)) (lf 3408175)) (node (node (lf 158333969612824) (lf 7527046284777389129752) (lf 158333969612824) (lf 158333969612824)) (node (lf 12819226783) (lf 9002650693891923230728) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 7674728336952530599984) (lf 7315693605) (lf 7315693605)) (lf 3277175))))))
set_option maxRecDepth 524288 in
private def p29031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14de3128537089d40f63f4872c86fb18e4038845886f70dec1e0837ca0770104087900ca073017c0f3816c9f67081c7d95031841240c281bc209056208bc07790358ed61cfe3fe873ea0670044006818ea063187c032823088a710a422947498fe61d221a5c07708ad0d1e1a583bd068d40be2d685c2a05b124c3058646a0571b0c5ab83d515851b0e1e783cb079a2b320cbc57d07fa1c1a0c9c1970032064a35ec6c30bb61af2338c01f01a63c52336c6710bb219b2814c297204f20443bcc7fb0ef1409635886b517511dee3d8877aa04709c415f50218c32089a405c80b101a1dfa80fc59b1ff540762d881f4a037166c0f150198b5e170a80bc3f906e940560998190a027100c0f74219840e00dc1488218a0230fd477a81f3201f04cc0ac500d816e039a805c0b7005140262db81f4a00f1a7435f4e1f9c3a387c33e8e1a9e7b3cf42c450058b6e07ca801c63b0475400638685c89f530fcc7d44fff8b5e3d8e2cd85c28b973d8c0f945c98b9615f42e447a587721ec43d2479790021e5a7fec4270c32110a7fdc5b10b853fe605b81049fef083c13a80289feb3f6c0454fdd80ba3f727f9c35304613fc61f984149fdf0abc33d4fed8c523fae210844c9cdf1b943758e6e9fd3083431b85f29fcf08c47f2c10b0e493f8e7f189970d5e26427f1c6b10d6a27527f0c0870ebb1d747efc8070e4d1e1e3fe87869fbb108422680871fb71efc40287249fb3006400f81049faf09cc1684fd589c626d277dc6ef1df53f4e3078fd18cce3bc43344fcf87ce102a7e6c3cf0de53f2e2c886f09f93107c21a4fc7900a1efa7e2c20704311bce37786f29f8701b405746f18dde1bc27e0c6ef07a61bca7dfc62b0c8d3ef61d2870e9f77107c2fb847508693ee639b875e9f6f19ec13983c69f6b1a7c2c44fb3863a17e401d821a9f63100c0f94faf8b6e100c3844f0d87f63c327d6c5b30daa1c1a7d5c3d50cc21bda20ec5af08393ea613982eb05ad3e9e2cb865b1df5107638683f70e11106e20e83bb08351c5e028843c8e2b002c38b87149f4b193c2584fa38176130c073445b80f6116a7d0c2eb1e81116e21485410c72116a7cbc5411f2d3e7e200870a9f3b182c21d47df8fbe1caa7cdc5f904313e661fe87049f2f0dcc7c14f958c723e4e34e83690dad3e4618583c69f1f01440ac4f8d826606523cdc7f30f353e2e213820b00a600a27c4c4891efd1d0e40387429f0f1864029843e8f771fa43dd4f85900e1d727c1c69d0dad3e062468f7f8c5e3dda7bec135078d1d96027833f02b11c6e38d87649ef7030401447df8fe61f7a7bcc0bf0209115621484549eef10a422b4f6f88523dba7bac5a50b562bd27b9c7d310113dc611d86370c761c2a7b7c63d08ad3db6106823a9ed704e40c74f698266063a7b3c5050b853d962cd8eee9ec704e41e34f618c723d7e214845a9ebb0ea417a84149eb710a431e845a9eb3083431e823a9eaf0f6c20c47378ffa1cda3e9c8170fa51ee63dc87458fe61d127aac69d0d713d4e40387b48eeb20343ba4f518b3a3d3e1ed81e29e9b1eec3f487628fbb1ed440387dc9de316747784f4b8d620f4c37a4f498c9619a27a3c2ef1e7d3d163c78801101d3d0e13982d28ff318b4323471f8e3e1fe27a0c3d908293cfe1d484149de70e947794f3b81c6078a3d7c20f04220f1a391c27305511c763d785090a0a16fc2cc870d0e3a1c8a79ac3e51e213c5e3be840a8e3b269c78b871c9e0308741ee82a28e3b3c047788f3309e21c72799c3cf079a2bb238ec71d12d13c6608181f48e3b0e541728f190e3a26f278ccf3308151c7632e86ef0f561eb438e871f10161fe437986e50d2d3c06780893b1e76077c26180e30b123c6479a8f3d827607ca79dc14b02a23cd279cc7ab0f1b20343c64f359e3207cc0fa817902023cd279bc42b085a162279ac839106e00a2799c3e513353cc618083289e5f16545c84f0187920f347804f2d879e0fa41728f2b8cba25ea794c65d052d3c9e1818f2584e60f741e34f17934e3c5c78c81f31e1a0634791c93b0abe26e278ccef11e323c7e17289689e3326f44a9896903ee0fa432e893b1e3e25ee37783910d62102c379877d9dee1eaa391c77d134d15de37783d50cba1a4c3fa87f70e461c743e9880b0dee15d42bb477d92f61df407481f51e311df64bd8f170ef93c861ca839114451df61f3877d072a0e4449d8f1f9e36262a78ec9e715063c6e1ef815303c13c664da80ed12a53c5e1e789bc8efb0b8c20587a90e461df44da86751de20afc13889689e2b078c0ef83df02b13c4e15f83b706b93c46180835c9e1f0e840e94f0d82f607ca785c6090c8d3c2630a84408fdb1d6c085c8050ecd0426084801702151ebe28485050b321c3478447218e421eba3c2c7210f091c4e38987ed0ba93c264d38f090806254a784c83710720f8c1dd81f712763bc40f181e102a625a406980e30282052c4db898b079a0b9401483910d6a102c3d5871d0f1a0ca4180899b1e0f0e84782c0951e0705fc0e94f019de23c041e98aec8f031fec3c04f019de207844fe815315893bfe40b877c9dfb04cc0144efb8d261bdc77cc7f71def2034405474b902e1d2a3a7c7eb0e9d15de2bb84ee9deb0e8c779c3d708293bc60728eef87c2078a65eccbb194e19fc65e4eed8bd217840f9817d02f61b5a775c0ad03a9) (ReplayFast.packedGroup 6 0x367460d8a3300aa42a403981c719b6346401780850e5e1e9c3e3862520c542a66ce90691aca18a460d842100aa34dc299844f0f7e2014392819b000141a61268a32a02f0ffc0f74a33a0d202540378d8700da34dc03581af013235946c38d3706a2336c519825f1aea0ac480b8a10a14f0d340c990a58806402284ac533212941a66ce8c1b20d2361a831d0a320c636ca851c62109d63faa850c5e90cf542562109094a13f0fd40f7509d83ce426e20481fea12b18a484a909986a241ba835c3f71de908ee11d8c1b1b5641ac84bc4290c5e124422b4ff380d23fca835c23b183636ac130906aa12700e40978529028d11062138440a0d7424c8355095a07e113a849c1c11b0d424680a819507f64072847c5d90cf542362c385850a85422e1ed81dca1070f6c20a408d8c5a023280bd01707f20f141685077946641dc2048a3ca0d736741278d650c5201a41048d8704be35d484180ad01561b8c6d98db5211608bc159906aa11718a403484210ee21e9c3e3844f211315444a050839b0e1b8c3748db31b6218b47855081877e0b4283ec533089d41de1f88375077a1052833c03d0a5204bc21b816f0f661d1e40287468ba317442e6905986a208c2300c427009a180219bc33706620f1a7f9c625207e08247f95057825e05ba82ac2af020d14de21083590a6e41bc81fd0590f891806269843e8bf7182c84544358a72162211dcdab047610d22e7c05d0c4908ee2e885cd0bf608ec2e78db30c02359402d90890e5a1fa43b78231045e0d4c8478d868c03173c6d9824d0dc6361a2e7c5f5047618bc32384891b2a180483b423ba0ce41546ce85fb0bea08ec6b290691b0e173c6ca842700ba17d412e8d7520fa021c015903f09a6415c21f507d8ba2173439687e90ede08bc157908c8b9f01740198601010e173c6d8423ba10608346ce805d010208ea2fdcdad0bfa365421385fb0c5e41f22fdcd9d0bf6419e31690548bf701746d685fb1b621a6439787a70f8e18946d985cf8d3a173a34cc1bf0001173e2e785cd0e5e1cb43d387e90f8e1dbc22790670a5e14cc34c8d64a0ff0cec35f4789816e044408344359b5610d43c4907f1b6642046c3824d1aca082402d862721121cb43f4876f045e423e157862f04ba35d4846c2b31f1a36ba843c20900b63fce3138ff2a10341fc046c6e31b65022e20083c68003022c000808ca0ff18bc21490871aca016c8448727100e1ed48408d8720f241fa845c4890c8d421e84190818c0e1ba483bcf551b613e36325867a992b071c7c64789992a36aa11dc1c301161cbc3d387c720ee08ec3c48646a0ef18946d9863108420dcc69b8533089e18846d7864b046619ea64acd9d00ba41a46c3824d1aca08243148c95045e41546da86fb2115325602e84210ee21d9c3d388050f8e1c94227855f01151a6636b83731a6d10d66d58dad0d3241dc6b2805b2102361c8448727100e1ed48438f7f0912365420f8033086e10d4826852920f212e46d88d191b66325419d8359009234dc0e3900ea11736bc12e82b31ae941e620f9078a11310a4043802b00663654244860b0881421e02d82090e4e1cb440387e90f6a1dbc11885d30c4e36cc7bf84891b2a41e60198437209a14a483c8db106763462840c05b0386022c39388070f6a1cb43f4876f00b61b8c6da8db3210a0d341a890810a8234da842c2090462188c8355077a0ee420e1268d86a10318bc21484590dae122434e8d9520f636c283fcd9520fb122422b4fdf9fbe1ed283dc033209941e6019904d1b62182480350778dc61ba46d98db120eb1a7430486b8a0e70824313835904611a6634c8daaa0e317a435f506f841218a41184ff5880616dc3834fe7841206ac1a88fe701151a666ce8dad20d2361c34c824d1ac91a666ce805d084218a482a8ff520d2361c1b4862d00ba06fc34c808aa0db0ac4117506980ba10840e186e30dd2022c6da8db31b621cbc396862d0d3a1e9c3f487c70ede419c6b2906906e634dc299844f0c4241ae37d8daea0d3108436b86fb0a5e36bc310844ea0cf108410486290462113c1a6852f0dad3fd669b8533035a1fbe7fa844e8d3318a410484210e4e1cbc39688070f4e1fa43f787c70ede113c117852f055e1a6282acd9d00ba36cc31287bf100a1c9482a50658f8a416411746998dae17a434c867b0baa19246d750639b5e1bec6da462588421894298844ea0c3100c8024007835a02246da872d0fd21dbc33e80071b5d417e7a987c0a0bb096c6ba505b8676056282cc7e90edd410e2c284d4800f410c37d8db2800b0a7426980e6800701e46b2807b1b3a18a40398cdb000600040028007056240dc11781e50ee21e9c3e3844f0a5e14c40c983691b65415e22e9055837e022a829c2b3045d414633485e90d71413620f86010a4e10da3c4c23704661274251860b049235d460d82af08ba12246ce842100ba070c8268daf0c421024045872f0e5a1e9c3f487c70f12113c173852f0a6219fc1408db31b5a1b5c827c5e90cd1413660d81c300ba109c106808b0e5e1e9c3e38c1b00ba1084827844f0c4a4132827c531209b36cc826869d0dd236c2826c6770be5152e18886be8a9315242c1854aa09701f47b750498d3a18542f950478a5210da784c4271e1141160d28088a0870d6481850418dd61b946c3833b1b6140fe018802d1929)) (q (ReplayFast.packedGroup 6 0x416e386841aa09341247b847398702099403680af033607147b8860b087e12cc2338d7319b2345c20485bd0e72324c824c6010eb31a2c6d04739816600d406382050eb21ce27e9c06d04be3f4c82d80a720ca4122833ca4d171e07f41c78bb916b6166c1ef81e2a0cb000c8328ce109c633447f985bd0382339452986fb0b9141960e08a4ca0931154824505b80da115482d505d88821854671505b8006414682489b509c61bac66e50498dd6367a81bc5bd13763ff62cd81de99c3138c2708ce09fa7097c7d5c06d1f4f115479d80029f371f1c3b8822e9ee311cc2338d929e9735cc3468d9e9e7711fc2338d9e9e6b18f422c4f298c5e1162075c0eb0e291ed60e287b49e33068c8334db380c240da6c3c6ef1f4d205e3109064901b06d4849480780d24252402c0531ff920063258fd28fff08347b847fd87aa3ca23fdc4271b651efe03c87be8fe7016c83645d180ca17423f8c427209114de03485368fd701a484c47e9840e3e6a3f3c6ef1f551f962ce8f3a8df31bbc37c4217840e085a10ac2070429086e103821a8867107c2194439883e10e23f1c3831e6907a60eb81e884570824115444f8842113a117c209045d08b6104822c8fc30ffc78c47db8dde3d2a37ac6ef0de9112e210844a8def1bbc37b47b188f2361a3ccc7b10f311d463d887508f3f1fac3cf47cf8fd61f6a3d3c7eb0f9d1cbe3d3872e8f8b1fa43e2473b8fd21cea05ac7fb01691f363fd87cc82632004098478f90021e3a3a0c80d0e811c6640687188f9720343e547a1902e1e823c9c8170f251f663f987fe8eb31fcc3ac47a38ffa1f623abc7fd0ead1cd640387348e23201438845d58fe217522bdc7e50af51e863f0857a8f3f1f9c2bd47418fc615ea1dcc7a107711cc63d183b88e331e7c1dc41318e8204c205ac7310169002e38c800a8e231c4400550478c1e4142820c62900d240c62718feaa04318d42294fed80c6428a7d6c06920dd0df6214837c8b9f11bc2e7434b88520d2a7d2c20b204108662ff82189f4301a47f64f9d88563e9238bc4270e2d3e561f98fa09f0f109c7ce427f841e09fa258c42b0961089e1058226887b109c21e4443884e110a22cc42908b10c3e108830e8a3b10b428e443f884e10fa21dc427087536ae31c8daa9edf0ff47d64f5980fa3d62793c4271f0d36d6031806919a136ce266843e9b630f141e183769b5f05cc0144dad81ee00a26cec5411f290cd619a83c6855b04cc82d42a7854e0efc1564d9582820742396c4790e59361e01e872c9aeb01c46b2c6351eed001e0388f6e8007000c84280071b0d180630886009a6f0fe47934d19850203123dfc1330f7d336e18881588ee31e9c3b84c1b869a14bc0ca47bf86e606523dac04300da02bc099802901ba1674338c4ad09b5001e36f8db31b6a001c00186fb1b5e1a0c82e444d8e2a1f0221bc59d0ce1001e60d8003090a306c3df8d6500b61efc6b28437216a113460d80030dbe1b946d98db10a821a7469b87b51a3241048578d950066001c6d6860f0d751efe6ba90b48f6b000c01790b70e4e201c3da872d217a3652396c41f0bee411a21bd0b5089a14bc60d80031b3a108430e805d089e1f043df8807100a1ed439286e51b6242dc68c80030dbe36cc8578d950bee00cc044856b086d113685a8c1b00061b7c3728db31b6236d41b38d650412187c02d90311a6e0da47c186fb0c7236bc6ce90650842336c0398c951a3242dc397872d0f4e1fa43e3876f089a19d4117503180061b7c6d986e51b620d9c6b2805b035a40c485b80891a3200cc8578d94a063000c1b38d650c3e1cbc39687a70fd21f1c3b79031069a3e0c31c8d9d20fb108483e43678c760d9c7c150c780fa3d6a862c1370b11430e10482bb045d430619d86bca177107c21b4231841208c282cc2090c3e4162842c0030dce1b846d890bb1b6535d684282451ae9419610490a30576419285fc1bd0001400e03c820d06e6400a85ec69d0c2a1ae285dcdb50df636bc33e8dad2173183c7aa50858006421485c50b5a16a000a85cc6df1b6542de01790aca16b1bac6c350538412414a859c61f20d942c603b8f5ea15f1a7483fc61520fd42168428002a15b06c404450a98c96199a842cdb50df61a0c6d7453f9fbe022221ac53f086941e622e8f769b5710a403d854108b1115e317808d8852115a001c08d1b5618bc001845d085241e422bc07108ad41e660d9079000636ac305847b1b2941e60468dab0c5e405c0015069885201f422b408d9b3a000c6d5808d08de098460d473d900a1cf2831c01f021902366ce8d871b56023400184611b2a418c6d547678ece20143928082a0c7182c80bc45d0c8d1e762d785c68477205c3ce83b8800736ac11d8003202e01dc66d8071183601ec69b807d1aca015485481ad146600041ac87270e5a36cc40387e90f6a1dbc83685cd20f217ec6ca501780f601c403e8c1b00aa35946c38d3703560d447f386271b6617ec6ca803301121cb43f4876f210a36d22fdc62f0bf528ce10482b100023f941154003847636ac519826100051fbe4f390171421000e6d5823b1466306c8348d651b3a18a483187ef000642a2855c6510cf5000e0398cdb00aa41b43b388050e4a000c04350a984ba35d2836c20920d91fbe60d8d37034a41a469b8d9d1aca18a460d80550a6610843f750638336) (ReplayFast.packedGroup 6 0x293254fc063212a1edc6b747ef84c2434c6b18d731b0a0ac469a81e7034e1fba4dac25f02310df65db816302c22de48688a9e823304641be8cdd19a61a34001437d823233742268503024e000c6658cd106fa336412d8cd5034e096c66a853719ca1edc670863312760bc47c6868719bd0df61be8ce50dc2096c66a4119a1ae140c093844d0232000c4da84e31e9526d600189b503ce3d2c5268aa303de34441fa906e95472a8c0b1903f1ace1a346af49b59a6a138c5dc4119a1ae140c093844d0232000a406c34d207d046612d89b5101a321408c8f3b09c6361427d81a71ee3294c68889e69e773cec0f783fb149a2edc0b18b789e77279c55181631e76069c6b04f3ba07e3eac0598c92936b096c69a8d3109c626d408c82fb20cd34ee29a8d7e9a2f34e43408d3a94a3011c305843e8eb3187c3148d9e8e73069c49f45038006140c81a90d308ce3362281c7390006435c281473980061ce4226812721ae433c86681e70eb22944001825f1e751d6686681a71e7624bc12f81ef0eb20fd4204893893c7079c4f14c8b849e419466e4c859faa34d46c28d6303ce0d444a990d11335255e1ed81e0824f435c4ab8cd9089a332c2998127014e26e25d7c063175e34b24abd0d7024e11340538956977334b40308d35175f425469749578006255c0f390d91a22254a406cfd3206e0d4440649579faa34d2406d099206e187c03082310ede1f1482081e71a691ede1a8903e8c030c1409f412780061ce40938041000618043db90d521951ede0388f2920691d662338d728c03049c300800321ae1edc08c87588f6f000c22690cd03ce404c4ab450384c23cea25bc59d03bd049e25b844d00061ce42818c8519ae332c3db8cd900ce14cc4068cdd00061ce4093480d807218747dd905f089d1ede0388f2921663372281c0030a06434c25b8739089a1edc0f3880d20263dc2406cd11014e254a3dccbb91a222a7a3dbc003191634d469985bd09c612d45dc8baf0b32135c3d1c5850b85140e86b8003096e1ce422685030f6e072c3d1805f1b26367c6498d8500723eec3d9810b20b2358c1238f4a8f6f000c22684b70e72435c28187a31b26367c6498d1700723eec3dc880c8f47138c2998bb68a07322c69c8d351a6616f427184b500723eec28187a30f6d34f669c8d310dc234f27b8c1e70b7a2a9239ccf7100e23ca439c44b7896e3e9c82e8cdd024f113466590d319b214cc4dc825f024d417602386e520b942ce1be86df19c912de25b82611f4e12dc001804721a63c248598d850dd2369225bd0d721ba072c7fe84b69a2316c40f844b780063e9c02384b709c6344225bcc930b7a12dc0ef859d1765437600190d71f4e42cc86dcd9f0dd6361286cc5bd1375368e27284e31b45435e0388454a09341246c786df1b113e9e0238fa721ab182c22050d380e23ca2868c3fb03dd255e00184f912ad433e2338d84a19b119c69a4fa780063e9c0388f3aa14712b4060509983ce34e281bc1e71a593f4e0f38d3099930d441a98d3c88eb12d47e4444d80da11340088fd3032a0d340c881e5213211d479480430082000c04e825f049e0984851903709c6332466a81b3127540de66c8c931ae640dc6b150a3889a027484c89b49fa74264226804300823f4c001509980da11d4794844d008e3dc400150378166018415890a29fa7026c81b4475889a0104023802b002201b400180a1032a0d347e9847519ba33646428cd71f761ecc0858fad19a24196346824719a511d67e9800300da1134023804108ea02747ea802b1b3e324c6c980b3096a3eec3db8737018d3f4e036845488eb115484c8d9f08ea364a7d5c06101e21cfc3b582311f5a187c6cf473988fe11cc6cb444d80da000c39c8455089a097c12782611ade358466a8d850c52018415884e3045e42543b5845f0e7e360c079860b016610fc64784d30d16362a226c06d00061ce47d5844d20ca11540018fd31e9541960368455219a1134832824b1b121a346b7506588aa3d2c52685bd036a2ee48328cc8a19b072466a8d852167138c859444d80da115412d824719aa36146b084e3207e0d3485980af032a04b4099844ca167029c4da4fa180c242ca22cc61f045d113612d8247023233546c48d151ac2323c1048061016600d43408d8d08b23614210844d1f41116631a8458a19733742348cd8a06b11fc66e40f580c20ac4117903501e9432634686851b7140fe7d0903f1f5942d63038646a14703bc81a822a9f7712d47dd509988d2117c6cb50958c520ac4849cf9b1f4112de25984b5096e364c6d0905b8c2210fa824c6e3209136de346868b1b6d41461fc8376a0931bac6de4d1183be07742be83bb07b607d45dc8b8f03f62a7a528c1270c021d6623387591ae51ce6036845500061ce4123824f14a2344422a8f4b038229347e9c4e319a61a3466e4db5819600a2688c0a720a1294639c824f1f551ce60368fd30e7241240538a5120b533266da8d1319923444848d0410c5242161588f9aa0df29345c781fd1771294600185bd0382294c5268a510b92338427185310df6339282dc4551ae6102400185bd0382294c8008a3ca0931ce47e9800300da11544da904909c6334c2de8409137640044d35049870235cc20485bd134e416c4dd47399fa6000c03684550e72049c2338455209235ca832c1332121))) (q (q (ReplayFast.packedGroup 6 0x93c6f6400b9ab6002c68680350e8a095612a825919b91d1603580c319be38cc6e182a7006e0a244b482471d2e011c057819b107639a413081cb1d9e34a43f48567025e1d843a281469077011c78486e91dc11fbe3028fc51e9a42ea123c47308f211847628cd51d9d0576248848f035e3b3a01ac00b1a1a02b422e806b1ab6337c71980351bda0574734825504c2370c767803705121fa43ad87ef1d6a123c0d7c68d1d8905761c081af06a20dec49b40358186337c1238e328017030c6ad8cdf1c6602cc005803503ca02b40ae8ded048f092c1208e691b860a9c0d782891261057666f8e331b6618a430f8eb509223b3a01ac00b015a002c0598d5b00be00d475a85490a6606a44a140358186122c248848f1d2e3b3c76284d9083e00e425a89b51076255449e87b302ba1c42005c00b006a3c8c6ad90d71d6a11b41238ecf104f098473440359ab6152403880af008e010c74b8d290a52068c4a0400b99be38cc07480c31ab6002c6948043039639a420481e7104e254c4a880351a730f6420a8d3587860aa201accdf1c66356c0f3840912a200d46e183f71de63e9412c8e9708f23b3a413c1ef03e234441fa85b5134e26bc2aa89ac806b03a4061821305120a9c4b3909f1291002e66f8e330166356c02f80c3025e00d46ca82551b860a9c1038289104e031439b800a9a631a047674d2d891e321268dc4131dc9345e10d8dc29a2b359476e4ce588fe119c767845788ae3ad2671c2491d9d33867c2821a99bf097c12d8cdd976e3b3a66dc071212d33660ad844509c614cc2a489ca999333246944cd59f023ad2668c6eb1d9d332e0a983df0b3a0782664c6eb039639a264bc06b091e3b143468e330d023b74645c2c70f1132167628bb98d1a38cc12d8bb78dd639a25d7c03f19b6086a551c6811d890c5e39387251f0a042c10d8fc5045e08c41e8831704e20fac38c879506b9137e02d90b689b313642c084de86fb042c39c8fad003e0df23f7c62900d20824210810b1f8e1ce47d6844f0162059c38847bf8c5201a415984e1212514de01e85368e7318a4034810b0dc3415411741a1859e18dc7b6416b826636b480a406f825e06840b5406780ce41f2002c06f000a322c001444d873e1052123c533089906ee34686811af504661818340814b09ec2f9406f800a092c001806f09c6001408c824f048e02ac05680a50d1a362439c81bb1b7a1b743f740a59aee35bc37080a48e731ce469c41bb8f7e06ea54fc5e10ccd25f63288817817209fa037c005102e01bc1278d9e902f001431f806f0496436a037c00500de3d6a406c3f5083120063728d7c8fdf36ec6db880121911f1609790388a6f14a4219444d835e250a14ec3fd078d049e1df81e281eb0d7c0ca40f18c6a3d7a002c11908ba000c05580050922097c321826101e235846af86e31ad635b437d86851ad103c600180f119aa336437486e319c63394673869d0df61b5c670880c81e3000c07882b10f863614371829d1b521bec37e8da305b225f2078cd731ade3fcc29b829c800b046404c80ad01561174001800501e233746b38d770f86367c245844d024e1f146b387c31b3e113484c80f4824f049c3e2c6230c4e36e46de86fb1b7d049e07a81e50322049c2b5855f13a11f0e030909081e3000c00280f08f6f15bc3acc557128514de0308d731b02205c281c6fb1af50a760308da7212235fa078c6df014b1a043468d7b1afe1bec6c040058232026422e800304b600140528cdd1ace362414e80f11b3d0a7627187b6814b096c05280050232000c14e825b0eb10a7602f825b08ba1bac14e8d850a6e205c6c78d8d0df6364214ec09901e33d84824400584b6001466e80a58dd63352002c25b0232117400180051a5a34c40528d3509c640fc68b8cc90df634fa052c25b01323d8469e400584b6046404c80ad0156029422e800301e2140c002829d1b3e359c6c484e3207e0e3449f429d80060a743accd610d021b846b48d6d0df635aa14ec0030eb21f0c6c28d8309c641042fb903f0f820d347a98195003e04cc3438d151b1600f414e87c48f87018400187c3214e08c23e2cfc90966039a3e1c76f0f8a410437086871b4e1b9c6d090b91b49001628180f104b6046404c80ad0156117400180051b3e359c6c484e3207e0d340ca81330377346c0dd893e800b096c04c80ad0156029422e80030dd636146b084e3207e0d340ca801f000a1a1c6c5450384b6116c82441a78b321352093cd970266069c68d40f184b60464056845d0006049c078845d015a1bac28140f19b0a35840788c8e8a07367c6b38c9701e3018405984e3208240fc3e1834d0e7e064c0f280f0824f096c08c8099015a02ac0528127000511362728f5f0c6a36e21bec34d0329049e214812706fa04cc80a819507f63d7c22d81f50bce36c42c28f7a86fb06d40e08d14824f10a440c81270322065401483fb08b607d46d885850181049e0998126834f14a44a041278b7a3ff44a24119800604646458119049e000c22681270a0604643f7806f1e6a092c123837d1ae6069c6c249b580723eea0d3c1e7034e10244f3909f14791fbe69c82470d1a34ba08cc503024e113408c87ef136a09846688ccb19aa0d4466981a720ed0df600184e306fa29323f7c127000611342818119136a09843f784e3175e2a7c1308d61034e) (ReplayFast.packedGroup 6 0x209c3aa8ec50e76343408b8edd0c46002c63f80871fce1c946ad810b045e0abc08481ed03d61c2a38dc62f0e351cee311802d0e751d5676e82491bda188c1298dc3001631fc3dc8cc5005a2ee43aa8a51114d306e301821a977311740058c7f0f72331401688271dba021c3938f5308ea2ee474b44758c0a11d25dcc4891d6a1884528c02d140b13847ee48a79d6a3434317834a904f002c63f805b049237b23e1c48d1d691ee612e8e690f6a3b741248ded0c46002c63f805b04a6370c12e8e690f8608bc03182af0576356c3dc8d0c8f87002c63f80310ecd0df60058c7f06fa11940268e968f7301cc3c447b5801606f463f47558c46016c39dc2bb010e3f94117471b891a0d2a370c00b037231fa29bcf811d8a12d429b4583801631fc1268555838639a2245c00b18fe11ac2328ec508af40b474b42478c42017401684e1048e3faa1bec00b18fe117423584651a29095600581a518fd091e7ed808482e3133421e415d806e0a247e2403d807a0c7410d406380ca0d44118403b8afa151a01ac177027d002e00582551b85002e0058cdf1c6600ec01a81151d8a0df40058035022a3b1401d810f19be084c1538e33198a0a240318eb508ce011c2138247114e356c0538171036a34a43da843c80c701ac66f848b1aca38cc76286851db900d601d8cdf1c6605746ad806d08ae3b1424a80351d6a018c3b08ece80c712547bf40359a1a002c22b8ec5023633140598cdf1c660a2401b8213054e00ec24a80630aaa3b3c52884b301921ccc39d810b0ec63f142e6906d006915563f4861d08da1d6c7e380a7089e157c4fe445782ba356c686803b0aaa01b466f8e3317723b3c7bf8eb508ce1f0c01a415d9a1a00ec0ae8ec50aaa160c76786e10e36119c22b471b8b7a079c0ad87b88dc3138c22b458382ba32122aaccdf1c660df624b868d1d9d091e0ad8eb50a9214cc2338ae882e33b1467289fc82bb056c686803b0426002c66f8e330236125466282a7051206a40f380a713ba27f40f88d110b6a281c2aa8a048077002c053803a818b160c2e1403b8076356c0ae8ec5035203120aec03b1ab63a5c109800b19be38cc08d8cc5054e0a240d480ab0122091c4fe40c59d2e11cc01d8d5b0016337c022810f1a1a079c2de80ab1ee101162788e97042638cc66282a709b20a2425a89fe80773a5c0058cdf1c6600ec0228cc502363b1423985bd02ba39a40b8875501890ab601f86050f8a0c743de871b043505c601f86051ea63e143e2821b1a520c44156900e82bb3b1466f8e330d1a098476740c588120704102404599be38cc036803f0c0a002c1448fc50ebe1d8c39b87bb048e3f2425a8ec5022a03140598d0c80770274005ccdf1c66011475a82551b86002c01580470086010474b8d29198a118429482890fdd002e00580451d6a09540b88ecf0076117423090d51d2d00ee00580451d6a09540b88ecf1b8600ec2fa86051d2e125c220403b82e23b3c6e1803b06fa1b8474b8133007e34a43e287bd0e36086c18e8826807705c47678dc319be38cc188815d038a072469483470076182410d875b0ec6042c3dd87c51d2e125c1278fbf1bda3b744dac0690c52414a3e2c529217505760368cdf1c6602bc1278499092e37b47628e9700d218a43e1803f1a1a086c0ae875a8dc301b43e287690f820df474b803f0dc21ef438d821b055a093c6f680690c523eb460d844e855b07140e482ac86fb125c1be898a8f8b01b47a98f850dc23a5c24b837d015e086c0e2803b1a511b8601f90bb0a5234a40e2815886fb01b424b80af04c20714156ce69063a34a20b8cdc3055a05c45db42ad99be38cc01580470086010474b8d29198a14a414487c482e30724236861d00da337c71980af049637b403486e51dc205c474b8495035d05c60b88529055a34a20b8c03f0bf21f1485d87b302160b84117415d9f8e0df4297844e808b002c0368cdf1c6605740158047008a010c0208e971b8634a46628529051205c414486e10f8b11e43f7417188ba1fba0aec00b19be38cc0ae81708dc33dfc767417180da02bc0e48e6919a201b47bf400b99be38cc6ad800b198a01043708d0d00be26d475a80710f8a3b3c248824f1e5202bc6f6852f033609841588e6906a208ac3b6874903ce05c23e2c7c50c3e33646f647c5936a3ad43e2852f1a5a435a3e2c9b51d6a01c46ad86e11a1a017c0058cc50082337c7198cd91bda0ac411787690eda3d4c3a48d2d015e066c6648e970f8a072c7848e6e99931ec466449b59ab61b84686800b198a33544da853300be010466f8e33056218a466e8ecf210a34f23e2c7c51a5134f6299844f1076118468acec51d2e182c3fd4cdd8c5211b47cd844e99ab356c2998d0d00be337c719845d19aa3b3c30e844f0f8e1dc466e906d1bd9337666a8ecf19b3092c5db4cd59ab6343424c8cd91d89325e3418ece8e8b1a0c71946e1801633146ad87450dc226d66f6824b049e3372370c45d0dc23ad42488c971d9d1b8603280b700d614cc314844f0f8e1dc437047459ab6002c662806b19be38cc3a28e6904c23b3c3b08eb50a9211b429989b88ec31a0c68a474580d60104057819b016e356c37586e91d9e3b8412786091bda01941a887450eda1d243b08646907714cc233844e8ec317942f3862f00523ad4096853302dd1d1682a822a806b)) (q (ReplayFast.packedGroup 6 0x343402b82c51c66021c3938f5321761cb469485630336002c63f8057010e1ca43ab87271f0a1bac734823f038e370c6ad87e903ce0b9410144d1828e3ad416284d11c653326026843c89a301f43b044c58c2a41fc22184c509a21bfc7da47618ec21a342438ec4828f002c63f84710c3a343402b8cc90e4a3f1c0338d5b00f2113c297873d0e4e00f431b86eb1cd208fc1b28dc31eda325401882af1a5206e42a88147025a002407781e50331051e3a181469993002c63f8087000200c40e18cc91b852ee62fc815c954702ec7ce4a058ca209fa162c2c519c51cee8188ec4858b00f431b8d0d001631fc162873b08ba11c48348eb48e77002c63f8057047a370c340c031010d0b16162823d1b850b1601e82c5001631fc31b85f900621c9c7c2821b0622091473487c301e703cc77044e9807a19ec2f485d90d7103ce01e867b0bd2176435f403d81e63b3c76e86831c662a8c0058c7f1dba016c274803d198a1cec68680f31d9e33446e185f90d023b1408b802d1dca2ee439387251f0a042c3f4821b0502281266cc02d00ae021a66ac133067205625dcc4e9001631fc01e8bb899a303cc7678edd0d06325e71986eb04a239a23c4c7251f8e019a3a2c5e30bae1afa275c61900a61102274c00b18fe03cc2428ece858713042c4403d81e63b3c0058c7f007a1174241847d1d8a3a5c0b8c04d02e100f60798ecf1dba1d140058c7f007a015c686805b1bda01541618788807b13ac0798ecf007a370c2fc84e91dba002c63f80890e4e1c947c2810b0fd2086c14086830d0238cc7628ee5023a2814551cded048a2eda502cedd01e63b3c30d845904620abc1c382fd082639a2275c00b037e31fa0b6c00b010e31fa01ec4e9001631fc01e8d0d00ae021c01e8d0d1dba03cc76784eb0e8900f65028d290096082c274803d1d6a10a40798ecf001631fc05b8077005204b45518ff903ca1b8466880890e4a042c3a38c970a5e061c0b68d5a99a3002c63f805900b6356c6f681871eb52a8e76e80f315463b3a502cedd01e63b3c5028d0d19a22a8e0898aa299a3002c63f804b007a3ad4214820b140a343403b80b7005204cc6ad805909d2021c3928747021604b40798ecf1ff2041c64b81e5055e14bc0b68459035637b4664c23f1cd1325e03b81071ebe0abc31e8cd0940b325c5028e32992f3b740798c96940b002c63f805709d2021c275c00b18fe015c0798ecf1dba1c94085823d1bda0aec22c44e9807a3ad40798ecf1dba002c63f80310066370c74b86191546121c274403d9dba03cc767861b001631fc01e84eb1fba00ac66444eb89d6138468681131d8900f6502802b009a012c0248e971b8634a40058c7f00ba00f481e90ac807b03cc7678edd1dca1a0c71985f70ede1d8c01e87e91cd20a0420982fd048a0abc668c4591bd928160058c7f1dba03cc767861b140a34342758fdd1dba03cc7678cc999922a8a502c00b18fe28147628cd1006200cc6e18e97099a2012668ccd1016e002c63f805d1dba03cc767861b037e019c0448d5b0e4a01cc08387391bda0b0c3a24cd1940a3b140058c7f00ba1f1c39780871993002c63f80310066370c74b8619099a110a502cedd01e634c23dfc2510f6a39a20f5c60b092613a2079c00b18fe03cc75a846f03d5139e1268e6883d73b740798eb50c42002c63f805d03d638cc2738e970c1628146f682b30f7e08bc762876f092640f42748bb9810e00b46624a0589ce3a5c76e80f31d6a18840058c7f00ba07ac1218dc3177200c45028ec49773182c24984e9198a38cc0058c7f1b8600c404387271f0a0a240ae82150c0609347708e69063a34a43fdc0511e1113a602687fa89cf3b740798eb50c42002c63f805d03d638cc5f48beb00663f7404384e709d2138439387251ea63e140858fc7056a113c6f682431b8618140ae90bb1f92164c28b84bf0f9a15ea528c2431b851fce7c48e968e67002c2408c7e856b188c82940f383d638cc76e80f30e360ad2079c1eb1c663b740058c7f1a1a03cc734873302161fcc1268dec8e6703cc734873f001631fc0f58e3300ae1c9439980870106294466280b3177232163708d2897732944662845d001631fc5dc8c1b88f63a5a5dcc73f0c16014412b843f1b8612cc14480c894a311740058c7f0dc234a40248a511d2e12043058bb894a3002c23d8c7e8e7f002c63f803104ae370a079c00b18fe07ac7198edd01e6331439f802b006200cc6e18e970c1a070c5288725000211742408bb98ff63b12528c00b18fe042c7e387f314a237b475a807d1f111cfe0798cc5001631fc0f58e331dba015c3dc87270e4a3e140858fc70fe637b43188a511d6a1cfc1218dc31e161f0c7704a5186fa3fb23f9c6230fe51f0e18f8c1a8e7f07ac7198edd091a0ad63428ec481e7002c63f81eb1c663b7415a8057005a02cc3dc87250e7a03cc27284eb0e7e1f0c76247b9801631fc3aac1c301051cfe0058c7f03d638cc02b8edd09d61cfc75a8d5b1efe06ac03e80831bda1c94311810b0fe51cfe27588a71d6907ae76e800b18fe209c3dc8cc5005a09741248e691bda188c0f5845d0eaa343405982bb045e1dac3b7873f207a03cc04184eb03563ad46ad88a780f63dfa3aac00b18fe1d5475a871b09023b123aac00b08de31fa0f5cedd049237b412e8e69001631fc3dc8cc5005a) (ReplayFast.packedGroup 6 0x2c63f8d0d00ae031c74b8033010e1c9c190819b02660b1410a8e690e4a042c7c281251bda3eb41158a330dd63ad41578e331d9e10a403d82cd06463e040914323809207643d78db4862f002c0e98e69024a37b46ad8351001631fc0d582c51a1a07bc4f142c5807a1c04772421587ee0852156c06f026605240058c7f1a1a015c0638e970066021c3928fc7024a37b40c7819300f614bc75a8629089d08560058c7f1cd206f420281491a1a015c0638e970066021c3948757055a08542dc8204855b39a40a4800b18fe343402b80c71d2e00cc0438725021604946f682fb1c6604a41588fa1062e3b3a10ac00b18fe39a40de84050292343402b80c71d2e00cc04387290eae08541ed81ff082a0bbc49980ed127d085610a800b18fe39a40a48d0d00ae031c74b8033010e1c9c7a9832121760b1415643218292002c63f8d0d00ae031c74b8033010e1c9408581251bda173430285f720da370c76782531c6504c61dc81310e290b160058c7f018e3a5c01981491a1a015c04387271ea641347708f8500de158c1c3899504360cfc6e142ad8ac615444d1818313ad085673481251bda34346ad837b03de0d440f3894e8293002c63f80c7183503ae11d8773052d031e0638cc501d63b3c0f58ec50e6605240dbc00b0d3231fa0a4c14901d63b3a0a4c7251f8e031c66281251bda343401e860b03d63b143999041058a3ad2075c0c7198a01bc028803d0dd61b947348ee1098a3b92063c0eb1d9e01bc0288149024a37b430f800b18fe34340598057007a110421e85d70bb212cc06387691fde08ba063c00b18fe00b40634149824a37b40058c7f01d63b3c30f8d0d08ba3364392810b00ae08bc157806f007a1bac73486e51dc241fc097c5e3214103ae686800b18fe00b40928ded01d63ad4314846f025e124c76284e31fb904be037800b18fe03ac75a846f0c163434059802d00a210fc2598cd90e4e031e39a80c681d7182c037805109121102037c1251bda002c63f8d0d00ae34a401782151cd206dc041872700de3d4c6ad80eb0b9a18a430f8eb51d9e01ec3f9802f08f61f12075cd0d001631fc02b81251bda34a401782151cd206dc041872502161c9c3a1906d1c6603ac767812f1d2e00f4315800b18fe06dc01781491dc21cec12982ad1b8505262958321029104be69481251bda002c63f802f1a1a08547348057036e020c392810b20da38cc0758ecf04a6370c305803d0c561c947e3832306e103ae10a8bb680df1c943a3810b0e4e08240318351025e174c11580eb00dd0c8e3938f85001631fc017803d063a3ecc10d8ecf0c0a18ac22b4317824a37b40058c7f1a1a015c117822b0c520d4475a8d5b091a229a166c2fd04a60a047e28dc2842b002c63f8d29005e085476782cd1c6604946f6848509be1c9c7c28d0d00ae1c94085861f04620d341c08be917d60c8c1288dc30bf2086c18b831102b6073c1d54323842a3b3c1668d1b1c650b360928ded001631fc0178d0d00ae3e843b7903d0372020a10ac6e1001631fc0178d0d00ae020c0928ded001631fc12b8dc3007a18ac0178d0d00ae1c9c3928f5302160974719906d042a17343148ee11d6a182480b800b18fe00bc01e87c51d2e0b162448fbe828f40f40434125828e3b3c09284e6842b180c19180830eba086a092c00b18fe34341628e3300ae0dac6e180310f721ca43ab81251ab606ac84e4125801631fc0de8079028e3b3c0058c7f058a38cc1b58dc30062343402b87b90e4e3e143e18ee10c120b3401e8637041a085418e8d290266191c2688cc5054e057414489310c0a04942498e9689a313440248e970ecb18145d7444b8b6a07d21b5c14704863b3a166c1471d9e34341628e33007a18dc0cd82cd1ab60dac74b824d1cd229440058c7f0c16015c0188215063a1ee4694872500a23f1c220845d0912124c75a8ec50a66138c225436b828e3b3c0058c7f1a1a015c1b58ee109ce002c63f80330f721c9c7c287c314a10dae0a38ecf0eca002c63f80331a1a015c0cd803d0c6e051c767873b010a1ca43ab87271f0a090c6e1836b1f891cee304901686d70b1471982cd1ab6066c68681e705ca07fa166c19b028e3b3c0058c7f1a1a0b14719803d0c6e015c03c824d1cd20dac7b68243055e0b341648dc30062020c39387291f0a1e1c3e18ee1042a0c4418e8d29026610241738289198a07641e386a1061d134602484270052034c2214215801631fc018805701061c9c7c287c31dc218243928fc7043608542e6860505123a5c66281eb06e33b14323800b18fe015c22e848920623ad21b5c1471d9e066c686803d0c6e0dac528800b18fe015c01880830e4e1c947c28fc7043617342fa86051d2e191c244849308ba1cec75a436b86d60dc401e863709a20f1c16490aa8ecb181452844d1877e05d40a38ecf049a39a403c800b18fe34341628e33041a015c2688e97084e182c1218dc3063a34a402881d90052428c22144d1801631fc1268e69033600cc04187271f0a090c6e1831d0c0a34a40ae81d91989051e0058c7f058a38cc686803d0c6e015c0a38eb500fa41e42688e970066021c39387251ea63e143a38f5f0a5e1cb48268d291dc233443b2812d0266356c0d690388ecb17dc3b28dc317722ebc0248cc499a3134474b85f7007a18dc0a38eb500fa41e40058c7f0066)))) (q (q (q (ReplayFast.packedGroup 6 0x4b466241459fc20572096ce9701e63ad40058c7f00661174022806f007a02dc24e816d02261c9439c8107059e37b2092ce9701e63ad40058c7f0066019c22e804500de090c12b816d1bda39a439287290c52042c7e3875700c608bc118844f1ab60abc1a6852f03fe07940de909a81e7002c63f803300ce1174022803d0c5601bc2148077091a05b47af8ec50e4e1c942978f531f0a042c3a3904d1dc203cc6e182571cd21ed40928d5b025a331429b81a11a5104b603382431bda082c0058c7f00660114037804b016e00a409981871a5204343e282af0b9a08ba092c06704ae39a41218ded0416002c63f8033083e011403785d106a23c647e4816f1a5212d4096804f20163312079c00b18fe00cc22e904d1dc2019c322806f0c0a11d410d87c5198a0c4469480b70d7e01242f8869f005216cc0998546808b00f4033862b00de002c63f805500b2016c02e88271ab637b475a8583059e090c7ac8149091a12246e18f5f05723b140c180b70089019e0058c7f1d9e03cc6e1806700b637b411f8bb680cf03cc6e18ecf192e019c75a8ecf028a34a40d7803d0c6a01bc03b90790292002c63f8487024905160798dc31d9e051473486e71dc2068619f86bc828b3b3c0798dc304a238cc0338eb5007a18d4037807720f2002c63f8145207a1d8474b8033010d051676780f31b8608fc6f6861f067205140338eb50ede116411882af069a0eac01e86350cf63b9438085e90ca2103c1e38147826a0c3a0a2cecf00ce3ad401e863500de01dc83c8f5f01e6370c0058c7f0336051474b803301121c9c7a9904d1dc2185c19f86eb0d7e39a4772869f038e1bfc2a341459d9e2edc03780f31b8601dc76782510ec238ca033c00b18fe019c0158033005e00b474b8d29198a03cc6e18619028e0ce40a2414781e6370c30c8ecf1cd21b9c770833f028b20140728226816301d40d04067801631fc767847102da1c947e3861d00ce01bc767861d001631fc23880f31b8605b43928fc7089e14bc6ad810b016237b47d6834d08b20abc0ff81e50e4e1d0c3948757028e05147348251035638ca092c1251d2d07fe0399063033106ae17181fe828b042c6f68fad069a01bc039800b1d9e03cc6e183810dce09ac7708617028a06640f2838b03fd05160378073003e004409681330e7234a417b822706220512058c06f00e603cc6e1800b18fe3b3c238816d0e4a042c30e8fc7089e051c395879b0e521d5c3938735007a0684167823d047e38cc73480b1003e061408640b181e6370c0058c7f1d9e11c43738ee10c2e0d340378073088a082c2048397062202c4662804b016e041c0868f8b0052044c0bd849f10cd02c620481ff03ca043400780b11a32089a0a3c52f01e6370c0058c7f028e06ac6ad8255047e155212ac0f31b86002c3df8ded04d63eb41a68c95190906ae0058c7f0356058c7348fad047e37b20a3c06f00ea01cc6f68d5b02c63eb2079cecf00de03a401e8673001631fc5f48beb042600c41478eb500ba11c407980751bda099c16e8255028e022212ac5f900621c9c3928f8502161fa410d845907a209c415b414780de01cc12a8d5a81e7002c63f8ecf051e3ad4238805d00620b1466282cd01e637b47f0814681e7002c63f805d08e20b34719806f007a18dc16782451cd242fc0058c7f0bf200c43938f8504361f0c18880f2859b00c47f08bb8858b002c1098ecf00de00f405b8c8b1c66099c1678107022606ba147c21300de00f4005863500ee3d7c1478cc5016e322c136826703420b3c15c8363021a16d40f942b983420b3c0c6810c851f3b3c01e863500de01dc83c800b18fe00c4109828f05ba2ee413682670ec6068481e8365010e01646ad428f807a18d4037807720f2002c63f80311c660a3c3b1903d00021ed473482451bda016c043428f807a01bc719863500ee41e40058c7f0062051c6f682451cd21f0c770806f007a0b1c31a84e8828f3b3c0058c7f00621fa4142828f0bf2086c01e806f01d219cc5f48beb00b60adc0a3876e856f187c02d845904620c041f582ad857e1e043984215837e08120a4c0771ac904c629f904c824b00bc85b8fdf0e59031e025812a80df002c63f80c71d2e00cc0a48d0d00ae021c3938f53026201bc09283212176071c6ad81e703361ca43ab8563040104960988149001631fc6868057018e3a5c01980870e4a042c0928ded042a41b41188e33069a0ab476785f7056e346c1d542b7826205240058c7f1a1a015c0638e970066021c3938f8500de0c4419c8d16855b04946f6800b18fe343402b8149018e3a5c01980870e4a042c10a906d1c6609740984215826205240058c7f1a1a015c0638e970066021c3938f851ea601bc0928ded0b9a18a430f8fc91d6a3b3c25982571b863f14140825d1c66057466280490eca007c00c80e71f0204a2098c149001631fc6868057018e3a5c01980870e4a042c3938f851ea6107c0378141024a37b41048be917d639a410a82c5055a0d341bd8377061208c47d6822b06d6056c17f83030b9a187c75a82af05620adc15c90bb1d9e10a403d8e33059a0564191804f0a3e33146e180b304360c6c09842ad858a0c5c1b882ad03ea16dc1564371862e39a40cd836b0292002c63f8d0d00ae031c74b8033010e1ca43ab87271ea60c8485d8563071608121b5c06f0292) (ReplayFast.packedGroup 6 0x105212ac3f70829094e12a82b906fa094c51e836309d32e542b18b9086c72e441f088d711a612ac2a88b9303020d8a26fc4a9171d122e06b848a89af08741a0448b819a00a223ac2f7043a098a1bac0cd1e010dc626d84d7069f1844220432d8f3e204a129c37d057209541f082530772166c156883710720784274848b028226dc1e586b5065a266c180838306c60ca40ad81810f1626e43c986c90fc50cb612a82b906fa094c1dc82ad07c2166c41b883909163c14156432b9e2e1bd2129c3e103f60fa40eb8371069e294c4dd81e303ba162c5e2814102a605440a58bbd0dde0f3c5b086b70dea2024407878f065a0e0c5bd82f706ea08ec195826f04a50dd61f082ff06ea0a72196c3cf0dea2054390880f0f1e0d94196840b05fe0c0410982dd16f60a8c1bac3c31fee05fc11c837486fb09541c0837d08ea07ec26f834f14a60f840f181dd177a162c5e2814102a62d84295c3010d6e0d9226fc47509be0ee415644df86fa137c18084e987c20ee42cd81e102a6262a26fc3a709bd139e32d84e388161df437b44df87720e044c589b70d6a26f44c583e11de2166c0f089b3136e05042c9836489a31bdc262c17b097512d625484ba88eb0ae423a8b910d5e2e5a23ac2b904aa28f423a83a7169512ae2cd848a893f196c25d447585722e441be8301057211d45cb448b9eca078402480d1029600a223ac475070216541b2447582820f840ee80db134d115e180836587a60d921cbc3ed0b5205a436481e906ba1e5c3a6437d857209541cb837d14790e5e1cb82ad0742266a1dcc3e1077110661e7865b12f50e5e1f082b904aa0ee41cb4417822640621dcc59b02b90e5e1cb8a3d03f6294a1cbc39707422dea1cbc1fb06fb0e845b9437191ae07ec480436b8b5603b40f442b986ae0ae21b2c3290f1e203c37a4363812a074a1abc3d907ee3d721aac0db03b90d3e06d89ba867f16b42e24323895213ba190c7a309b502d62ed80b486371abc3588b5c8573095415c82f912750ae612a82b9062f294c167c563149d0ae61ec823c856f1bc43578a4e84ab066c0fb81f907c20ae412a82b6859b16543ed42b7856e166c5ca425584aa0b162b58bbc857307dc4d382f503f226ec1f081f7047a269a15bc3e102ba269c156c95303ee24ea147c5b11e1906de1ff81b6850f18e4229425585f208f2129c213054509467a28328847b0fdc3868418842b165435786f484070fdc20b41ff85e60fcc20c41c38b36255a0dcc301047506de07f901c835f08a416941ab8f0a1f5a0d0c639011905ee3d3881282db12c42c4416790221f3425f415d81b6078a0a2c2a3024b09dc33340f38c1e1aec05ac5e90ccd022611982d080df166c7a7406780f61152022c6090c163a5201ec057010500ae0ed8588801700f4037806701e6052475a800b0c5237b4124824d1c6602240ae400b835e06ac0b6802b007a01bc07981491d6a011403380e9001631fc5f48beb02f6356c0928e33028a05741268ded208a081c21087270e4a3e140858fc71f8a3eb47f5844f050e0a0c1ab835502ce1cc438a84ab01690576037800b18fe01140d5802b035e05b46ad81251c66051466280b7042600f4131807502b9049601e806f01e6052475a8067049209740928ded1cd21c9408587ea82f706bc0b6802b007a01bc07981491d6a011403380e90ce62fa45f58073036e1c9c3928f8502163f1410d808907a238cc124825d191637b47348cc51f5a08bc1898285069e0ab2044c03d00de03cc0a48eb5036e1c9408581a10e4e3e140448d29026601cc0d781ab02da084c015804500ce002c63f82dd028a331405b8049021a06e474b8765038e05ec05882628373012486a41b7835606da092c1ab0056019c12e81251cd106be079803d00ce18ac2fa86468113002c63f81b9007a01bc07981491d6a019c0d5802b008a18ac0058c7f01121c9408581a10cf6176432341ab807a01bc07981491d6a019c315848a82db370c01e80f300ce18347df402b807a01bc07981491d6a019c0058c7f005600c4019802f005a1cfc6e18e971a523314734820b0486109c05b837d1bda201c6ad812d80e63bf2079c45d008a03cc0b6806708ba002c63f873f217e39a2079c06701e6122475a806f001631fc392810b025a00c4017802d0e7e370c6948cc51cd2090c05b8ded0fd6356c03981331f1504b603380f309123ad4392810b03421ca43ab8fc709263b1422e804500de002c63f812d1cd209346f686291f5a20ec227834d1ab614bc03981ff192a079469481b90b7a08020d0c04500de00f415782cf1bda05be314822e825b002c63f806701e6070c2498ec5025a38cc39487570e4a3f1c08584891d6a1174022803d0c5601bc33d85e902de370c1218ded0c521fac7d6844f1ab60d3429781ff03ca10242de820282df019c3938f850c8a1f0c35c8ee0825b1ca43ab87250216019c07984931d8a122475a800b18fe092412e8ded1cd23eb42de838b042903ce033864508ba00f4315806f001631fc74b803301e638cc163825d04a639a46e186050cf617a409287271f0a1f0c10d854b1dc10496022800b18fe1ed404440f3801631fc74b803308ba01bc0798eb5024a01d40398ded1ab618a43c4812c82bb0b3c058810d07fa4012096c45d008a05b2092c00b18fe011422e8e97006604946e18605028a)) (q (ReplayFast.packedGroup 6 0x21660068f768fd701cc0864783807e18147e2473d89261e0a388c4e10fd5174e0fc81f711d90826319867a810f117404341658fda3f12077c2090e7a042c117822b01de174c0b28710907701d408648379112237c0fd8914904f1de43d6476780b61d9c15a48078c5a1c2a3f9c7f305c60b844b347f392c20b944bc47eb8c423f72064cfb901911efe3258fe88f0718443c147a7844a0a8a3c1c4cb087d1d763ae80828bfb02cc064451f8c5640b20cfc059033e415a253c233074209aa1dbc64f0b11062e0c3818b00510eb62c7854a831b0fec2da818d03e50b66252849d0c5e3d7a156c5b502fa07ca14cc3fb031207ba14ac5870b0a151a129c299075a0a5211ec1fb10b1001e00383b70bfa07dc11e82ad0a3e292c06e8a55094e0b6480d83df04a627f41e683e91e421e0a28fc7a7076e17f40fb8007149e147c52647a7800e094c1db85fd03ee197c4fe451f876e08f400384a705b217f40fb825313fa0fa425483cd05ca13d452a897b0d5e288c28f83df0186406a3c4c6ef0fe51dce048873385e204a22fec23d000e2e442b58a3c8aab3e7c55185888a3f165c0b38554894f07e40fd8a3c85b32e540fb8a52800f08f41db8253000e13a40fd89bb094e0fa416c44df8f56102a16cc6ab15d60f3417284df0186037406a8bb30cbe0b645b083df02a62f142aa8811102a1de439082990816084c1c0834106060e2c5bd42d995d62ecc355831105b22f1432f82e5079a155440888150ef21c841ad840b164a0e041c18b7b014e0bc4119826289bf0d8c35e44a789d207ec4dd8aeb07d2137c2538f2d1789137e5e28aeb01ba2ecc32f80c305ca0f342cb866d0dee204440a87790e420d6c14c840b164a084c1c084df16c20c7c1788e3089bf054c1a3435b879a0b7c1ad44a786c62d821b8c60f20e219a216cc617044d0b5616c83c305a90d8e1ef873286b709c414b4007847a0edc0eb82530b361e2c0038ad716960f444d38b970dde3cbc5c886b709be2e4c2d485170a3e0d6c5c68371094e1e7c409836286b72e5c5a58b910d6e0f442aa835b1025147e3778509171a2e3c2aa84a90659137e5cb8b4b17221adc3778ad707a2075c81784f10a122e3c5c686f50b5612a432e881110261e7c3e6851f09750d6e5cb8b910dde075c2d4851709be1e7a18dc5170f4106be119837a800f3ffc3df8509076e13c41f4878b0b360d6c0cd81d704a61e9c33687170d7a1dcc3c48007014e06bc18d8e671c9231242fe803300021c9c7a9865b1f91001e36a80068f131af43368f330f122efc2a88bc28f130c6c73387890aa21e0c57347738f161424204877320360ef41dd87e706f21faa3f9c32d0ded1fae1c88b5f0aa22d723f4c0290bda12c21bcc6d506f11f9e1c8838b16891dce08e86bd0cda1ba471883910ee51f162d7859b0b891efe2cd85af0a1e1ee638e85c486e3166c06e83711ff91ed628f87a08f4f075408d81de8f3b06040e9479b8c1a089a003c1830a92074c003837a86e305441b8479788021c221adc3a706b51e2e2cd8f1a8f132ba432f8bb08ee72b1432f8b5886b70e8411e83b704a61dcc1f486c306b63c7c4c589691e5626f21adc6c307d2166c1c081d7203213c4284866d035e1e0c5678ac515c62b9418086b10cb6165c2548fc106ca20440a087cd03be030c25f41af8d862d8c5768b7d176a2eec17283010cbe102c3d487ad0f261c7c2d786930ce619d459382f108023e7c5f286c504760d6c13781ae8f070b9432e840b0f563bdc18d86f28f03030c0a08ffc8eef03740ef477395ae2d2c5b9830107da2e5c32e86ef07aa166c1c081d70d623f04404880f102208ec3c7871f04de09c4141832920322c540a084f103be078434983bb0ce61dcc4d342db85ae091416d477385e2044c16b47658d6219842aa897b1012203c11d878f05051d862c887da8e9f052c28d813e847b08f4395873e8e9b0f6c3a1c3f31e8d1cfe4dd8563136d1cee3368ee2847b095411e473984e203b415f437983060de212ac3db07520bec12a47358ce6361a399c15303b91cb607681ab857e06ac277423d84a60edc11e81f90e591cc62cb86f681d709c4075472d858a1cae2cd870d0b5e171238ac1370dc31a8c28e423d862e27f452a823d12750ade3528146847b19741ea806f01860f6c3018a4b0b2e0adc40887790bee2844179823c8d7f19cc20e469f8e1a1e7234cc23b0ee60a4a30cc74f0f050ede1db8a970c321a641d18a828d330edc54b8619073a0edc54b8253154e18641c08a730cba0f5454783010d621bcc407878f065206d41d489e68c330edc54b861904aa0edc1ed8a968ca31ac47e04619876e2a5c17d89528c0703747a845f9818617de13882e1052d155633085970df114fe2cb87e68a6f0f3429b87ab08160ed41d9829706521e3c3bb45378eea1e342aa43b78a7e14da141c3b705060c9a2e8c40b07660ca22a5c4a9097d14fe2cd854b0336094c53983cd154e0b9432e8aa1042a14fc1c88f1c8a7f094c29f8a728b07029c0e6454b8a962a9a2aac297076e0ca22a5c9e703fa2a941298a73079a0e54172865d0a7e1bdc2ca8aa08a7f0f344078811102a1e3c3bc872108160ed41d982970186406c7fe83df02822a0c358832884a7094c4a983b904a614de5528563154111361f8844c86fb1ac422b436387a61adc37a42b9873a) (ReplayFast.packedGroup 6 0x2ea22acca45148615645d24a458aca15345224a6b94d6299c2ac8bda94d715942a68a6a9563155c2b18ab089ab167426a4fb984163ee27e4c2710df13efe06c8028806b0c1401a4fbb94a2100c6d581f296c701245b14fb9841a098a7dac3fd0e153ece308843a86170ff4367830a9f5715bc2ab856314c50a76181829c9f4f155c2b18ba49f4b05f42a24fa1879a0f3c45a4f9b87be292e3d78a4b078d3e2e2b1856d136d3e262f185d70d7134fe10582111a7d3dee2b78f718ac627b27b0c563156915ee06e857a9a7f17c42ef8d3e90c707e44314f5d87be17a45418aa69eb715bc7ad4a7394e6159c53b4bc38ac62aa24a8cbc303f207f44a84f5b8ac6290a5e1c92f03f624e21a2c3450d3a185e30b8bc29eaf0e2c49b4f4b871a2662547c017151d337e27f8cde8e67029c3994f4785f23d5a7a2c27105791c66180871882c71af43d28e3a82c3058c0b04f3f8c0e3d2279dc6790dad3cd63d28e709cdf190400347a58f4a39bc5b847a58d621e92797c09503020732795c39d07460c3a0c8c07303212e4e02982270c2613520b1c1631725345610f8d149e4703840a881dc9d9f0da41d5413986de04e2359c6b31d9e2d5278ec1c903e53c66007800d02090dfe1088025003606441bf426584ca098c05686468f2f16cc3cb413982721a96352830e9e271adc0a083649e0b16740a88f049e130f3c1c182cd0efb1df47e747a58d5e2dba142c3d1050a0c7c18987a48de719743794ecf880a3b3a194c3cb06511a4632e897a8c3f187c31186909e0b038c0ef4efd879e1bda772cc3308da30ba38cc27107a21c62406c3db10191bce35886f29dc33bdc37983198eea1c6418c82929dbb19741ea8ef71dba15e437b4edd84e20f5437787750e320c4c64240f39d8e03cc7654b5d96ba2f4c32f8afe96bb196c5ae4ecf8d660e545164ec58546192c30986669d6b007c00c81069d2f02040e74e6f8d6a2f720dcc3eb037139a61108665054d2d1e353851b061d0dde1bb8b4716a90dde1c8838716ed0c2e1858376864f0c041934e3385d208cc1fc8f42861b0c341e34ded8d6e16540a1836485730fc415c4dc387a61cc26dec20b041a09926dcc3f51e7d338e22e85128d670e441c98a468d5b0ff467145d58d5a1acc2ea4b4787162d1a6d3c23301120b541e28da69b6f0b1c17e4a05878e0b2e1658a049b673ebc7fa8eed04111e963d288150de536c630682a69a53182435d435d8d8a0d72527c677149d346e55b8d1b01cd0a5e1e68296956f005c00680e694a734a455b42c594a615c41624a5394ca159c5294dafa06602ba694cbb71a512ade5db8b7682c7058c0af8ab6900717a42f086d68f331e64401463b8f2e1c142d9863b0dad369e37d8da69b5b409c3794da98b661c2a650cdf71ade0a446504da785920dda6d2c5e10cd1368e0c4818500512f662018c1a968b16dc54b4a05817a28123f2c56b17b110de1ef859d19961f9421b8b449b3f1abc37c4b45968a288a6cbc90d121e00a26cac8090429185e1a086170689363e03d81949b1b06345bb46f987aa0a5c81386f8844705541114d8980e6063a6c2c6750aed360e1fa81f49ad70e5443b4d698b6e3cda403c62b100d359e13982e90549358e2d9870f0f2d35860f9807303e9356e1ee815701c2077269fc6b9068534f61e282a29a6301040574d2d8a3a16221dbc51d076d34a61c68a469a3700440ca4d1985ea3bd268bc3ff1e49345607082a2976316dc2018bb09a1b16dc7d78ff503e607d433986c502b603a47894ce5879e1bd2671c6d50e150d1e33c8f9e8447088c1a34c49880616dc6244cdf8c821a5a66ec18108a2152266cc57f0b0e1372668c211149533162c58f1a992f09dc1e34c8b82f236ba642c65d04e20a4a5c4c3051e49040e0818b8898ff1c3c7fa4c4986c6306e0fa80b7152d135e0a984d697d716dc7864be983ea02f454b4bc38d720d125dfc14f02ae00a25dbc395071628e25dac3e707d229fa5d8c7ff00ea40225d7c5d7211d2e561e382770cf508b6085822c814b0f141df80a484d308d404c8268972729a40b489f097230f141df8342971304040144b63829a00a20b0ca391712058454a4b5f916222cc2f94b5d8cba2bca525c30500511b4e3698a4a96b316741ef87e503c21f8421b8b45829e00a2574c1e115d2078a052c7af014a0f1a58ac3e907ca2a52562c3e715892ba602480e695c7078c0f0804920192b161f28b12865f0f1c19782a2954f0c1c1e34aa58bb6175c36b4a5587ba2952550c0790ffd2a5e0f981f500e6041a547c01f03292a0e05e827e94ab0a9419783c694a316dc201870a949f19e42f94a4b8d9e17ca519c77906b51cc632d873094470f7c0f047e988561fa2141c3d1050510de007843686f30ff41bc477381fa1dca1d6c4f30759091e23582468fdf00fc3f740f5827203d24f3c06120d908de174823682df01a40b740458c0e01124f1c47b20f505761f0815c93770fd480e497b879e25ea4dccf171f81234e36f8e6e8763184c1d846158c2a234a029c0531f4926ce1fa82ac846f100433c82371e85266e11c806b04cd12ae1f084aa92f3036c1b149538e1e3eba49dc2e31f9d02261fc808891af0f3c10a457b8b3a078a1d8c04b0542089a1d7c3b1075e15ea22cc05b08b1234e0288442911300fc30290ba90cf15c42b7855f1781))) (q (q (ReplayFast.packedGroup 6 0x544ab857d031e1c2a00ac3f7089a009c00a8ef502b10cc6335860307b6104c21685eb004e17bc01183f5210622042db8a51214a09fc7d88823078e0da48458331061d19ae2268413002a19ac6b485b7214a16744119011211519ae22685e5103913ce0be8d69113513562168a510b6e21da226c255082617940be83a90e9a0fdc84182dd0a223d4466580c310aa1644414882d208a3f8c7e4442b85f6109e1fb90828827104c2f585dd0856109c26a442987b61132209c5e502fa104c27986e70bd61774335886f082610b421484271d423b047408ebd08c620e417d88ca8dcf40c4209c85d0bd6177433588ad085a17bc43788711d823af420986b91d85104e3738e590826232e3418e1c90bb22b42f2817d084e10a424e8259000617ac2ee866b085a005401180ad0156097c0738cbd10ba22fe14882891c3921c62f585dd0cd621c242ec56f10b922b62f288ac90470054011811301cd1796216841c89fb20b4076882289ef0fd401385ef04e61792279c4f3121213f447d44f389e613dc47b48b981fe4102456d00b02f921c6763886f915a22e432f891289ab19a426a48498752420a40ec89b02f9179679583c68ba70bac7eb442d885a40240be881d0ba607ec47245d3a01205f4216881d03f20f6c2f285d310dd17962f585e50e8619ea40ed00902fa158c44646c19092174e804856302f910b62db88710ba640242f585e5085a19ec4408510885b10b420190090852109c24e849b015a097c13080ab21064124387881d072a397a2e9d00902fa174c805850d19c623dc2f585dd084e1b0448286671fc223f22e9cce3000e16dc438442d89e240240be8429084e127405588b2831f40240be8429004e007421685d30a8a1b540c7488181fe4292432c3cf0e6108f6440823d10c922060fe8880916713ec421489b904607e440e488791ba07ec4434895913607ec47948779e1a419a438c59d1e6d213e1fb83c68ba715bc2ab887082fb213c49685d3033605f447682050eae1ca448f8015004e008c00e83db0af6365c48785eb0bba10a421386c10d5e1544493866720a616cc6938e951d663cdc21881db1202330c0548c7d00ba3fc2360c5dd0bde1ae20b3c4f50952059a2e9c8770ad6247a0bec8bf0d82232c202890f0bba17bc0be88950ba61ae443b81530e1e34aa0bec92d1ad2162c45f85b7080607cc48f8551124e05f40c68d6b119e0f9442788b3065522fe837892c91671b0446583df0af60b742f585e50bba17bc33382e505c62d7c45f80db0e451b064968311121e17ac2ee8027003a00542f78023109e247c36086b7188a056483b87770cde365c4598d26988b24b448f86b70b2a0c44202890f07220d941808fa5119d11f623e8fd3188941de013801507c241da502c30f140941de06d907182b207722a5c4f50a9541be357891ea0db17ac2ee842b084e167406e84dd02ba19a2835c2fb20d5243e48781b510ed41a633d8a50a0cf17942f78fd58dae0ab620182ac9f4b23b449685dd0bde232c35d83910d620e8448cc70f1ce11dde2ce877688fb3f54238847d1c7d243e0a08ce31202243c05683a903a9243e6718901084e247c7d2889503ae10a4476884f125a02a43778595079e12742788507121e414c48c87310b5612a440888130f3e1f3429284ba86570f3c1954f1787a63c5c1664fa5923e10a421690670b6a3e92833c551124d22ce49686611165412680488ed11cb158c472503f8a16191a7f0c65b1fc140d673386eb1d9922b632d865d1159338e22e85e50bba191c81a8ce3207e419a671cce30ada15c443b4ce3a092029c671444b87ea112a671cce3206941967088d73052232927ebc3f31fad40d6214903520ca118423c84731d3d419e213906708c211b474850678852109c73e84791d614196214842720ca39d423f8e72a0cb11b42338e7ea0c70a2c3c147ed85161fb282ec57d03c1018e31180629b4f0ff46d35049884e10a4824903520b311bc242847b1ce9415e2d98588a0ab11842368c50a0a7243c32d892ca09317742f2845d0852414c2309048a0a717742f2845d084e10a4626846d0c8e3142826c47918bd412623c864718bd411642a865d105141061ff81f4a013166c804503f885610b42df90378b82162281ac45d206317942ee8646a02f1c7c347501585ee0874153500b89f6140448450098b5e3cda7f9c3d50cba164437b4cd58c1e401a5b9c5ff1fe5245648a889101da22f25a5c04f19a91f9e3f38b73070e2d2a3f6c62913ce1fb43c14ff385163f12792c65f0cba271a31bc62b0c6e099a199c333028d2e561dc8f328ed716c41fa81f28e6f0f747928b948bfb279c2fe87370ed5136606e84d89fe300b40424fef8c421c4a7f6c31f1d0930260d48c089fd316642e24fe7985a11846174fe19d86149c7404ecb80063b2c18f8e5e8837047c20d4f4d807e1f0c7a6843893730f2c172865d13713f7e1ff85b7214a07cc0b981029fbb0e0c2054fdb8c5e114a111c3a704451d96018800281df0f543b2405f80be03ba3c4c3cf0f1105ae039816a910307e4440486383fa215a0a6c1fb10c500d60a6803484fb09f432a4fd5987e118c6204fd39c861194727434387820eec1a14cbb803e004407342a584160a925edc3d71fe12e965df81e0854b083c15240358a3600d2522c28b051232ea2c6c5910b1a) (ReplayFast.packedGroup 6 0x2ce3d78844806f02cc01b4845841e082c06d8f36907b0534431483190fe053447445d1906222d42e8865b1146180c455483192221974415860311dd20ae49481fb112d209643e81fb1179174643d81fb1161103633090290a7d0f8e2cd8013004207844938ffc858f10046b44251901e20543c787210ba108461c883cf12f63f041d982508407080c1638833081a0842163c20307020b741f183e507ce0fa4418882b103e429483085b7058e0da47cf43e390a20f3c20587ab1dee21441e78731107a3bc4412865d1dfa1654422420385ba080c4848d3f10660f8c41788511f361a442cb8d8b10492426428820310660b742f685df0026083c00d802107760f84334882505fa1974411882f121220c41f2897a921320bc4198851124225ec2038909149e399a101c20308220842101cf9d07ae080a7cec8510bda177c17a8669104a19742ef85f10d76293c771439787be0e5a7cdc851105e293c79ec39106553cde1f082aa9acf08846b34225844a20b2795c62f1e2301ec7af4edda0ba07ca72fd04b04d513ce2798fe5169536f605d84c31f3921de0f881ef0afa21da098c03308f604c2653c011001a065245fc8bf194d21c62db88709b5311bc82a491385c2244a5a5c05b0569131e0e38b4a814b0f0c052412d898e04b26bac48f1ae934361f58d0c86330f4418c428585220a12077c6ef01dd346e1708edc8d03332c340463b880218ea642ca8f1a3520e61ef883886ff08341bf46f387a21bca348c2e50d21244e1ea8c84915f16dc7dd48ad8b66226c38348a18e1e3dba44fd005115a4292426c84d1065032606482dd0549213e053812a8423083c108884e8e670e844184397874e34fa013c3e1004d03265ac889d01920b745ac88a3041a082c48988a11b5221ec0fd81f7104a22c442d80a70b361e2c133889f060236d4399902f01d20e5c4574db58bce177c81f4da985ba2d645b18bbc9227244c43d8b631049244e5ac88a303ee209442d83a1122503265ac8409114500de01b80c91f89368e2f385df041a082c2d880a704ce40fc2e14d978cea38da657c5e70bbe36f46578fb8923f17b42f3891e9b173bc441e4d6b87060c04194492d838e24b26b4c5af0e1134ae076867509ea340a3d7c5ed0bbe3bc433343e387c61eba671c6750355334628483209987165435782e3065532f62f685e7036e41a2468c8d1114132be0558646991721e40fe8928909b20640fe884c988b0c046f64b63841a083c1ff8b6298071274130849a9803179c2ef820d0026006c10580af1783191c1334bbf88061eba5dec83305ca209244ecbbd113a0b9445d4bbd85c20b8c4514b5987ee2d625d2c911116a196c45549118cba197c48848d18cba2342466c8cd05220a346be48cd99320a2c65548c5919a1ac44624b6381fe0b425afcd8b1bee0a246574b5987b61eba563c9290cba22c2527c8510d6220ba525c1b5037e070460149bb836a06fc0d48c00852f204440a87790e420a5c1da840a925b16c400d80211a2207cc1ff8106924f0f8407348858e622212190c59906410a962f685df1de20f8433382a4924308341089050923f220433d8fae916719d44594913814e3ee2487c505203d24262ef8013041e006c0108823200d241643086b110f1240632e8878919b233435a8920918b1abc4624655877e1952191c4f5064523f6050821f04c523ee08190a48be73c944b5865b12e90b5e16b85f305a123de82a8c4c91e705a41c386c907da3c42467c017001a233a3a0c6ef0b2a1d02476c3ff01fe07ba472c3ff053d237616f8fce919f16c436980fb03e1232e1f982ef1de922ce0768d0a915b03dc00a476b87b6166c80d876b03c1226e36886cd0bd51dae3b5888d137522562d7870d07ee1c1a3f0c5b10fc11c0e2d98702853f16c480e801503e50596018805b02ca08c214dc29b053e0f1a3aac0570ea9025e05180970051223605b80490029221e0fa88778776078a016c057005a020a438c4031e7921be2cc85090b8d2176089900c90ab0a7436b412d8c9a02ec2584015802a04b2421c0151fbd20e600a8ba4905b00546684829802a292a411c0151f35207600a8b628f7f00545df46e7802a368a369c01519151b0600a8a4e886f005421b4681802a2d62081c0150205029600a80a48cd7005436945f3802a1efa255c0150955062e00a818a89170054245416b802a05aa2f7c0151fed17ae00a85f28053005401445e588423fba2eecf770bc212c227ec047087913de27b865d0cb62b1a27bcb670cbe2b32279c05b0d01135623d8006889b09cc1fc83c6885b0fdc6d44413878a0efc1a04331802a033c7df423d802a03546da40238ab2008a0becbc10aa22ef2082c0150616293a011cba71756154c5234015a01208f400a85eb0bba17bc0be81fb0d8241b4011888d110e225438786670d720412011c4d5004508f600a9048820b1abc32d8ee281cb16d445c4023802a40240be823d085a3ebc00a870e803b095c1534015802a007417c83d907ee10541d48015003a17ac2ee80db0c0641dc3339014803b0cc400a85e502fa10b400e80231166210c0828fa9105a13f433a8d030a2216740728f4e866300541ec801d0046429408384f71f29063e1ec8742804f036c1514015889a179400a80270b3a13ca013c0150bca1444209401585f60cc4226842d07ee)) (q (ReplayFast.packedGroup 6 0x3bc410688a912063ccc46182e50d621974379839104220a5c0a080c3096d13462cc87b90b8512ae1f08f6501a2078407084aa897b12f43d784d10ace248a25ec4bd03ca108400344d1883e108c26844bd8e661efc25e859312451efe39987bf0842240c14f88b70cbe0b943e587f719bd0a7e2cd83e11eca03440f080e108060a7a25ec421120613fc20f8423097612f432f80c31eca22da399c421083e108c32d8597079e1cc440887cd0e6612ea3dfc421083e108c44184ff09a222623d7c4210e6713fc27a88f88e3b0b8c1e7857589ea1cca210c5750a16108438e888b0aa21fa4447476b85c61cce33a8d868e3b15d435fc50b203d13461e7859709a1167e2cd83e11eca17440f044d18cb613422bac4211042211c2b5855110360ab442544218d7e15d421085af0da5127e2cc9018884310842858ffe8843167c210884109ea20fa210c1d7084a108c24f88db120e108442387410fa9167e2d5872b11c1127e37781d7083e109421185970f421f2424f45758d7e0f3c20f84230e3a167c2ba85ab0da6241c398865b10221f3425d84f11ec51c7635f83cf03ae16bc369871d084a108c48585970cb61e2238ec6ef084a108c2ca86e78f423652369c5991ecd1afe2d786d289db1b542a444218842108c35f84ec8da7214c360c59b0a16170a35dc4c1218a3e3a340c38b071a0e1c5104127847a049c060466f948a22fa335c14b0479189603484610c4a417c44445f185d202222f6c5b1054a07ca2f5c4cb1f65179e20082ed1e85004e00988ac8bbf004c44f45d1802622322e3c013119d025e00980968aef004c44d44ab8026239214fc013053d122e00988fa886f004c3b5423d802608f2198c013066104160098104802b004c00a44178026210a1f1c01310710e5e009881c8643004c3df42a580261b9a132c0130da5083e00986c0841b004c21b420b80261a02081c0130205062e009866a82d7004c0c5414d8026122a064c013095502ce009816a80cb004c3f84029802617aa012c013005100860329072803715f40f940138166083c1058b59029a004c0138b63113a00942dc8b590e1e177c2f880250026006c1cb86bb0166231471d401b8b722d64059820f0416009c2f685df0042006c1ef857b0cde38d41908576803702cc2ef85f10d76006c71d40218b722d64387401b920a07f441288ee802700942dc8b59109a177c2f883970d76004c01280c9016620bc4288a4f072216441958df907ca1cca009c025029a03242dc8b5911de02cc2ef8013041e006c2f880210806208c35d88250e1e38ea012c025029a03245ac80b3041e082c0138b63113903265ac80c905022ef2012c2a5029a16c42cd80b30bce177c106820b004a368c132892d03c20f8c1dd8f1d121e2f02012c14d16b202cc5df906107be00946578cbd06d21742012c14d01662efc1ef8c01203e004c012850502b20f8a152cb59016617b42ef82a50cd22b1c1bfc70f1c6905361bf80b3041e082c20b871d004e17b42f385df0026006c0a686690b8e142c284843f174a3ddc7018e11000e118c6da8e268b8f3ffc0a6c41716b205321bfc41716b20534059820f04161c740138b59041a004c00d80210b3616bc44e840105a6208c1688caf07561ebc1338db50b8e40bc1bf47af8b36004c012810f1e290dfe37d837e8e3b2d6440c4417903e2d6405985e70bbe083410785f104160a94132870f072e0e842cd86bb118a1c7444e8bbd08021ebc20b82d08e3b177c2f686690166179c009801b1c622e94468882b205e141438e864708823ddc7158e0708c63852415c20d016637442f3801b004a17c40cc86d71a860d6471c481f8bbe17c41cb86bb016617b410588c5054a19a47718dc7105638ea40cc833103207dc40f414d829a20c241bc507025520ae14580c8904b1ac446047e98b3640ba3d7c0b3041a082c05382671b6a04aa2e8c5b7080602cc5b185ed0bce17c4657867b07563f543854321864207f4645885b0cc221a20a6c83d029a22422bbc8a311de198446c432192520c84458414d906205340fb887286431984486420387be15ea059c20305f6080c2f685e70bbe006c01080b311be0c8443f88ef05ee0bc445186690cf622ec086865d11650c86101891f0e1e02cc10188ef0bda220446f88bb0cea4294088811701d20b742ef82f7114619a42bb84f50642236208fc65d10bd02ce10185ed0bbe004c00d80250be200843d785d10b5e1e2c059859b0cd220943f4811f0b120ab428e482581ba334208fc5df0bda19a4009801b004a00843f48ba50b12177c2f886bb0406179c009801b004a2314221851d205e047c2858db518fa3ddc82c80068ba3080c2f685df01663e843348857106e174441582f105ba17b42f3801b004219ec412810d0cea342c48a885f89f6164477d485784061c3c48f47af840617b42f387af03ee07f442b8891110219ec4a948578f5e07dc1018013004a166c42b90a502223c5242bc20301663e8416e887b112e19741ca88570186037414b888490af166c00980251e291ebe3d7886b04060b742f685e70026083c00d8025004202cc2cd885b120221841ef88291e2a2efc2bd8401023a044442b88690cf634ac42f486190f20f3c430890507221bcc422c2110f020a5a3d7c86b04060b7443980b3107a13ec42d90a5110203a442f8d851915) (ReplayFast.packedGroup 6 0x15da41fc2a9054e013c2f746818bae176c2ec830f1f6d193e32780bf09610e4e41f86810725210e2b18b1890830824384483f8d020e541c88a1e872728c41c98b42907b40945ab86af16a100ee2bf803a8ccb158c2b789408cc719943318028906b034441a48399f1e010c250483581c205aa419c5810181146e13982e9106505b600f851b02d920ce1f08d1487ff06041ff477d81a21df2418c563174120be2b7856314b920ae1f0857f0a363bbc0f080e102b120961e18d610bdd1ed625487b5097520862b18a9a87ff05dc01240b5816a0ffc7bd81f90fe120760fc894c83a305dc0a581d08fcb0344797802487ff0d5c1ff479d8bde0f1a20cc025012e1e721ffc0b5020e0aae0fd856312b1041e2b189aa816b16d40c683e11de2041c1ff827303ea07cc080816b01c2356c0ee804f05560f1c05a8146824b0a8c15386070249041e3f285b507ea07cc0c3844b1366041c40e8418820f0fd46b081071836003c40fc159211520762da83f503e6061c6b08d5b0bde306c19b908a8fcb0ab43f2881b83fa1fc62b189408fcb24e42b289aa870b0e1462247e38ac62ea226bc3e109ad1ede7d587e514d11ebe0a08d6a8efb038401247398cea408a351c6a302761472194c6b502860ca238ac67506451c4e0b9814b1db91bd62f684168d9f176c82746c58b3216fc2c4469f87b20bd46dc4601871624ea2f6c3e11e45175678284168957409c3fe444d81c63d4220cc2f521051046352840d8bc617a483443fb827e00921f8c59b095500460088440865b0cb42ea435d865a1c4a18cccc90e2e3ff20e1cef70dde3bf47e685790631047e1ea811e82ab2a9c42a40a185d60e8c5ed406f80de02840e1829f13ad028603780a1135a05541f8432b8d623cf2050c06f086e25c44ec806f01420b744eb8ff310123bfc3c99061214a056c07483fb082210345f589a10e86260413883eb057e0cac339899314a20e1c180835c865709c41ea80a105ba0caa206c7b713ad0fee03789d912e20f5432e80a105ba3ebc339885f139501be037895b01420b744ec83fb081a26b40fd83e913ae1e2c77889930832270a206c3fb05ea02821fdc9d900de256c4b883fb135a07ec1f489d70f161a444c943fb8e56275c0e1c56313a101be4ad894303ee07e44d689d7038601bc2cd85af083a225434f8dbd0e2a1622050c40d135a02844ec83fb0f16264c1c889d907f602843c589930b3611344d083010bda02844ec83fb081a26b40aa895b07d21e2c4c9869112e1113620689ad13b20fec050815512b60fa43c589930b361ac434889711de20f844e181e113a2165c0a08f1706ca0b8c17f844d130117b677883e1138607844e885971e250fee20689ad0142250c0fb895b0b62166c2019061214a35842cf897107f6268454783e507120f8c17289931e2e27421fdc0a1081a26b44a181f712b64294830859f12e20f3c1fd83df072a264c172865d0de61ac442243fb8b36406c0f0804907f617b405b901c8143275c20689ad13b207ec4ad81fd128616dc78689a1014226042c883cf0c0225c413882df0656264c78489d08c0316dc78689a101424184852840307c2274430089930d6e0c041c183650282306c0ee46019ab60d8c05b8264881b0fdc84183a907e3250c2b589d086570d8c66580c3081a270a111c3f1073a420a008c0110a39055605089810b6e3c344d083e513b20e2c66189d08143276485284170656028435586b10446264a050c6010b6e3c344d084170d9e1bd4407878f014205540ea432b882e1b3c83085b71e1a26841c5860107ca10140ad89d1042a1abc404832b0f260e9c4c987e30d8a3fd438782e50b3e25c20aac14102aa35ac4c946cf93b2165c78289c28c030f3c4ec44258c7210922efc62f0912114a212cf5f08b601dc809442385e2129a210c3fd0d9e1c2a1d2c67507de1ce2196c32d084224ac19684210bbe23ac1968421123a159c47f856b10ea108c4648153074a3baa211c421065a24742ca86ef0aa224942b58875055a224c0eb842508461df22efc421065a24742ca86ef0aa224942b58875055a224c0eb84250846180446b45bb87ea16d43f8844a875f3ce46b5432d865a0eba071c0d301c600921d7c56312450cb6196856f10350cb619685bd0b76164432d83ae883f100c2ef432d883e0ab419685a50ac6222a196c2ad0336164437784250846158c48587af118e222c19687da883f155c20f41ef8eee03742ce8f05029607ba20fc56312350ebe20f8425084612ec3e68811075e1bda196c1d7065900d60a9803506c608f40c0808f039d206e2b1886c86ab0f841aa481985fe0de61d083788fe317440f9477d8fb6180640487a10b56245a2c1c53f05be1df20bfc51b030e053c30041758b0605d40bf823c898b1f2443b41ef83c60eec3e481ef110e05e426282648f9303ec07b80248a9f0ffc08181ee853303ec14c44c58b0a049a25ec3f50036255a210c72b0f92131425e88e70842153c46a47c9897a1cac47147338a123fea262c5ad0b36171438685ad0b36170c2788733097a236c41a83b9114a197c478841f0846165c262853e8e6716b42cc85c50b86142425e870d106912f63e484bd0e66159c48547c98b5e16642e185090e66159c42347bf900e191a3dcd0a5029222ba3d7cccb10d91cce2108007214a418403984bd11ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f3c38e88a50b3627ac0eb8a010bee244c41980c3050a078c1ef8a268473296c4a382b9047229243368a1d13e6094c1ef8a2f14120b941e683e9114a0e44530840b09ea1eb438f8cdf11521a4c003863f0ce6142c178887484a727cc80d80c30b36078450482e5079a0fa44528a6109ea0ccc51788dd14ce164c2a587d10f961c843bd87f70816094c66f88a90702084c13480068667050406182e5072214dc35a8a6684d318fc134423994b608e44a3430b85c60b844fd42f9904e21aa11cc23905f229243368a091476229417183e7079a0e2c6fb840b06160eaa17cc2dd04720be45248a09147622941f383cd0716102c185c7ab07be1dd42fc901a84730abc11c82f994920b8c17c8a2e84730ff42d783030732166c1ef8a2311ba406c1e3814f0472205c4be830b0ca61ab469642f99492282436183911f9e1eb438f883314c10bce0c98d4482d716d40b542b9928a0ccc1798a5914be29b41fb85970cb60be41ec841507020ae477a8a39145a370c358881108ae1f340a0854b0186422a179c945140e15d419982f314da0f5452c859707e6197c84183810e6220443e68a5f0a96030c845858f1196050451c8a2d0f4a115a2baca59140e286c1708a6d0aea27c48528a5f0c9703a427a8d848aeb286c5038a5f06db13d42d5872c866725142ba88e105da0f8406d815d03ba1c8c45d857d0bd2192c17688b71192179c7cf836d066515d65238a1b05c6296453683cf0aea297a470c945148e238450382e514b2197c17888e38e1e19b471a48e194b2286c5038a4714da1c3c2c18bb71ede29942a88a6891bf0efc13c8ae891bb0f7c511814f047a078a0c5c18b0e15236e178808891b30b9449848d59cfe11ec63448d1a0b223da467c63520960b521a4c145078a0d22464c3e1011523061ef8934915f20cc520427f918209fa448c27f12fa22ba422d061053242940c2823d108a1f22184c08b0612224239bc155078a1cda0ffc3db03fd231e1728a6e91630f8406d88b0918b16dc2018be89187158c53b48c1859622ba2acc1350ab122c683090a5194e02cc0ee48af9006294244bc2a520c1224628d81030be120be06d82f707320874780841304ea0c84048823908e9183e1fa80db02ba0be4845857d2106358464a81f28b1f0bec1114135826a163c49e81350aca163c51f860f03f603944f4458f83fa159409a860f03f22a6407289a88acb04d444b81350b1e15944e0458f8c1e07e409a80e505e62ab41f988b0826b04d4332427b8c9e09ec2584135826a16d445c860e875b19cc35642eb815604aa09acf7b117e19942b7860f026a229420082f321060e042c782eb112220bc2b18a67146e3fcc40887cd075a030c8458869028222ba45fc1fb1eb522f632d8af691770f8406d82ed0e46199c1f0827301b621b245bc273004d09ee13d82d2916b03e407e802485d722cc307413587b60bcc13980db05d6022c013908b026a087c0ac48b385e6088a175c0db05d5047e33a82e1023d183e307856f112d22c6554822315220e144348a849127158c4bf460f8cca183c2d1c56f112506ae28083eb0b4612a433a81aa9157158c53e460f8c1e0fdc434860f0ade22ac1fb88ad116219b42b18a290ac622c432d86b105f6280c17086bd1c6122c62c782f901b6420c84583810282158c51b88af86fa28a2455c3f70d5a21a445588ad8ac6299a455c6730b1e140432d81f5115627dc1e98efb05ba088a455c2f90445148e25a85231f951cb6170827107de12a433a872c90fb25d44b28963070a25ba439c87d10e522a634b88a58cb6197c50448a38cb6197c53d489f8cb6197c56a486985f63bd2167c56f0ada0b3a419c4f5106517be2f7886886530e5419444d7874e135a2f8c2730be10cbe1d186bc85d73e5413983f305d60f64197489d88063432142c6ef050903be1c880ee852f0f3414b471188d61c4244dc65b1df922661c48582906719d432f883282d705ac0f9486b879a2372307cf5b03f607f47b88f5b03fa0634307886a912b1af473886b10d5e28a2435c0b5126624dc498893d128e0e2c2c1460f9eb607f40c685b902fe0e4c1d5886b0c1e225444bc56314ad225644885831127158c50b460fa0c2061c2da840302fe06341f0870f0c1d22462b18a0290d71af42dc8a2f14ce1ad448c4583879e160a0fac3d505c2361a0bfc5b502fe07d406a80cb0f9205ac0f841f58b6a05fc42284c502d61f240fa484587be055c0ee483385c21a4a0d5c27105c206aa0fac1f5078620cc443427d895e09f23cec86b20ad1c26352879c8c1f1c1c42287088693183c1a4488f8d6a2ad2276c18309d922363038db0911715f4821484d9f1a2132356c5b30d592136426867a91130aa4436866690a709ac42982628c6f099c31b8f6c8fdf11ec3f748858442099a441c6fb0a9121fe1e3886b0d4a151a43ec60f028921ee0ea8615094121e62be858509b921de2eb8a9e8a8733642a148759c3e21d475e86831d8121d633f86891d7d05160a282a690e708745c88f0090db0aa430982a290d72d1c1e34869804a1df40604863890a11e4627486187ca0f9c4bb485f8c7218b425147038aee1c0a42dc62f0a91215e36a837a90ab151c2a181811ac9214e306864690a313ec28089be909b09dc154408b84e6022a425cf571271211e1ca8f4a908b1b34340830f192e) (ReplayFast.packedGroup 6 0x27e17d809e8e2b1c5443188d48e2b11cc23f848118a1027e17b809e8d6731a42368c5c820b014421f409f96ba04140cd85ef013e1c3c3598e6a813f2d7408285ef04b61c3c0df8c808127027c04980248bdf0bdc3364397878609dc00942bd833617ba0f8c2e3057904fe132857f0afa07cc0f883c101f61f241cb813e84df09bc168464b814e3c3a2fcc2d900f61272075c2e101d517be2af87b68b4f02a42838122884304bc21042f98cea0be22bac0a7039d129e1d0837a810b117404242d78c8213e434b4239879a08e20f4c3c5060e0b5a082c08903d2041455584a70ef6194a253c105155622045ce8af316ba04145558bd3165a09c41f382e5214a41845f580fb02e62dfc26f8b65047a0d8a082c5750bde2f4c2ba810516fe169c2538b2c8b4f2e741718f09179d041608285a70bdf25e45b245a7973a0fa459682e302ba162c1954575973a2f4c57983e905ca2d742ba8b7f0b4e2d945ce83e917a60f3c1c58cc509c5169e17283831e2e2f3a26fc3cf0706070c26f4575973a2f4c1f48af30e1e1a445b2839b0c95131606d87c9098a05e42f7452587c217b406d81dd0a2e052c45a44bb82a2077a0f4c5f9011212ec0f484a7175a07a45bb8ba3163a194c2ba8525153a0e9c2d58b550e2a3dcc6e141e9814e2e8c5f5810507422a7458e85ab0a4a0fbc0f487148aeb2e8c58e867507d6029c27a84a90b4e2a742d580ed09de07a63eb875103d2056c0e9452581d203b48528a9c897715d43cf8b7711022a740eb8adf175a0f542cb86ef0cbe1bdc5d18809102212a427a85ab0f421f342a584bb01860d8c5aa8377174e1e9429284568f3f220454e81d7174612a456f8bad07aa165c377865f0e1e3dbc37b8bab101204045d3472d874e3baa2bacadf163a09c4170879f16ee0fac3968a9d055a42945d580e90aea2e8a396cadf0e5a2c723cfcadf163a2fac54e872d86da2e8a2fcc0890e5a17e23bdc8ed01fe05cc0bc814d0a2d0c9e1c18326820b029c17b81048ca71c3c32947758b2e138a396c72d014e0bdc08284a787c225e445d88c901b617a40a381dc820b08dc1d08233094e38cc42986450209169e17b90a520c22fac5d880fb01ee05cc2d3472d8eea1cb417185970e1e1dec589838b07c225e406d87a516161e260ee814108ad1dee7b78b3d0aa22ce2396c2f70e591dd617b8b4105c61cb6387897902c51b9e3968e348bf3022437385f88e5b10247354719811e009237cc4f509691b9e4408b5d0cda1c3c5f68bef0df2165c77e881110261f3439687190dce2b4c57a8f75071612a427a84b50a961e7c061836315f22b2c292852a8e5b1b9c53c47198e1e3dbc5ae866d0df2165c77e880917de2fb43738af515fa12a40808af88df32bfc373c2e505e238d22fccb5d0cda17e4044469381860d8a2fcc70f0bf1194e2db84031b6517e65f78bed0bf22b1437383770d26194c560869116811b9e1d38e6b08121b9c1c58b128dcf0e2c5c58ad306c6165c13880c31b3e2e1a349cb7115960ddc2c18b0a8ca70f2c1718fcf0f563bdc3988aff0e322e2a2fccbeb074239ac1c885f90c962a2a2fcc5f90c970c0c78d815307be0d140cb45f995962c2c1b68b6c8b4f23f4012453781da1c5228bc0a705e2048215cc39112750226044872b0571059e2cb816687c7145c37343b59076099a1adc6610a7e0c6e519881086170f9c19542699f9e1ea477f8793113904062d3831a81130ae4080808884a7167c830410182020ee449c4101877224f41dc8f650186251c1e785970cb61cc440887cd04d1022615c808904a624e429b81010b3627fc32e88d9214a2b8c1ef8a250de60e44108c6b104221e0414b41018a6e19b44989061214a01cc46c830b126604041e7873110221f343bc865b0b2e166c1f1835b0ffa152c1da897b144d0d6e2cd83e301863ff449a81411fc60842185c3cf0e6220443bc865b11b20abc1f3858306b6244c17e80c317c6406c14288c084a70ae404481b70a6e094c51f89fb141e0c2c0db8a0f214a192c52042538572022429b85f913fe06dc50983e70cba0b9412945f98572022429b866d057206dc2fc89f50e3a28022fcd0a501f60ae40db81e505ca0f3c39888110e3e196c2cd820111ba1d5c39485f9142a337c27a8a110002142c0558c6a8bf31c742c18391144d14de4a38a5b0a6e29222bac5a7095213d46714537836e282450e82e507ce298433a88330fea0cce77f82f9a14a03a4811423985f217da044c2b90472022449e8939125e165c44d88110f9a236445283e912f624d41ef901b018609a62a5893e811308e415c8089147e27fc4f4865d05ca0fa4129c59b12f628941ef88dd2036295c061859511ae1abc37c829704de09c41c58a13146a03f446d4089857208e4044866d0b3627ec45285970a7e20443e68a4109ea152c25a80c303c60f7c51086b104a6142c00384311485094e35e8ec2811308e415c88a501122774172859b0b2e226c408871f19be001c285902f13de15444f6408983ae166c2cb889b10221f34407878f114a094c13489f50b5e100450084a90b56152c3c480c30a2a078c7fe8589077e0f7c0a089f70d620bc46b589f90466022407c827a84d3165c44d88110e3e0b947ff84f10a1639bc34b42538616094c4fd853f10221c7c45742538b2e0f9c1e7889b102220543bc871f0e42)) (q (ReplayFast.packedGroup 6 0x5042b0800706e20e041d0852b067912b62ac8b4e8957109416582df01ba169c00384ab0ac2082e1058b18895715845d444258eee052c78280dd116a145a165c1fb05be230c16f81fb0af60f243bb814b02823c1406e80f9084a22d416584bb1fe612ac2c286b7072209421b8cf050eee052c45a80dd0152167416f80f90b72074c3f584ad09b62e4c1b8870f1d9516165438559823e0a72191c507064512ee0fd8f60884b0b7c0fd85a7000e145c212856109572abc08f8a7c884b158455a4123a1461c640914423814e108a165c2cb118d0d7e72c828b1be90b7e156820902f341840b990a50f92054420185b71ac208f484581790b72194a105cadd023e2e820bcc8b911da03fc2be858502f205cc11e8127097600920d7c6d5074206ba0d5c2df065504be0978a0481f306ac1af80f904160c3e2b781350eb1082e18884ab12a216dc10540f986be080c18780f906be0c4444084aa86bf10941af83110aaf220407a4425861e0d7c01a8ab086bf06ac2dc8ccb0e1e19b442885110be63b1a049c0cf012506ae188855707ae0c441af81532116030c2ac830f0622232c21281aa8ab30f5c188835f20d60c3c4af435f8e8603d2187c1e503f60d7c30b830f0ab1185e0fd835f020e00d47d3435f86220d7c2abc8cb09550d7e1fb886902a61cb47c54175873605d219ec56316e90cd619e83348663158c5cd42798ac62b720f4c40117120f7404583dd04e60bb406f80cf0b420aa443681e9004903e609a855706bd033e13c80f9095a033c06040938a0e024c094812b01fa0cc20f4c0fd03d116ee33c86d1085906467ec81908a97196c2a545a391a241646d4904c813308d404c807e8053190c32280288b430bb413983dd0f4d159603d80f0895703d425544c586420772255c4ab07ee15bc43487f0895722fc7bd442587f6230a04dc09b0e3110462e881d287f709c417084ab1fe50ede07689ce86bf15bc4f7430f84060c3a191c561000d0c3e665895085970b8c1708a70853b06ac2b18b0684ff02a441b417582a605d41b141ab835641ac44942098aae01ba0d5c0f5108607ec45540f58356082413f80f5027e2c0c4d9835e841303d413f81ab18922c0c34f827f01ea06ac6248b0307b60fd43898abb13662c245f5906104122c041e38b0d0d9204e4187865d0d9e002a0d5c5a301eb09fc07a829d05960edc191869f214a03a45f582ad07f610445b38b4903562b32208c11f0aae2b22191d0a501d22fac1568b5316862d3c5a685a107d619d419187d70f0a101c1c18ac2880f0b8439c43b7859607bc14e42cb81ea0b2c09a856f0aae28aa165c29d0c0603d413f856f14410a76165829d01ea16dc20185ed07c21c4c7868d6117b2209438481dd078e29440978146859716dc201829d01ea09fc786906102e60b2c1ed8209078e104418742cb95862d5c08f8b4e857f1a9c187429d81ea15bc49a415587ea420a07ac0f5027e0552078c42501e22942104d0a50b6e100c54182cb1dda29420aacc4901eb100c104886901ea0a741ee85b90e1e055214ec40310d20a7207ac17f01e90a762dc81350e1e0afa106c9471262047c49f42098b6e100c85290611ac223141ef820d1d6a0a7409a819482ab100c7d78ff5041218cc13b815486d71594189c59d12ae16ec0f1427f862609fc1b582ad06bf0d7c584436b862609fc0fe8a0a86bf1534583427f880a16e4329831304fe15bc512835f06d509fe2db831304fe10142dc87770b3a4184387840702663ebc7fa8633025e0edc33d4407880a16e43878405031a0e4c1d581fd112a28ba1fdc2ad16d615345b4438386aa05742f6814b0b0213121b5c56f145d0d7e38e8a26862709fc09f8203026a100c20285b90e1e3ebc7fa86330626080c09a80f486270f7439b42bf81be3fd47d786330d9a198c80a40f5a14a03dc2db84031ac2211419085b7080635848308ca7105a42941ef8f5d01ea185a09fcf1b06c60354065813e84ff0afc13f82ad00de0afc17cc55113210afe624881a84ff07f449a40f581ea09fc1e3429387ea0d7c1b4840f078e0b2c528428587a20fbc142420187de0daa052c0a505a507c604d81cb07f5027e17d809e83873e342eb8f48813f07c40e18b55013e2eb40f78a47174e154c1c28d8d175507c617b82f103860b7454e8b1d07de2b7c5d68b5503ae197413881f107a61bbc77041f18efe08045d141c385ee07c444081c316e22b2c0f883cf16160f9c5b68b710cba0b748528b6f01d2165439c880b0ded07c617b82f103862dc45458acb0cba0fa41e782dd16162dbc2ca8b6d0dee202c10041c387220bdc0f8888103862bfc0f883cb05ba2d041f38fcf0f523bfc17c8bd683e3027c77881c315720fa416e83cb08161ea477f81f115fe0b745eb820181da1ce20f8c2f11681070e17b829311020a4c0f2809f05ba070c1c1838f080e0c4c32e81ef0402286c52f87531a3609c433a810b0efe1fdc0f882bf00c2187c1184313940e2fac56941c387960c4c1f38fcf1e2e070c3d5431383de286c18983b31bda2ce2189cf1716710a4e16e82f705e20e44149428584e21974377828485272ed41e58f1708161eac59c81c395f2197413881c2850b0a4c189828501d50c562ce815c85271bbc34c831505250f8e2ca83e2852736b4149479f83861eaa3bdcc47036234823a8c1172149) (ReplayFast.packedGroup 6 0x34404b802b131213dc4cb898d12c6262c43282e51df2337a068c0f303f60fc401580d105f1025e0158989012e041a051c997131e26340b38864812f00ac07980970f8a13dc33681fb0802166c46f852f051e1f8420b80f102a2028c7fe81d5009a1284126825d05a61bec00586c9130d041e01580d0812f03cc2cd81fb0a5e40642cd83e103c23d942d7808b012e04f415b85891b7a3e7a04bc3e1011610042d780c900323d94139859b012e3e441b0851d0aa903464cb898f129a26344c883cf09520f8a04bc0c91eca17b40688019012d00ae015872b01e500ae015810703f212ec2a881fb12b2267c37a83e50d2225ba25dc55107d21ac41c8899f11e626e43ca896f1dee3bc46e189c0895b1974108c2110de50f8e2d481d70dde0f8a015c0f3051e00ac0fc8107095a25241c886b10de60b9414bc65d04a30a5c3c08250895b00ac0fc81071e5a12ae2a8896e805703cc2d781fb07f2166c29783e104e603247b28ef103c23e4400c851d00562a8c71940f3814226540fd874d01ea03e40fd86b101e6103605085d512ba0fa43488ef112e503ce050870f138a196c4e6851109ea03ca17cc78b0aa22d420fdc1790f1607ec17c43fb81422f721d7c0a113a50dae0508ba6861f02845d6430781422652167c65d0cb62bc2106cd1103e60eec57141fb8a5e07ec1068178859b0b344e942b99de2143a106d06102e6100c852859b0b622a5c05f85890dc2103428e420985c63c5a0fdc1fb041216bc2cd810707a60834369901909e21544111c97f13921dac4e0420d8aa2156c4db4209814207ec0838bb50142260c17183911e2e274a0fec65d0cb62b620fdc1790e5607e62a889aa831f02843ed82cd0b2e2f3a0bcc0a10aa2274a083c55113a903e605089da81eb02844d740ef81422e8a05ac0790ba5028607780a10b7205e407c810701ea345c4408d37060e02d40c7410782f2041c10183ae820f05e407c80a1016a01bc08381fb0a9a25620bcc0ef0412155c104817901de07e40fd81fd13c107e6104817901de028454081f91441082607784ac83572694432899c831f1c3c63f8f3b1f5d04d61df90a2823f0b944b740ef8ade03bc08f8ef10269047e0bc820901df03bc456818f075e047c0d588810ada03743bb86b10ec20e4400381410a0e094416e82ea835707ec05081ab01de1ac43b0880f102a1e3c39082b906d60ebc50c8777031a05046b58a0c8357164407781ab07f5047e0c783af01de028408f856d01ba28f428382f105d5047e07788ad014227ec507811f1481063e0778664814312ac111820d0142063c25642238446063c16780f910390b3e07780f91269088e07782ce831f15bc1068223061e063c0774223841a3bc4077894707b616740f0814107a603bc4988ff30d62203c17782230f1e24dc7988387126d08362b7820d0956082605a8208895b158c4c842cf859e3eaa106c0ef095624cc077820c8957180c1d743b7876e2612212c3ff0e9e0092208d0d708aa01de03b812086d70ebc0bc84110b6e3bc445c836a882314bc0bc8a6a8357277c0d589e487f727740fd89fa875f05e409ac1351f550dae2a68a1714ba047c50141ab87ce06aa009c7970cee004a132c2650fd50cc637d854686171bec42a429d8812392a0bcc17906ae03ba0bcc36b02f20c2c1d785a503ae03bc4bc852502ba162c14e833107f61f8c6e188090fa614dc41843fb8a022c7c58c86ef0cb6370c40488110f9a1ed458b43af82f20c2c410429d969a2a045ab8b51053a2d3c32d85a503ae140425485370faa1f2c77b85230e810c2e0bc836b01de25e429283af03f605742c588ab1ec20b8c18543af83f62a14546829d0e3a2a1a1b8c3cf09cd0dae77880ee86130f84184433d8b2a14aa193c3831161007e00b801e84170f2c10542cf87b60daa15cc3cb05710b1616782c48627035c2d042ed87b60c4a16fc2ed116d0afe14e8b0a827b04f415f428589921aea093c83902b1007e00f812684a30f2c12841af8cde000a04bc0971e060092077c0ef0ac606bc4b740ef835e0b7c2b1895903ae03e44c880ef07b61af44ea8fe30cba0ea43a1897f05c20fec14280c31cce3d4433642cb8cba2ab213cc41103a906be12a80ee824704cc0cc40ef824603bc13c412381de048c07c85b9035e0b2c33086bd107a0eba165c1af01de048c07c85b9169a1ac4336870f0cba1af477141af81f2048c0778b9f0b7219b4387865f0d7a20f477140ef83f603bc16f88c281df07ec077833d05960b7c07c894d0722257c2c1894b06e20c9c0d7894e86e3060c4a7832787ca1a42155c1831e1d03be0fd833d05be0dc4155853f101e1e3c05380ef064e1ac432581cf0f5e2a4a193c0f90d7a0cf4155866102461092077c0f905be0b2c19e8371055614fc40a8721101e1e3c33083cd024605dc0c18181047a1af42128a930d620f94180820b064e03bc1448be0884b16e435783af8cda1c3c77142ab85be0dc419e812301f216e455a86bd05550dc616f80f90ac62a2219ec12305be07ec5e14323875e082a165c1fb05be2ac2155c6b50cda1c3c32f8ee284170f947ee41238416048c083420b85be0aac091cf050eee052c06e857b077e0b7c165833d15ba2b8407c8ac30646048c45a8adb09f6082a19ec425059603e425587e3095a16f4105c2cb04160b7c191858d0eee))) (q (q (ReplayFast.packedGroup 6 0x260a2d3c0a1158116960508a7e8b43028450d459181422d022c6c0a117a516160508bca8ae702842b9458381422c4a2bdc0a116fd15be0508b7a8adb02845bb456381422e2a2b0c0a1179d15660508ab28aaf0284532455581422e1a2a6c0a1167115260508afc8a8f02845e8454581422eaa29bc0a117bd14ae0508aaa8a47028454a452181422a72288c0a112b914060508a4689f702845ce44e781422b2a26dc0a116c9135e0508a2c89ab02845b744d181422d52264c0a116e1081605082048977028453444b7814229b2228c0a112e510960508ad28833028457f4417814229e2206c0a115e90fe60508af287e3028456f43e381422be21dfc0a117ad0e1e0508b8286c302844a2435781422cb21a3c0a116790cf60508b348663028458e43238142297a184c0a116d90c160508ab885f302845e242e981422eca16dc0a116c10b360508b24856f0284575427d9f123c2a110c00d003241c20fcc2211c660ba41f081f884430fe41f082731f22036c1748e330be2083c1848ff90442359c303899a83f309cc762872283b302644d841c58b363c6c014409981322e5c2b38ba883571b441a341718b5a1b4a0a1c1431a4d02660508bad0b36028404c8bac82c7181c8544139877634d208fc09700560e9c26b815300de0c141b185ed0fc9041e16e8b5f05160a3464740e78b36288a071c5990e65034e44086528173201c81640998a164062014c02b00de0ab4015806f031e166c81780290b5a17140738099012e02e478284d101a607440838cdb04be093c04a80e3026a00947fe901b021202f40e283bb11060b4a083c6bd1fc604e408f81070c82014c1a781711b763b3465f8567052225ba09cc6411cc2159c5a8838716e9034e782859b03963ff40f0809501a60ef421241078c8238ac0b1825b03420b5a073c6ad1aea13b205cc18f005601bc2cd82cd013302b4014407f81722a243578a8c805300ac037818f005216b435e80971fc601fc26882b70ace27544ac896f1e5a264203fc3190cda17cc74a84d518f900a60c7807f005601bc2d686d30b360424200809901ce06047bc90570a3214f43858677005102e6358888e8133063c03f80971e3200ac03785ad0da640347fe859b0b8a042415786bd0cda11740cd8fe30be60cf416d8ecd18fa1bec0e38edb1ab2186c02c80010e4a042c7e38459089e37ac75980751ef210d203fc02b00de063c04c8f05027204d40c081d3070216b40fc814109a2025c05c82ab049a097403f85fb0d7a3f8c08381ab023f159c08f41ab9c0e11ec61c40b9805601bc0c780991e0a04e409a81810b5a134435e8fe30c8234246a9856703ce256204cc18f005601bc2cd902f0a1e063c2cd8099012e039c05c824d038e078412e83bb077e0b443f98322817300ac037809901ce060c0c785ad0b3640bc24680970b8a07540a883ff0172406c1df80c1095e42343228576817319b40ec8fa30172415c3ce85190e0209f401440e7831e166c015806f205e123404b85ad0b8a19b42a285490b0e146437d86fd0daa039c80d8655005102660c78099005601bc2cd82cc81cf00ac03785ad012e073c0a881d9035502660c780970132039c7fe81c705b50b5e16b82f885b71af43368fe30be640d2073c02b00de025c0c7859b0b5a171404c818301ce100446f833103aa0b6c37d833d8d7a19b47f185f31d9a1b7c00543318b3600ac037902f012e05440ec8fa30f39039e015806f012e063c2cd902f0b5a0264073818303020bf413681c703c218dc13383bb20061c2a073c053009612847d1853b20ad02660c7802b00de16b42cd85c50272025c0e781d302a2039c80d83bb077e0cc404c82db004a059c2c380c081cf00ac037818f039e05442d68139012e076407380b91e1e21fc20083318fe60bf4191c6bd0cda3f8c2f98e3085f3234c73086e31da90b5e35586db11a61ba473142cd8a1e40ba15bc9a70ace26aa0fccf05039e12dc06983fe831f00ac037818f0702025c15681f8826b16740718025026a078a0c7c70f031e07ea111c18310ad08260508acb15fe3c5c57c41fb81421af479a41f9814203d44ca897312ba276c1f486b1137106ae65d80e7017221fa0c7c0a1132a0e444d741678b660cc20b1ceaf08c23a3a09cc14b02ee073a04bc357012d03ce050899513b6268c19e89d2819302844ca82cd13b5025e04b827301e600ac03785ad0b360324778902f07c200ac03781810032100409c887e813306042288098827b2c845828b0f067a2c9a09cc6d519ba143a04bc0f3005601bc2cd83e103c205040648019002e40bc27885ed1de2143c66e84190daa0e040838861012e0f2c7f181390f56102c09e8223067a08244bb413d85c6261209cc78d1dee35ac0d54107931226c44d5833d133103ce07986f507c2022c05089cd13b62654015806f114225744d785b308021c3c20685110e0e2714352813909ea3f646a781e71a0d03ce05086bd0f4a3bc4015806f132a260c4d789d3138a276c0c783910b2a1bbc40489cd09520ab44ae810903ae03b42d58cf50f420e844d1852108ad0346050816281470f2c35a8322805700ac3c58178805703cc395802a812f3d940618997131a196c051402b8056025c77880d1205603cc77885af0da600ac4cb8963131e262c172865d05ae1fdc77b8215132103460158988812f) (ReplayFast.packedGroup 6 0xf8406d817d030e05fc0a2868112a50616120829905ee41841aa83e101b6061441f417d82fa0d52120c01512a63bc443b88811f1908f628382ea82d7220400a870f1f5e3fd431980d3023216dc201823d02d637ec1208fb10cf63e34767827714a9090600a80d302321c3c0b5830f0b220f9c7d7867308320904435423d802a0c3c16e82f708320f3411e85630e1e034c08c888104d21642120c3330f5108f6422809e842b0bdc7a041f58152142c09541f383e6120423f846718bd07ce359848508de3a7a0efc0b9000d03162bf80c483170ff40c541bd8a12127a0dbc4f51b0d06ce3e48d10819b16043d1403b807640ba060c275019a03042578888832b1e2c0c740e787be406c07390a50ba241820a7c14f07e20b8c2d34189822a42920bec04f083d05ce07290b482d70c3c171859082ab19741728e34829f0b841728330825f017404141039fce11ec2378dfc81c73b9423784851c1d02e609780e3025e00540818b9701722e3c33a8b8d09ea07d41dc8ad68207053c09780b907ce0b8c85280e90b62100c6b09061002a05542cd83b911ba3ccc3f38fcf0f523bfc0b58173020608f47fe416b949a101c4fe4155829e04bc14780e30111053e09790a501ee16c42018d6120c206dc0a7818d030a1084152859b047a038c28e81df203e162402187510c9e12c452885e120060da4429414f825e02e41f382e3214a03a40a78b790cea2df41ca83cf1f9e1ea477f902307722b3a0a7c12f172a04bc05c83e7214a03a42d884031ac218043d487ab1dfe3bdc2cd83b911ba053c2038aed042a2b9a0a7cae517761bcc5ad412f825e2204166413d8cba0f541f282e5027904be17c812f0ade0fac00a84e905c6053c15b82710cba137c16d813f04060c5c44c82e8829f0be400a84e9079e0b8c097856f07d6057477883830b160ba418b865b027b0e24271412f831a05f2081c5c70b62166c33581510f92221a05cc015027a040c05c812e827b040c09e81b70abe2cda09ec103017206dc0c6812f214a418409e8b111676053c59485990a1240ba0a7c3cf07ca0e242cb865b09c60b942cf8abe827b06dc0818b18825f06dc50b41038aa202e4081812f036e2c8c2b48a18825f154408180b90b6206dc201818d1762429407b816b20c2061c3dc8d610b3605fc11e83930756077c0a08051008604f423e880710a6049e3a8901e8207142c3f480b9036e15ac50c40b98d7e06dc05c8b210aa202e48308173214a03dc04d82ad0b8e06dc2d88b33167e2c8c28586d320020b645958b37163610bc27a8102817302e485281b701ee418413282ad036e049c0718b2a824f06dc7828551165102e60db85671676159c27f84b320c205cc85280f7013606dc156856508060a3c2d8865b024e02e459b84471661049e20188771f1a29447768aa50ccd02e67508c61090a11ec75580b91ced040e32d859310ca20443e684b50aa22cca07fc10f04f103ce1678afa81e30bbc17d872b0b5103962eb8da4817b197432d8abc8167228c1658a74803703e400d836107b6025c228830707a61bbc2dc8301002a14441f681d70de620243a1823b04e216a200dc5b9060e0e141d7401581fe00541fa85b503e6061c6b0844b05da063421b83db0be219b405980e502fe1f2411e809f00360774095804f0a1a04bc22e8aa10c2e1af46e08e311db631f42798dea8167005407f82ed0cda10dc2f889b3011216d41fa8d61089606342dc80f9075e0e34357838501660c1c84583a3207603c2059c14101e602cc1908e67017a0cd207fc0ff07b60fd400a85b503e620d40ee82ed031a26cc17a81552022131c28d81251542099a07fc3db07ea00542da81f3106a07740c389b3003634640ac40e19a3a06c461a40b58b22160c1c282be81670c8405e83368037010c020908a802b0fd400a806f005602cc00d9061151e2d1200dc0b307ea0f6c07f8f9504e6006c07082410a9e1df408180b481ff03fc059801500de00ac852906100e60b04120819481ff02cc1fa83db02aa03fc00dc1e3003615f46b040ff824e012407f814f091503fe07f812781660054037802b12ae12f42ce8c8481ff0054037802b0092403c83040b381664182078c77b037a06cc60240b383120054037802b030a11340448437057900561fa843707b6180c00a829906060d140ee81e30afa3c346c181f301ee045c059818506420554406804f01e20a4c2868125024d005685280150c1e03fc06a80cb0f922244120401587ea0f6c0ee81e30afa360c0f980f7002a0544653434587ea10dc1ed8299060607740f1857d1e1a360c0f980f701660c84021809f02550c0e06a80cb112d006e0ee81e3192a006a120c3f507b6172c1fa83db0afa3df44ab4119844a14041c884d70232063e1018088823308941b08381048204640c7424181ea0e2c2dc4119860600ac0a983df00de04641a2818306f609040e64225833617b41ca870f1ede157c2a241f18be219b470e40d787ba0f1c414822501ae07c2330c70f06ee07ea0f8c3bd1a7907260e481f08cab0284329c3cf09c518de32e83f08c3f11e43d887dd0ae5186e0fb85a4814302845da409f8142027a044c0a1011105f6050817c82c302840b0461781421e922f8c0a116b90dde05083768bdb028452945d581422c522e9c0a113e116f60508a068b7302844d145a98142)) (q (ReplayFast.packedGroup 6 0x28454480d714ee0f440ff886f15362abc55482e5036e2ad206bc3b90ab10286050906b153502861018ab50ab22aa4432865b10221c7c06b8a7705ca0d1c2cd88dd07be0284285877314f9035e55a8865102a1c84408871f0cb60f3c2ac82f7018229f41718fcf068e0e041ca80d713d902860ca81e3072a05e204fc0d301e20444050809f060a07dc0ba84b68223028404f817501e20d141a482f701a617c42ca840505ba0464178865481e30bdc1ab834901a604442c683050132094c078411186aa034c04f817d022214820bec2f7069217c41a2859507aa1bdc4048eff02d60bec07740a185f602840be80d30a4105f6050817d0692027c17b829301a614ac20b852307120bc404485a50d260d6a149c2f7069202840be82dd068a16540be80d30166175432940a185ee027c1a2834905f60dc405082930636094c2c6431b879a17c42ca834106350a4e2f881d90b2a0f5437b88110ef217dc06183630ad60222050c37103ca0bec1a282f705e2164419880a10b0616541ea838b05250dc617b837105e2169a1b8c2fb05ee10641f8834907f21c7420643618b1a094c182431b86361bda1abc2fb07e10d5607882f106610d26101809e868b027c10182fb05e2027c17b8344868f08241148696868b034c1fd83e30a9a0dac2ac856106b60d060fb80c306c6022219ec86705f212ea193c0690c42042c7e3816f0cea0c9a0fec59706e107860fe8098839738041668e0e818f0bb46fe40c58396166c0f083bd1ffa046c06580c5018d0cde72482cd1ca90cd622e857286671174219432b88ba113a000c45d00010c9e22e8fea800f11ec003431788f2001a189c4f9000d0c3e2b38006860f11dc00343038902001a17fc55d000d0be62ad800685eb11c400342ef88de001a176c46d000d0bae235800685d311a400342db88ce001a16cc465000d0b3e2318006859b118400342cb88be001a160c449000d0ade2428006855b120c00342a588fe001a088c015022108861f0822082d70b841d2406180c205aa013c2f7004d0a8e29e86a2835716cc0d5427b817e09ea021c59b1ffa010c78a4105a1ae3f6c10a41038c160412071c00702063e1c0714299876e257a14bc473000d0a4e0a7865d09c503a607482be84f3186410042738ad2001a138c50b01521fa40a884430bf109a628385050035099625080c90a0a1852129c36d077d08e61ca89a8841f07545258088826f04dc09d81cf839e083a096c12d096202fc09041a9837e06a460742298c82001a111c1ad0fde352210ac715094a001a104c4ff000d07ce0b4854483bf41940ef8c93051632d20efc289051a36820a9c871004903e66538fc281eb211c42540c9894607cc003408b8b46001a014c431000d006e1d780290036054c2b3872d000d00a62b583608037006c3d58ef70191006e00d80f5060e00a41b0838f0796022c49d85a88117006c1d781df07c203d4183802906c20e3c04582ff1bda03e20efc0f908a20c1c358801b01ea0c1c0148361071e26e41d98ded075d05e60618238803705e403783af002a144400d86ad019219cc4048eff0ad60d8404b8429073e088c22882dd01e208a41f78f44822341ac28840b98ae2001e10480b9042a001a05cc0b9000e077c08880e713161ac44de40b983be001c85281110172094c78f80e71e42262c4de8969052e1bca05cc00701720444120c405038908ee11d8ed70dbe3ba211dc6e50db63b6210ac0b9134d083e4dd80888413005400341fb8d1a3b420f4c56b1355044600380b90e7d03a605a833101d2168430d80e9062204440c680e90b420d1c2a9854c81d303a415683470aa21532074c311016a0cc41c886b10412339440487930b4a03a41a388f30b060e8438781fa81d302d4198820901420cac2d281d70d623394407878f10120e441e986ef01d2169c141823b05fe0c041bc858281d316a418880b506620e44358820919ca20243e980a7013e0f8406d8ef1067a0774090812b06ae16ac0a080e909e212a422b84ef075a160a05ac1e90622083c05a41e983d21682107c39d07ee03c484142098b2a15320f4c0f107ee212207fc3f70429035e28580fe81830f7417b8313080207a41398b89116a0b44060823501ad05ee2cb854b02f621920fac3cf07aa0fc2039d06100e642920f8c1690a6d07360a983df06c60d0420981cd019603541e0807910450296200820f01490726467808c818f023c0e4409d813a031a0c7c1a5180903fe0fa80a901fe04a20c3c4e70a7e136a083c107194105f6069830482d7188c861413f89a20c3c1b583850ad904462d080b5816a153207dc30101d503de294861e81a7005406990a501ee05fc0c340f7a0c203ec07b813f002a03bc0c3888102fa053c10183df108a13ec2628ca709ea044442e81f0827f061c0b58203027e16542cb8560827f061c09f818f02d605f400a8881029e08241f3824104ca04f42bd871d070d09961e78425027e080c0c785f107f20e243ba4241908a061a104c16b030e05f444085a7027e080c2d083570b2e04f4422858283df0f9c138879f10d5061e0b581ef0cba0054440817d029e254c0e1818683df090400a888102fa053c2d383f109ce0f9c0f785bd071e0822120c17d002a22040a785f10cda061e04f837e830b0f741538349054505f677882f7002a100c0c29061064e) (ReplayFast.packedGroup 6 0xec00383030c5e02e400282070bf637fc38d8ceb0c8e3c2c3038e070db638240408ca30df600ba040c62f1e16381c36d8e090c8e181c701871b049a0c3c05c82f9010202241628a63098614e4362408199d60e9c37d8e0505aa188c03082bb0c921dc41968b068077001c2fd8e0a805f00b439387251f0a042c10c80611c5d00160408c15000a0adc18182ef000e35dc0018d731ae218bc8164005805e020460a81bf000900be0408c1500b2016c02e8d2f1abe35cc0178d6f049a35dc36f80cc805f020460a805b1abe01746b9863d00b234bc37486e31afa3e5c6bf4005800a00bc6bf86db1afa1b8c6b786bd07460442002c0f71aee00bc002808102ea35cc3178489091a35c40b88089010a00ec03790b1025102160408c15006600bc6bf86e31ade00140e38d130a520cd43ef808482e3020460a80f71aee12246b88033005e35fc3718d6f096609340428d5f0e4e1c943138f5302160ccc01082310a5234bc1a68d13038e04cc0b88d8e82eb00bc6bf8081182a173c3e3872f0102000460a402f810230540ba8d73005e03dc6bb800502f2182c24982531eaa155c6be86af096d05e60408c1501ee35dc6b881311afa19147aa417581ee35dc0408c15091209446b840f78dca35f436f8d7f0dd635bc0bc8d9d1a5e00140ba84871ae203dc8608d1282f31b7c6bf86e51afa18fc04090bd0941033622d8d7e8103020406684971aee02a40bac0030376360436f86fb1afd033600280a9000602046b880cd092235dc37586e50dbe35bc6be8d7f1b3a34bc07b8d13067633540ba40f7834603da066c0810152126c60186451ade1b8c37483411afd02a604084991aee0d1404084991aee12546b8848f1ae6092c6af800500d2187419587c11ea61ec43728d13218235f2040c0811ae60bb46bb80a904c235ba054c0811ae60bb46bb82cd1ae2182c3fc86e31afd019602380648103023431786391aee1b7c6bf4065887e175c046400585f2157c0028d771b02033436f8d7f00ca02b437d80890a0a05e2032c0051aee1b7c6bf855f0aa202042ab40058abe0be4032817f092235cc2988d7f0c5a02a46c086fb000902a6054802a80cb0be42978191034e019469785331ae6124460a82651ade1ba40f7406580ca05f20c8c52f03220be42af8089096615440d68d2f0a6635cc2488489182a35c402c803303c60cca0d6c2f90abe022428285990a5e41d46be86e91ade0da47fd819282ff157c2a8817f0aad069e29781919afe34ec2988d2f1e5635ca0bfc0cd182a14bc0178d730c5e05fc69d8f111a5d05fe0668c150a5e019413281d2819b14bc6bb86df0dca1bac6bf8d7d1ade0d9c1334081810234bc2998d730c7235dc29786e51b021bac6be86fb1ade3e0c6bd839b19aa19f46bc40819aee033404086391ae600bc0bec0ad182903366d582ed1ae502062978080800b14cc697852f000a02066bb86e50dd635f47c98d6e800b02246bd84970932000c2708323019a069c6bd852f010230542488499000a02b405582611ae6000c6b7853309c234bc0c881ed038202243698322810335ec316852f010235cc299802f1a5e06fc044817d1ae2124c2698003048e32320bec03300ba04c40428d7d0e4a1a74085817d0dad02060408d7b0c5a122424690c721623d7c22d8d710006357c1318cd305aa015469784e502fe0aec0d68a1484cb00bc6b982650bbe35c2132c0651a5e01640178d730c5e05fe0cd83a102623e0c6be4065805e116c6b9402f85de09e40bf8d71033600bc6978533052601946be825309261b946bb425380ba1724129831a80cb05fc6b88065005e09e404090af03a5019674b802f84f205fc6b8805d088a02040cd8065092635dc149861d06920994689802f010a1c947e3832b068e14bc6b78f9306ce18cc6af83271af50d26032817f1ae2124c4008d7680cb066c1a481c71ade000403286e91af90d2600182791a2600bc6c086fb0e2235ea032c2790102217c0bf8d7100ca1c947e3810b00ba05f4401852f05260c6c2e4417d869a0dcc0be4347870205fc6b884450102124c6bb82930dca141443d8d7c868b1bac6b7429384f205fc6b88081052635bc1a284930dd635da1a2c4450192182c37483419eaa35f218dc32b0c42140a149cd8104f205fc6b890bd1afa3ef430b42799afe066c2e782538f8e1cbc0004251826207be83a8d7c82ff00cc02e819b02fe078e3de872f010905fe4f18d7d088a020421784a1006601740cd80850e4a3f1c2e790751afd05f67d68d5e82f306ec00141758d0e35e20b5c00d088104463878d8081e310140e2808903ee255204bc0d70b1a03c42bd80970ac215442a3801b12f205fc04481f70a55025e26d86b10716025c04483850ac1025e1f0809702ba036c2c5878881e3163407880d68183030400d40f1803620bc00d80f10a560f8406d84db07221ac40fb808902ba07742c58561028215441b288190a8d03c61c1818d011215842a9854681af25ac1fc85af15e20c3c36083f8814309e40b5407f92b2035c53b80a1151215640788a7d05c201fc3868ab5153619741c881ee80ff15642d780d714ee02844378aa90cbe01fc35e873a81e3156406b8a7701422a240788673083a2a6c1728391095a2ad2078c0d714ee0284544855901e21c3455a807f1536197437982e507220942078c5590b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x182c62d8e7d0c0e182c0a48e99029218343058d9b0c8a182c0ad8149035e00c45b9875b021605bc5a582af175e3a6a0d7c24d1bae09841778c2482931914003815b04c2183430386090bea052460c8c6518c2067601f81ae8293191416641038c8a12cc081850e822f183404b82610c16091c001815b049a181c30486450bea052408b819d18d606be5b985270ec61eec21c803b820600ec00d419d800e05260ca8e81189e37645b9828b0eb61d8c085903d16963a0c0a48cf913ce00f431382731d0e36ac1114195832a313c1778e72832b001c1668c5c825304a4740417d9bb20b646ef40c5818a3a0a0bcc16f055e2eba0adc25d0c1a191401741558a261434301870e82a310d4143412782fa359a08bc00718dd00ee08184b3049a097413080970c1a181c322850f0006045c14087830eb6042c2cd803b02a2049c5d783e11acd05468178fda8077182c01d4127824e317461389b518d9049e16c80c51696377a08bc60d0966143c01486070bae045c25985f2823b30c416c8e0c822f04a47bb8ab7035e25ba081c097022e191401482610c0e040c09484b90cb6197c09380db15f5040e08b864504ba09842eb8102822f191401484b304c2181c2eb81170e3604742868f77114e006400681b300fe05440f38007181905460038bfc823b191425980290cb6197c08e41178966045c32f865b0c8a00a408ec11d0c8a143208bc2610c0e191408b41299d420b64635412797e60b64659411d87722bea08bc007059a3182081c34b0251025e278860b0c0e045c26c8117003e040c32282090c0e047409384fb012e1c3c0aa4127823a045c00f8645041213c43058607024e054406b815b0112029c09480cd02920c0c01d868518f5056e00f831304122e6417283951c0637dc1838261186905461dc8116824f045c0818645041219741dc80d6823b191418982090e56161208bc645062608244df801b09e2182c303888b0b32170c00d41038c8a0c4c4e7864506260824278860b0c0e13645e640cd819a0b2c1758c52819b39dc1838c60813f037411e401f803e027c2858178803f02e400f40c585b20c1c751401f813e06f400f40bd8116416c09140a3819a3a9463782d91d09007e04f8195013e022400f80a70556028c0ce85ef07fa16bc1d082f1041e02f41388421024634a40818253188e1ba463e40bd8d82027a051c09f0b5e1b04051809f0112007c18c86bd05ee1b0c2f783a1014e0bc409382dd1e0e192c1078f2902b6054405984f7040209e457b865f0361028e04f8089003e0c640538f0708aa022a016ce7905de315200fc01f0702027c04482f705ba0654062817909e2142c08e81171ffa406c0a087170cda0f24178825d048a060401a819d09ee0f9420580a30f5a1c7c0dd86730cfa19d405e802d165e314425c8bf484e34084143870a82f33ffc04f402d82f2001c7468ddb19f601847f2802c824708a463a82ef1d55007e04f8089014e007c13e850b1dd6074c091849d0192182c138427d803e0224053827d0247049c0e9820f00f6048a13ec09f0112029c107814103a6056c178812705ee0b74149819d0166065418c86c309ee1af413e429385ee19b40a8820e806b227c5c0865d15a1007e04482f1014e00d40e9801f041d06060c08c53062e31d20c0c007056e3a2a0a8c71704c9007e0c0809f0b5a029c17b859b0fd20544335901b067e142c08b866d087a0ffc1dd801f0b0e0c2c385854104c900d604f820f0282074c0c0815b0b5a049c17b82dd0b3600d43f481510cd6406c19f86bd09ee142c08b819d016610f41ff83bb0792007c2c3830b0e16150413ec0a30403080432e865b01ad08061f4839108160cdc3d486b50e96080459d40a384f22f540518b8484f3197432d8aee84cb094c63082cd18a5094e00382ef1ced09460f78e8a848f000c3b2803f189d03360668e7b05d6315a066c307019906c65e48551178d049e093809e833b0bec17b81e0831f063c0d8819d1819063e0c78d0e846308c4744830318b508c614b800718e5086666484fd0255081e16c8c4a81d303a42c841fb8be219b40a78e3481ff03fc00d41ef862e0b3475541ed860a057c2b141e38c06036c09241478bd2051c64b41cb98e60b6475441bb84521a520d6c72b0112180c00d41a78e1a006a0d1c68b03f5064617782cd185905fe0e580c7862e031a0bec3bb2101025e04b84fa82f3001c15b8cb082eb31e418b8c5a82e30be403741659de609f41a1402b805601ba07bce871d4e0b64638408581760212066cc65059631ba05ac0b5057d021626184b0807700ec1818297185900ee61880071bfd00be0028207005e09841268081010a033417780071c2e00ec6e58dfd0c12189c0f5851f194a384c78585e101ee38440ef85ff043219240b2875b0d8e0d72066c081061e308c6178c3b0c4a1b6c6168c390c1607ac28f8f0b17e230dc2f080cd186a03de2658666819b18a403482070bfe0864324875b021617943638230810b02043168085185e0b348168c2c810b18b41778007205a37f2040c08118620bbc706408185b60c0c617403b9c2a1b6c70b402f8c5e0014130824d005e308c2fd8c2d052e00fc3028c310e362fe432386070c1230d461c86db187630f401d86fb186d00ee103862300c219243b48771065a3382017c24d000e00bc2fd8dc8805f) (ReplayFast.packedGroup 6 0x3b0c30680030c163a0401f87c30eb6042c6f0864502523a8412f806902de047415a8106807700e401b8009012e183430586090c8a01140318baf0df60abc054803b0082017a01dcdf51c82393412f803a808304240a9825f008203dc3ad83530c4e08b20a9c6dd1c450426710825f014502a60318baf055e00e437d860d012e00dc00180090c16182432285d70bea02341a58fdb1eee229c123852f00aa042405487690eda1dbc7c287d9207a086c0bc8e5b1a8e3974313869b06b21b2a054c22b045e189c72e83511a99018e022860d012e00dc00180090c16182432285d70bea054c046834b114e091c054817d033a01846798d0300c6333a0cec007184d0186030800718d905f66ec8e8300c233e2054c7691f0a086c05487691f0a086c3b7903d02f2001c6214179863e31bc3aa8d0482a7025c3058645023a097c0ca411d9bfe0b3470641099ba6378c36e8de4808b17d430486070c16025c00480370c1a000c16e828b008a1d7c3c3875b0216175c3228263011a00e433f81091d060b347514109975e1bec15782e7021210246e9410982de3a9c72686dd1d490116022821701533fb472040398c1a025c01b80030012182c30386090c8a175c01c801f0152098c0468ec71d12379c7128ea9008a1d6c33f810b02f23b22083c2af175e3b02054c097006e182c32280a88073025c01b860b0c8a006c01c80a9849e412c05440ed823a37fa054c1cb1d1100e601b8009012e191401c405f9b9a05f412f8c26808b00fc3c1835f0f8638841458ec28083000c12380a30f8600f67208e4d00770b6462140398c1a000c30586090bae17d47448de71d9600fc10d875b021600e45d782af02de3aa4046823080730b1c7d78ec9021201846834037807200dc00d85af0c8a3fa42874039806e006c322850f0b32175c02f808d049e097c004860d0c16181c30485d90072021402281a7015225b401d90a512ea252401e804108020cdc16886b11722258a01ec7f312c203b401e40a98c8a00dc15c40458bb200e404280370036191402285d700be0234004860b0c0e1974386801b0a1e166412f803b214a07641728057007a010414c4039808a017c12f80090c1a181c3048039020e1ba446640398c8a00dc02f825f111a0c3c4b74037806e191401c870d02a500e601b805f014e191438785090172022201bc05f014e045402285d70c8a0234127825f00121834305841b006e04646fd8e4b0366395a01bc05f0012097c08d888d022a01142eb8645011a093c306860b0c0e18242fa8509033a06bc0d88039015232b467884b9052200da01cc1b3037635b464d8ce70c5212e414680390bf906ee18f828b042e035c45e875b09720b040858c9f13ce32220d9cdd51b221fb467b41b183be035c25c8cb8835f142420d811b1c1606bc145828d192106be06b865b053a07620cec8cd01ae3a7425c8c9d190e32dc65587ed193101162eb864500be02343038609033a3acc1668044833b1914303860b0012017c2eb808d0dd23944035c2cd1c8901066d381c501e900ee02080b700d600ea0adc70f023239aa0a9c6030a19045e358841880bf191408b904b0c8a1824305805f0012054c004860b0c8a056c61f82cd1881056e32286090c161ba402f4117801219142eb8853003e045c45381d3029302e41878940822f175c004864510a6007c28784b30c1a182c30485f502b6017c2fa81170291056e0ad805d00b6045c6eb415b80be045c17781bf1c7e364c0aac0310eba1f0a081c1031905045e003811700bd054e00382ef0dd238fa0a4c6e9187d045e166852718323d3462040b7817e02dc26e41039d3a0b6475d407380e60bbc0038e7c80e7319c1668c5a80bf017c62b82cd18c9017e17780071cf5015e6f882cd1be500f667582cd19d900ee0a98ff88013002402b803d02920934130860d0c0e182432288a7007617d40038c1d1852303463e803f0a4e10e43d9810b00c2008463d800b0df63202004c057007a05240ad824d04c2182432285f500e600fc831875b0ec61d1c3dd80071fb6229c01d852f0872149c1398c2b182240e4158800900bd01ce08b807300ae00f40a482610c1a1824322871b000e307c29388a7180e34440f3807e80e701cc08b864502a901ce039803d022e056c130860d0c1217d46108c83007e418c29387630f76040c21c407380e600f202bc03d00ae01ce322800680af00f408b81490e36056c130860d0c0e18242fa8bf717fa06745ff403d80e6045c0a4871b02b60934306860b0c0e191401e8cd719fa33a402d8127034a229c666403d80e6015c01e815b049a18343058607035e36646ee8031037e1d9c0418e930e4a1bec085800b0c4e279a0d7c1490c8a175c7bb815b0c1a182c0398057037e049c0a4807b1a66079c0a4807b007a045c38d864502aa3444187807e824f00c43ae8b7280e7045c0a4871b02b6093412e82610c1a182c3038645182e314c5fd828b0cfe31547c08baf114e01cc0938c0b03ce29ca01ec2610c16316c0d7811702921c6c0ad860d0c16366c0188b730ec640f467f81bf007906be30586071d3105260d8860b0292098462686450c0e18340ad81af1cee364c0188b730ec640f402d8261189a06fc04141b182b6181c3058261029206cc629860918ae06c433f8c550df61b6c62c41b38c8a0bba0d8c14904c2)) (q (ReplayFast.packedGroup 6 0x25c03a82e50a4207cc2b64075812e105c21281690a91007604b800f00aa08d400981990266007202ccf3f036219a200ec00f049a093c0ea4005801e015411a80130486093403c824f0336025c00d801f000a00740cc81330e1e37ec68f90c7063a386461e8059039a132202cc01b003e003c1218005006204bc39380591f0a01d471a40598126003a00ec00f0486006c00f800500aa004c03c824f03361c3c61e8d4500b200c4041801d0e4e3e1403a8e3501273cfc367863a80eb196432e8fc480ab003c03c824f0c623db40a780750125004e0078243049a000c03c824f033618c400d801f0026191c3878f6d029e337461e8dfb00aa001483a81551c75024e00d801f024203742f888e280f3003c126807880271c3c009407980f2149400d4079801e093c3188f6d00f2074a01cc01b003e0f8406d8ef10249003e007801b0066000c055864700c61784315833d0e0610b43874033814e006a00ec097060a07c42b1400f812e006c00f800f0066007402d860307b6095c1ce83a30752078c04485f10cda024c18284190072158c26481ed03ae0fbc0708be506020f446a0813301d640cc061881e8127006c30185f107460e7404b86ef0126162c2bc85971e9e0fe429584db0af6030c1ea83ef01f5024e00d8603075202242b58561010f1bbc00d86030cda17c41d1839d0702007c04386f11012203c3c7832f09aa0f8c2aa8e3117ce0f4c14181b8810f1ac404384e706da0c2202dc3a301d100e620c82e10b210076019801b003e1c3c00e81fb029e009e00d801f187a037409581210e36141c1778e18803b003c00e860704ae009a00ec01b003e036c00e4033801e006c12b82df001e095c019801b003e00e420c805b01320b94002870f1c6a17c414880dd1959016e04b8039060a000c00780330036007c46583f311660ea42b184b702be07fc30183db0be2027c04e82d1078e029407e86a11ed6185c6ac4039801e006c01c805b0e1e232c45983a9084a05f42de405b812e105c00183810c7e016c2de83a1074e109427381170026152436488f30f321bb2009c4010025016e00d81ff012e105c0fb83f08073003c12b80030066006c00f865d012638d46e28289198e32046f782af0036007c01c86470c5618bc16a8113031900e6018805b00721c9c3928f85021605bc1178eb70b9a189c2fd821b00163a641889007037e04c477140938036007c32e83d50006003c019863f012e100438788b30752103c04e80a50c8e027c18682d305a20f1c04988b51b1219cc37f86a704f602242c4818f0b16012437b812b102213c480b409f8006003c00d870f0752027400f80a511960f1404f85190d9a1af4354409f801e00cc00d870f075222cc04b8161032606b40df8c0c813b190c2dd833c8067181c00d801f006e08dc2f390a901be08f4323400f801e181c019809d006f039401b409d8066006c00f8263001e181c15082370bce214c11e90a8806f006c00f86cf014900ce019801b003e098c0078607006e0a8423a821f0256048439e871b0e1e03a404e823d02c6027c08c837703a63e641fe836f0535027e00d801f1cda37ec1598dd4813b1c3c3238063018a18ac7cc8376806f003c072866d0036007c04f88528067006c00f8263001e03fc33680e500a6214c1d8823c804f006c7e88277004d003e00d801f04c6006c00f860d0066003c06f812b027209a401b864700c618ac38240378036007c06f8036801f006c0198203001d014e835801a801f00cc30680970036007c0298227001e003404e80d904d204847c0810d10f2054c38780cc82a70fcc07640338036007c0ae803307ee10541eb8153041d00ce0ae863f0be2006c00f870f033a37bc71a8c810dce08940ec84fb07e2165c29f88110f9a1c7c07786f909ea00cc3b3868e82bb03fc00d870f08ea198400d801f07fa07e41f080db02ba0aa42be819704ee21020d9c191000e30ba0d8c8030e09021e04b8086835f007c06d884e8153025c054856c834f025c00d801f02c20bca0cec66d0be239aa0c6cc811d8e0bac75b4183856e383a0bec41909ce0e141f141799de207e20a9c26304d6013c3cd4129900a0a9c30890a8823b0adc1528c30821330cc1818e1a820f0adc0038e9082070c0c16d8297189903c6276818320961b54253406380061fe200ac0150036018c07889a8802b040c00a89a88207006c083895520c2039c852859f131a040c4b541078036079407841038206101400d83e5133a0a3c044823905ca006c7928211138d040e34889c681ef018c00d80f700c6259c255806f003607dc4a480e7031a21f207bc1c5126103b600187be81a7071400d40cd8d7a185c08140c59cae081c72540a982be1482051c11b03b9025e069801a810f1abc03f40698cda17cc00440638e56006a030c0cd0251017e2cd85b10419011602890d4808300ec24c803f8c5600f60018646807702ac6ba8008807300c404340379a721c3a004c1ef04a20bb473b4003812e00dc30586450006412c1278607025209240768039001203dc37d867f018a31b2004c097006e182430586450006412c12780a300121b7401e40038072183404b80370006002430586070c1219142eb803b1cb23a047618de1007e1f0c3ad810b008202341a58c6b1a02421c03086fb001501060048097006e181c01d8e590c12) (ReplayFast.packedGroup 6 0x18f4133804f0122089a00bc0b11eee029c0e983a9074e0e040a080b1003e005c006807d04ce084c793818108a6022c02d8091044e13dc0f080350bb20f2c18084b1064a16243c8878d0a2a1f3c3d5820b05ca03cc06b86b50052164c29640b1814e032400e801f1e4e09b41d085eb003e00747938267003a007c21e804d024202c407181230d1219fc75682ef18ed015605b82db00a902de72082cd1c9902d600486891d620b347484039862e00e2055ccef062e33aa000c29f000102a61208000814b40dc000405f80be0002051c1bd0001010e021800081431fa4000409f9ec6000204ec33f0001026e073800081331b4c0004097a05e0002049d01b000102461dc8000811f3ff4000408b8b5a0002043c70d0001020e285800080f3142400040778b92000203ac5c5000101c62e1800080cb1704000405d8b7e000202dc59b000101662cc800080ab0a5c71f4053856e0c5c616403b8c9a04b201cc0010a12007c6ba80651c0619f470240378b5e0002019c0010b5e00c620080ec804f00040de8088803b1284045401b838206fc60440058e560006002801b0b1e001400088a10579001600e8001033600141d58660804718d4007c0371eed001600e800103360fdc01185b3001e0f6404b801b01b6180c8458f47044220ac7b4814711761ffc00780010336001400d801f02ce10b42bb888501560b1200ec01d001e006c10e80db006500760188027003a003c1ee80050036007c06d821d073240540c281450cae055c1908611012222147ac84a1000a02f201bc01f00e201da019c031001e0f7400d801f10e60a9a018c00f0036007c06f8f0107863bd4007801b003e037c7808e690062003c000819b000a025c387839702c2064c0d388671aaa09a43468d4e8063003c417801a804f003c13a801b003e0dd200ec0c1001f00c400d800f003a026445980010336025c01981ff003e0fcc84181ed0c0619b4013903310d2185c264800103360fec197900f0285009e00080050036007c6a88d4104521a0c6ab80ab0df6063c00590c10db23562011c2bd0001007600d8037018600c401186030cda007c1f990830066000401380390076162c0ed801d01c2204408787790ffa092c137403b8066006c00f80230c0619b401883f32106255c86080551c6100e600d8023006200dc301866d003e0fcc84180330076255c01c868d2182014c02ac3a30c2d014e336801b00660004761811b037e31f201cc00507461af401c403b8036008c301866d0066000400281db007606d4692403b8046006c0ed86030cda0f6c01980010d1a00ec0518053037e3012029c1b5000100ee0198001036a348a01bc023003600c400f83f32106422c7a78381006d00e630b8ecc803b006c011860300661bdc328818707aa007201bc58b028200c41f9801b1166000400d856b0aaa21a41be84d4804700cc018800f0002001400d80ef03ea008c33684fb08021cc42cb84f5095220443e684b5097e10bc06180391142358c2d980a90e1e00dc3838d5d1d8e08a42a0803b094100e6007802309f6165c07784a903ea1cc437780970a42075c404854502020daa011c0010336006c101800f0046228409f4037801e006c00f870f07e20014000819b023200cc0188ed11cca38b466082891b7e08fc30980368067003c00d85f10c0618dc0ec40318062009c01982e100a602d2019c0310036007c1fb908300b600c400d8603004e025c1b080310036007c30185f10cda0fdc8418027000200cc2c285970b1e021c1d18387070a0c22019c3d5000a006c00f8e270002025c33a81b70a56028411481a5015630d2018c027001e006c00f81d9029e0cc4387865d1c6a070c6cb80ee804f007400783f10002006c0be858f08490076007805307e1003e04b8001001e15ac03f400f83ee00060008089001e0c5400d400f800212dc2de865d001e140417280970ba60fa408c86530b2a155a000c005012e006c00f800119963c142ce80dd1de21ddc13f814b003a009c09088b503862ebc2208227016e0ed2013c01b0eee052c77880dd0b3a026c01380cf038619c200ec0011996003c00e40278eee052c782808f022a04d2000c00f000a006c00f8001004e17c4336870f1c6a3b7c3418ed0804f0004007801b12f20076002801b003e1c3c30b86bd01a23b5c3418ee68003001400d801f000214941f080db109a06bc053850d025218d425040018cda17c4007801b003e0dfc33685f1001e001400d814f014e0abc00e870f1da232040d18ec70a1a000439387250e523e14085875708b208146f782e5047e10641fc840d1b8a2ee40bd401d801e001400d84230802029c00f826b046a0b24058851701aa032c4118660801f006c3018255011100160078005049a10ac00d4005800a0074007824d0cc100160188053001e0934002801b040617c4336815a803b003c119801d0062053c007824f0036007c387802703f500c60078243007100762c7801a800b003c3188005007a08cc002801b003e10a40078243003a00e40a7401d801e093400d870f048600cc0cd801f022230f46fd803100021c9c7c287c31c7641d43718e3c802706cc0c88dfc800b006c12a800f049e006c12682430e1e00146c881cd06ed001603c8013000a01d402a8401001e000c127819b218e00746098d4b00ba049c02c8d5c80eb))) (q (q (ReplayFast.packedGroup 6 0x34809802f099e002c32e804912bd003e001800900ee0522004c003001201bc014804a801300dc7788043080a0044007827108020024003400f806e000c02184051de20044064801d01a6003a008c0371fb60042009c0371de2010c202802100ce008c00d80118056004401880030fe60bf40094011800600dc02c860b006600443f982fd05860202015c5e30079006e01b802100ce008c02c80c9003a13042c4813b0a3a176c00d8440804700840338023054600ac0318034805700dc02c8589098201c2011c00300da00840338023006a011c01480ae8047000c01f80390055008600180371de2010c20280f705ca00b4010807700da02bc69880470046150c0b9800300863bc407b82e502fe096c82382d68047000c0218ef101ee0b9420280630daa01040bf4021800600dc02184051de203dc172802d00b20084031853d008a0322010c0030086008401f80c9003a02a40114021806e000c0218ef101ee0b942028f9f05fa00ec009803d09d618c4010402d800600dc02c845b00f6229c29d8f771aca06ac3568a5105fa013401685890982014a026c00300ee36ba025c0030abe4222024c1f7128d010e0028042808b0b0c00e40438006010c0f489388087000c0694023801e022c02e8022805f016c78a4021805e098a001c0030041010612d80f50095003e2668093011e0f7c1424007800e003a011c00700de0bfc0118088805700ac07c4035806a000c0b84039806e3ed2016c11d021100a60538027800a034a011c059006e01d2010c037013d007e2cb859313a9005e00f80170111007e278801509ea272402d80970aa601ba00bc4f1014200aa007c2fd0fe6014a005c00f002e002c03090d500370134028808e802f003c005801718c231ac1748c74802f005c15682eb1d55005e75e82f51d41003e0058123001609940f58045011d002e005842f00520602005c01f0452006c0118017209637a402c800706063af4260800f00160084033806f0a6a3542010c52f0116162429d8d5106b200843b68749033e1b6c69287fb1d99005e00b8023845200a4745401f8036007c01183031d01008e001850e803f10f40068f770bae10ea00dc22918a631d400bc60b02d63dfa007c05909820542004c45508a6175c0b54007800e028c00180a4800f001c0018009004e003c317809d0382098402a400f807a001a004c0070006029c014809c800f000c10a80a70091000e0418003007e02cc00180070006020c03c80730876002401680a7004e098400780170cfe070472840178382394a007c1c1001e19fc035400f859a391a004c003010601e4039843b003e004c13080a700ae07040134007802e007c66d871b0241000e041800920961114059803900f201cc21d8017003e001c7138ca91c02003c0298dcf097218d408a90d7000602ac71481c9004e0aec1398b28800f002422280b30072020c03c80730876005c00f8023010a0174032800f082217840b680070006010a003c1810cfe3a340038c76801302cc041807900e610ec00f801d001202c40bf8027016a0624043801a8073020c03c80730876013c041803900d201040c040698d12020c00f8023018d00e6041801f007219f434483171c0900e60418009030201a401c40859da2021433e86891c6d0216769867f1c5901ce2eb80790106003c01e80b1009302e40134023802e020c011403b80760bbc0c1403b985e0bb4619400f802e020c00740178106005c056811b011600ec7ed805d00e500ee00b805d0075005e00b8065015a046c0418049005201ca024c065007702b408d8083020e05d200bc017010a178408d80ad010600ec01e801c807702142f085d900f22a8c00f811b007602ec05680830bba114c03d82950ff206040298049016e0222024c11b0091005e00b80b3010600f400f862b0c5e02b408d8013005b099433f808d059a00b200dc0790122025200bc017004e02cc2c480ad0236020c00f818100a6007400d80672042012633f81a88037020c056811b003a412c03c8137004e007c29d81cf0092056400d81cf0672099a00bc0b3015a046c03c8083003a02f422990210bae17840c58016817b020c03c80b781e2005a059c09100f219b2056c07901063322027c0ad01663ecc287803501420412025c04f0095014e0298e01000e30ca059c0910cd902b643b803c814b3e1c21d84fd087a175c42c80c8813b040c0ca4095816617cc0fb81e0811b00b40038c6280fb0b8c4a54077813a01da027c04f059a390a027c445059e013a03bc0a700fa01da025c04b1c9d01a618b86831d25000e00180a500d202b412d81a1011a3e2416b40698006029412d80ad012a029c08f80d303a21134034409d810e0272052c0a7014a0ea406940a5884e027605380d2800702b400186470c5e018c2f1826104b2097c05380d302ca1ae404e86e31fc60cda04ecfe31d7101f604e80590a1d012e18b8e3e806b012c15280348097012c16d82971ce9012e0258e7e809f0bb471f404b859a3a7a01ac2ed062e39ca014c62f0079009601e806310b5005e01280170ae90096053801f004a086410a4025814e02c401481c71b5601ec1d3801f20963ddc03382670bae022c0bb853b0e8a0094113804b011d009600f821f029a009409080bf014a08ea014c01f1cbd005e05880a7003e074c1d380170bae) (ReplayFast.packedGroup 3 0xecc1f4878f0022253c4cf809b0652261a008c003000e00542af806f0d5a005c39a400f8006001c0058089002a007c004813d01ee07dc2b5800100fd00360018007001602241ca81fd00290026004800b800602a2004c007011207dc001895f0006002400080f68013000c0038089072a101400a828105ca197c02f866d0136429435e8fe31c62399c6db8ecf00720eaa003c0370132000c0138003001e3bc400480f700260094003801d0192132c005865d0019001e0018007001e3bc407b800d0cba002c1a780e510b1003600180b9128d001e001800f1de2002407b8013004a010c2028215000e06ac7bb834b0032)) (q (ReplayFast.packedGroup 1 0x22400482e501ee003400081f7129d0036001800700120b9407b800b011205e400081f700f90026001800f000e002c044801500120f3c432800d101e) (ReplayFast.packedGroup 0 0x1400180070002034c0f480888003000c00780070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29031 : (runProg 6 (evenMask 217) (s29031,get4 s29031 0) p29031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h60 h64 h78 h80 h84 h103 h106 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4958 u103 103),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6748,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2530 49),Z7646,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z141,Z4212,Z141,Z141⟩,⟨Z1095,Z5236,Z1095,Z1095⟩,⟨(R u44 Z1836 44),(R Z6877 u64 64),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2846 56),Z7743,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z340,Z4572,Z340,Z340⟩,⟨(R u29 Z1255 29),Z5509,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2044 56),Z7147,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 Z3246 127)⟩,⟨⟨Z547,(R Z4820 u8 8),Z547,Z547⟩,⟨Z1413,(R Z5678 u126 126),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z7511 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3983 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z922 84),Z4980,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6805 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z7664,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4322,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1140,(R Z5270 u106 106),Z1140,Z1140⟩,⟨(R Z1868 u108 108),Z6971,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2928 113),Z7771,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4666 u106 106) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1323,(R Z5544 u106 106),Z1323,Z1323⟩,⟨(R u44 Z2140 44),Z7243,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3339⟩,⟨⟨Z568,(R Z4843 u8 8),Z568,Z568⟩,⟨(R u84 Z1447 84),(R (R Z5725 u103 103) u106 106),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2383 45),Z7534,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4019 u8 8) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),(R Z5004 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1762 u106 106),Z6830,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7689,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z244 u77 77),Z4426,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1177,Z5426,Z1177,Z1177⟩,⟨Z1951,(R Z7026 u64 64),Z1951,Z1951⟩,⟨(R (R Z2997 u106 106) u126 126),Z7808,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z459,(R (R Z4744 u8 8) u106 106),Z459,Z459⟩,⟨Z1354,(R Z5579 u126 126),Z1354,Z1354⟩,⟨Z2235,Z7338,Z2235,Z2235⟩,Z3405⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4869 u8 8) u106 106),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1489 93),Z5774,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2475,Z7558,Z2475,Z2475⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4070,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1035 84),(R (R Z5034 u103 103) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u44 Z1820 44),Z6851,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2754,Z7720,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z290 78),(R Z4523 u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u56 Z1205 56),(R Z5462 u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1983,Z7091,Z1983,Z1983⟩,⟨(R u60 Z3061 60),Z7846,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z519,(R Z4799 u8 8),Z519,Z519⟩,⟨Z1390,Z5612,Z1390,Z1390⟩,⟨(R u44 Z2253 44),Z7490,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3493⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4924,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6089,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2511 113),Z7607,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4964 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1623 16),Z6768,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),Z7650,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4222 u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1107,(R Z5240 u106 106),Z1107,Z1107⟩,⟨Z1847,(R Z6900 u64 64),Z1847,Z1847⟩,⟨(R u56 Z2853 56),(R Z7747 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4592 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1292 93),Z5515,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,Z7160,Z2071,Z2071⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z555,(R Z4827 u8 8),Z555,Z555⟩,⟨Z1419,Z5693,Z1419,Z1419⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7516,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3992 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R Z4984 u106 106),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6813,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z7674,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,Z4331,Z185,Z185⟩,⟨Z1145,(R Z5278 u106 106),Z1145,Z1145⟩,⟨(R u45 Z1873 45),Z6976,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2942 u125 125),(R Z7775 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4702 u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1330,(R Z5552 u106 106),Z1330,Z1330⟩,⟨(R u44 Z2151 44),Z7285,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3353⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4850 u8 8),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u84 Z1456 84),(R (R Z5736 u106 106) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2395 45),(R Z7538 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4024 u8 8) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1022 84),(R Z5010 u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1771,Z6836,Z1771,Z1771⟩,⟨(R u49 Z2682 49),Z7694,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4451,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1187,Z5437,Z1187,Z1187⟩,⟨Z1961,Z7039,Z1961,Z1961⟩,⟨(R u60 Z3009 60),(R Z7814 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4769 u8 8),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1358,(R Z5596 u126 126),Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z7354,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3427⟩,⟨⟨Z599,(R (R (R Z4876 u8 8) u103 103) u106 106),Z599,Z599⟩,⟨Z1500,(R Z5790 u103 103),Z1500,Z1500⟩,⟨(R (R Z2486 u80 80) u108 108),Z7568,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1039 84),Z5042,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1824,Z6857,Z1824,Z1824⟩,⟨(R (R Z2782 u120 120) u126 126),Z7725,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z300,Z4534,Z300,Z300⟩,⟨(R u84 Z1228 84),Z5467,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1994,Z7097,Z1994,Z1994⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7852 u64 64),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z531,(R Z4803 u8 8),Z531,Z531⟩,⟨Z1396,(R (R Z5625 u103 103) u106 106),Z1396,Z1396⟩,⟨(R u44 Z2257 44),Z7497,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3500⟩,⟨⟨Z750,Z4928,Z750,Z750⟩,⟨(R u29 Z1556 29),Z6681,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z7618,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4969,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1647,Z6776,Z1647,Z1647⟩,⟨(R u113 Z2554 113),Z7655,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4234,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1114,Z5249,Z1114,Z1114⟩,⟨Z1854,Z6949,Z1854,Z1854⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7758 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z382,(R Z4614 u126 126),Z382,Z382⟩,⟨Z1307,(R Z5525 u106 106),Z1307,Z1307⟩,⟨(R (R Z2080 u103 103) u120 120),Z7202,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3317⟩,⟨⟨Z560,(R (R Z4831 u8 8) u106 106),Z560,Z560⟩,⟨(R u60 Z1426 60),(R Z5710 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),(R Z7521 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4002 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z960 u20 20),Z4991,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1723,Z6821,Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z7679,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z4350,Z194,Z194⟩,⟨Z1154,(R Z5292 u106 106),Z1154,Z1154⟩,⟨(R Z1920 u103 103),Z6995,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2959 60),(R Z7786 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z429,(R Z4736 u8 8),Z429,Z429⟩,⟨Z1336,(R (R Z5559 u103 103) u106 106),Z1336,Z1336⟩,⟨(R u44 Z2197 44),Z7309,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3366⟩,⟨⟨(R u16 Z576 16),(R (R Z4857 u8 8) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1472 29),Z5755,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2412 109),Z7543,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4042 u8 8) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1026 84),Z5015,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1800,Z6842,Z1800,Z1800⟩,⟨(R u113 Z2720 113),Z7700,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4506 u126 126),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1195,Z5445,Z1195,Z1195⟩,⟨Z1968,Z7082,Z1968,Z1968⟩,⟨(R u127 Z3042 127),(R Z7836 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4773 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1368,(R Z5601 u106 106),Z1368,Z1368⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7383,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3467⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4883 u8 8) u106 106),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z5802,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),Z7575,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6861,Z1828,Z1828⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7731 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4547 u126 126),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u84 Z1233 84),(R Z5474 u106 106),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2030,(R Z7117 u64 64),Z2030,Z2030⟩,(R Z3179 u64 64)⟩,⟨⟨Z537,(R Z4807 u8 8),Z537,Z537⟩,⟨Z1403,(R Z5645 u126 126),Z1403,Z1403⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7502,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3506⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4932,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z6719,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z7633,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z906 u20 20),Z4973,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1656 u80 80),Z6797,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2558 113),(R Z7659 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4247 u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1121,Z5259,Z1121,Z1121⟩,⟨Z1863,Z6956,Z1863,Z1863⟩,⟨Z2893,(R Z7762 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z391,(R Z4632 u103 103),Z391,Z391⟩,⟨Z1316,(R Z5535 u106 106),Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z7207,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3321⟩,⟨⟨Z564,(R Z4838 u8 8),Z564,Z564⟩,⟨(R u84 Z1441 84),(R Z5717 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2357 109),Z7526,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4012 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z970 84),Z4997,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1737,Z6826,Z1737,Z1737⟩,⟨(R u113 Z2615 113),Z7685,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4364 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1165,(R Z5305 u126 126),Z1165,Z1165⟩,⟨Z1943,(R Z7008 u64 64),Z1943,Z1943⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7794,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4740 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R Z5567 u106 106),Z1347,Z1347⟩,⟨Z2229,Z7314,Z2229,Z2229⟩,Z3376⟩,⟨⟨(R u44 Z580 44),(R Z4862 u8 8),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1483 29),(R Z5763 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,Z7553,Z2435,Z2435⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4056,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1031 84),Z5024,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1815,Z6846,Z1815,Z1815⟩,⟨(R u56 Z2745 56),Z7707,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z286,Z4518,Z286,Z286⟩,⟨Z1199,Z5455,Z1199,Z1199⟩,⟨Z1973,Z7086,Z1973,Z1973⟩,⟨(R u60 Z3054 60),(R Z7842 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4777 u8 8) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1380,Z5608,Z1380,Z1380⟩,⟨(R u44 Z2249 44),Z7389,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3472⟩,⟨⟨(R u78 Z714 78),(R (R Z4892 u8 8) u126 126),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1528 93),(R Z5838 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z7589,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4114 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z5217,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1832 44),(R Z6873 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u127 Z2831 127),Z7737,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z329,(R Z4559 u103 103),Z329,Z329⟩,⟨Z1241,(R Z5489 u106 106),Z1241,Z1241⟩,⟨(R u56 Z2036 56),Z7129,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3183⟩,⟨⟨Z543,(R Z4815 u8 8),Z543,Z543⟩,⟨Z1409,(R Z5664 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z7507,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3531⟩,⟨⟨(R u16 Z784 16),Z4954,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),Z6736,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z7640,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R Z4959 u106 106),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6753,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2531 49),Z7647,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4215,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1096,Z5237,Z1096,Z1096⟩,⟨Z1837,(R Z6882 u64 64),Z1837,Z1837⟩,⟨(R u56 Z2847 56),Z7744,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z343,(R Z4583 u126 126),Z343,Z343⟩,⟨(R u93 Z1281 93),Z5510,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2052 u8 8),Z7148,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z548,(R Z4821 u8 8),Z548,Z548⟩,⟨Z1414,(R Z5682 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z7512,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3984 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z923 84),Z4981,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6806,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z7665,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z4326,Z182,Z182⟩,⟨Z1142,Z5271,Z1142,Z1142⟩,⟨(R Z1869 u108 108),Z6972,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2933 113),Z7772,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4667 u106 106) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1327,Z5545,Z1327,Z1327⟩,⟨Z2144,Z7267,Z2144,Z2144⟩,Z3341⟩,⟨⟨(R u44 Z569 44),(R Z4844 u8 8),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u84 Z1450 84),(R Z5727 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2384 45),Z7535,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4020 u8 8) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),(R Z5005 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1763 u106 106),Z6831,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u84 Z2664 84),Z7691,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z247,Z4431,Z247,Z247⟩,⟨Z1180,Z5432,Z1180,Z1180⟩,⟨Z1954,Z7028,Z1954,Z1954⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7809,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z475,(R Z4745 u8 8),Z475,Z475⟩,⟨Z1355,Z5587,Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z7340,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3413⟩,⟨⟨(R u44 Z585 44),(R Z4870 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1490 93),(R Z5777 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7559,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4078,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1036 84),(R Z5036 u106 106),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1821,Z6852,Z1821,Z1821⟩,⟨Z2770,Z7721,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z291 78),(R Z4527 u106 106),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u56 Z1210 56),Z5464,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1984,Z7092,Z1984,Z1984⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7847 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z522,(R Z4800 u8 8),Z522,Z522⟩,⟨Z1391,(R Z5615 u126 126),Z1391,Z1391⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7492,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3495⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4925,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1553,Z6473,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z7609,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4966,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u64 64),Z6769,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),(R Z7651 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4227 u106 106),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1108,Z5242,Z1108,Z1108⟩,⟨Z1848,Z6918,Z1848,Z1848⟩,⟨(R u56 Z2856 56),Z7754,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4595 u106 106),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1293 93),Z5516,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2074,Z7163,Z2074,Z2074⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z556,(R Z4828 u8 8),Z556,Z556⟩,⟨(R u60 Z1420 60),(R Z5700 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z7517,Z2329,Z2329⟩,Z3563⟩⟩,⟨⟨⟨Z35,(R Z3994 u8 8),Z35,Z35⟩,⟨(R Z957 u20 20),Z4985,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6815,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z7675,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4334,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1146,Z5280,Z1146,Z1146⟩,⟨(R u45 Z1886 45),Z6979,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2946,Z7782,Z2946,Z2946⟩⟩,⟨⟨(R Z405 u80 80),(R Z4703 u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1332,Z5553,Z1332,Z1332⟩,⟨Z2156,(R Z7291 u64 64),Z2156,Z2156⟩,Z3355⟩,⟨⟨Z573,(R (R Z4852 u8 8) u106 106),Z573,Z573⟩,⟨(R Z1462 u124 124),Z5738,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2397 45),Z7540,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4027 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1023 84),Z5012,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1787,(R Z6838 u64 64),Z1787,Z1787⟩,⟨(R u113 Z2708 113),(R Z7696 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4452,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1190,Z5438,Z1190,Z1190⟩,⟨Z1962,Z7054,Z1962,Z1962⟩,⟨(R Z3025 u63 63),(R Z7816 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4770 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1359,Z5598,Z1359,Z1359⟩,⟨(R Z2240 u108 108),(R Z7369 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3460⟩,⟨⟨Z605,(R (R Z4877 u8 8) u103 103),Z605,Z605⟩,⟨(R u29 Z1501 29),(R Z5791 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7569,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4090 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1040 84),(R Z5045 u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1825,Z6858,Z1825,Z1825⟩,⟨(R Z2783 u120 120),(R Z7726 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z314,Z4535,Z314,Z314⟩,⟨Z1229,Z5468,Z1229,Z1229⟩,⟨Z1996,Z7108,Z1996,Z1996⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z533,(R Z4804 u8 8),Z533,Z533⟩,⟨Z1400,(R Z5626 u103 103),Z1400,Z1400⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7499,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3501⟩,⟨⟨Z767,(R Z4929 u103 103),Z767,Z767⟩,⟨(R u29 Z1564 29),Z6683,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z7624,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4970,Z883,Z883⟩,⟨Z1650,(R Z6778 u64 64),Z1650,Z1650⟩,⟨(R u113 Z2555 113),Z7656,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z174,Z4235,Z174,Z174⟩,⟨Z1117,(R Z5251 u106 106),Z1117,Z1117⟩,⟨Z1856,Z6950,Z1856,Z1856⟩,⟨(R (R u56 Z2864 56) u64 64),Z7759,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z383,(R Z4616 u126 126),Z383,Z383⟩,⟨Z1309,Z5527,Z1309,Z1309⟩,⟨(R (R Z2081 u103 103) u120 120),Z7203,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3318⟩,⟨⟨Z561,(R Z4832 u8 8),Z561,Z561⟩,⟨(R u60 Z1429 60),Z5711,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),Z7522,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4006 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z967 84),Z4992,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1734,Z6823,Z1734,Z1734⟩,⟨(R u113 Z2612 113),Z7680,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4352,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,(R Z5293 u106 106),Z1155,Z1155⟩,⟨Z1924,Z7001,Z1924,Z1924⟩,⟨(R u60 Z2961 60),Z7788,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4737 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5560 u103 103),Z1341,Z1341⟩,⟨(R u44 Z2198 44),Z7310,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3372⟩,⟨⟨(R u16 Z577 16),(R Z4859 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1473 29),Z5756,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7544,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4043 u8 8) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1028 84),Z5016,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1812 u103 103),Z6843,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2726 113),Z7701,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z282 78),Z4514,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1196,Z5449,Z1196,Z1196⟩,⟨Z1969,Z7083,Z1969,Z1969⟩,⟨(R u127 Z3043 127),(R Z7839 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4774 u8 8),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1369,Z5602,Z1369,Z1369⟩,⟨(R u44 Z2246 44),Z7385,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3469⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4884 u8 8) u106 106),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1507 29),(R Z5809 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z7580,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z5212,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1829 44),(R Z6862 u64 64),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2787,Z7733,Z2787,Z2787⟩⟩,⟨⟨(R Z323 u8 8),(R Z4548 u126 126),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1235,Z5476,Z1235,Z1235⟩,⟨Z2032,Z7120,Z2032,Z2032⟩,(R Z3180 u64 64)⟩,⟨⟨Z539,(R Z4808 u8 8),Z539,Z539⟩,⟨Z1406,Z5653,Z1406,Z1406⟩,⟨(R u44 Z2264 44),Z7503,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3527⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4935 u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z6723,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z7634,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z907 u20 20),Z4974,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1657 u80 80),Z6798,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2576 49),Z7661,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z178,(R Z4248 u126 126),Z178,Z178⟩,⟨Z1128,(R Z5261 u106 106),Z1128,Z1128⟩,⟨(R Z1865 u108 108),(R Z6958 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2895 49),(R Z7765 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z392,(R Z4651 u106 106),Z392,Z392⟩,⟨Z1318,Z5536,Z1318,Z1318⟩,⟨(R u109 Z2122 109),Z7209,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3328⟩,⟨⟨Z565,(R Z4839 u8 8),Z565,Z565⟩,⟨Z1442,(R Z5718 u106 106),Z1442,Z1442⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7530 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4013 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z5000 u126 126),Z988,Z988⟩,⟨(R Z1759 u106 106),Z6827,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2616 113),(R Z7686 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5418,Z1167,Z1167⟩,⟨Z1945,Z7011,Z1945,Z1945⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7795 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4741 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R (R Z5570 u106 106) u126 126),Z1349,Z1349⟩,⟨Z2230,Z7316,Z2230,Z2230⟩,Z3378⟩,⟨⟨(R u44 Z581 44),(R Z4863 u8 8),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1484 93),(R (R Z5766 u103 103) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7554,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1032 84),(R Z5027 u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1817 u103 103),(R Z6847 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2748 56),Z7709,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 Z287 78),Z4519,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1200,(R Z5456 u103 103),Z1200,Z1200⟩,⟨Z1974,Z7087,Z1974,Z1974⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7843,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z512,(R Z4778 u8 8),Z512,Z512⟩,⟨Z1382,(R Z5609 u103 103),Z1382,Z1382⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7390,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3488⟩,⟨⟨(R u78 Z715 78),(R (R Z4896 u8 8) u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5841 u106 106) u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2508 113),Z7591,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4194,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R Z5220 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1833 44),Z6874,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7738,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z331,(R Z4560 u103 103),Z331,Z331⟩,⟨(R u84 Z1244 84),(R (R Z5492 u106 106) u126 126),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u56 Z2038 56),Z7131,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u127 Z3242 127)⟩,⟨⟨Z544,(R Z4816 u8 8),Z544,Z544⟩,⟨Z1410,Z5667,Z1410,Z1410⟩,⟨(R u45 Z2312 45),Z7508,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3534⟩,⟨⟨(R u16 Z787 16),Z4955,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1591 93),Z6738,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),(R Z7642 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4960,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1606,Z6759,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z7648,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z163 u8 8),Z4218,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1101,Z5238,Z1101,Z1101⟩,⟨(R u44 Z1838 44),Z6887,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2850 56),Z7745,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4584 u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1286 93),Z5511,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z7149,Z2067,Z2067⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z550,(R (R Z4824 u8 8) u126 126),Z550,Z550⟩,⟨Z1416,(R (R Z5685 u103 103) u126 126),Z1416,Z1416⟩,⟨(R u109 Z2319 109),Z7513,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4982,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6808,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7666 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4327,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1143,Z5272,Z1143,Z1143⟩,⟨(R Z1870 u108 108),Z6973,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2934 113),Z7773,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z402,Z4675,Z402,Z402⟩,⟨Z1328,Z5546,Z1328,Z1328⟩,⟨Z2145,Z7278,Z2145,Z2145⟩,Z3351⟩,⟨⟨(R u16 Z570 16),(R (R Z4847 u8 8) u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1451,(R Z5732 u106 106),Z1451,Z1451⟩,⟨(R u45 Z2386 45),Z7536,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4022 u8 8) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),Z5006,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1765,Z6833,Z1765,Z1765⟩,⟨(R u84 Z2670 84),Z7692,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4442 u106 106),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1181,Z5433,Z1181,Z1181⟩,⟨Z1957,Z7029,Z1957,Z1957⟩,⟨Z2999,Z7810,Z2999,Z2999⟩⟩,⟨⟨(R Z480 u14 14),(R Z4746 u8 8),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1356,Z5588,Z1356,Z1356⟩,⟨(R Z2237 u108 108),(R Z7342 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3417⟩,⟨⟨Z593,(R Z4871 u8 8),Z593,Z593⟩,⟨(R u93 Z1493 93),(R Z5781 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7560 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1037 84),(R Z5037 u106 106),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1822,Z6853,Z1822,Z1822⟩,⟨Z2779,(R Z7722 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u78 Z293 78),(R Z4528 u106 106),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u56 Z1216 56),(R Z5465 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1987,Z7093,Z1987,Z1987⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7848 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z524,(R Z4801 u8 8),Z524,Z524⟩,⟨Z1394,Z5620,Z1394,Z1394⟩,⟨(R u44 Z2255 44),Z7493,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3496⟩,⟨⟨Z724,Z4926,Z724,Z724⟩,⟨(R u29 Z1554 29),Z6475,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z7610,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4967,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1643,Z6774,Z1643,Z1643⟩,⟨(R u113 Z2552 113),Z7652,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4228 u106 106),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1111,(R Z5245 u126 126),Z1111,Z1111⟩,⟨Z1850,Z6947,Z1850,Z1850⟩,⟨(R u56 Z2859 56),Z7755,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4602,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),(R Z5519 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7165,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u127 Z3300 127)⟩,⟨⟨Z557,(R Z4829 u8 8),Z557,Z557⟩,⟨(R u60 Z1423 60),Z5708,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2330 45),Z7518,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3996 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z958 u20 20),Z4986,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6819,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7677 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4336,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1147,(R Z5283 u126 126),Z1147,Z1147⟩,⟨(R u109 Z1906 109),(R Z6981 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2950 60),Z7783,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z406,(R Z4704 u126 126),Z406,Z406⟩,⟨Z1333,Z5554,Z1333,Z1333⟩,⟨Z2161,Z7307,Z2161,Z2161⟩,Z3357⟩,⟨⟨(R u44 Z574 44),(R Z4853 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1470 29),(R Z5745 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),Z7541,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1024 84),(R Z5013 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1788,Z6839,Z1788,Z1788⟩,⟨(R u113 Z2713 113),Z7697,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,(R Z4462 u126 126),Z276,Z276⟩,⟨Z1192,(R Z5441 u126 126),Z1192,Z1192⟩,⟨Z1963,Z7058,Z1963,Z1963⟩,⟨(R u127 Z3037 127),Z7834,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z488,(R Z4771 u8 8),Z488,Z488⟩,⟨Z1360,Z5599,Z1360,Z1360⟩,⟨(R u44 Z2243 44),Z7375,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3463⟩,⟨⟨(R Z612 u80 80),(R (R Z4878 u8 8) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5794 u103 103) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z7570,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4095 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1041 84),(R Z5049 u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u44 Z1826 44),Z6859,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7729 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z320,Z4536,Z320,Z320⟩,⟨Z1230,(R Z5471 u126 126),Z1230,Z1230⟩,⟨Z1998,Z7109,Z1998,Z1998⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z534,(R (R Z4805 u8 8) u103 103),Z534,Z534⟩,⟨Z1401,(R Z5627 u103 103),Z1401,Z1401⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7500 u64 64),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3503⟩,⟨⟨Z768,(R Z4930 u106 106),Z768,Z768⟩,⟨(R u29 Z1565 29),(R Z6685 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z7625,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z904 u20 20),(R Z4971 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1653 u80 80),Z6794,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2556 113),Z7657,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4236,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1118,Z5253,Z1118,Z1118⟩,⟨Z1857,Z6951,Z1857,Z1857⟩,⟨(R (R u56 Z2865 56) u64 64),Z7760,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z386,(R Z4630 u103 103),Z386,Z386⟩,⟨Z1311,Z5532,Z1311,Z1311⟩,⟨Z2083,Z7204,Z2083,Z2083⟩,Z3319⟩,⟨⟨Z562,(R Z4833 u8 8),Z562,Z562⟩,⟨(R u60 Z1432 60),Z5712,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2335 45),Z7523,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4007 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z968 84),Z4993,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1735,Z6824,Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R Z7681 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z218,(R Z4362 u126 126),Z218,Z218⟩,⟨Z1158,(R (R Z5296 u106 106) u126 126),Z1158,Z1158⟩,⟨Z1937,Z7004,Z1937,Z1937⟩,⟨(R u60 Z2962 60),Z7789,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4738 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5561 u103 103),Z1343,Z1343⟩,⟨(R u44 Z2199 44),Z7311,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3373⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4860 u8 8) u103 103),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1474 29),(R Z5759 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),(R Z7545 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩⟩,⟨⟨⟨Z88,(R (R Z4044 u8 8) u126 126),Z88,Z88⟩,⟨(R u84 Z1029 84),(R Z5019 u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1813 u103 103),Z6844,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2731 u125 125),Z7702,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u78 Z284 78),Z4515,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1197,(R Z5452 u126 126),Z1197,Z1197⟩,⟨Z1971,Z7084,Z1971,Z1971⟩,⟨(R u127 Z3044 127),Z7840,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z499,(R Z4775 u8 8),Z499,Z499⟩,⟨Z1374,Z5603,Z1374,Z1374⟩,⟨(R u44 Z2247 44),(R Z7387 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3470⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4887 u8 8) u106 106) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R (R (R Z5821 u103 103) u106 106) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z7587 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z5213,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z6869,Z1830,Z1830⟩,⟨(R u56 Z2797 56),Z7735,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z325 u8 8),Z4555,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u84 Z1238 84),(R Z5483 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 Z2033 56),Z7125,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R Z3181 u64 64)⟩,⟨⟨Z541,(R (R Z4811 u8 8) u126 126),Z541,Z541⟩,⟨Z1407,(R Z5656 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z7504,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3528⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4952,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z6725,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z7635,Z2522,Z2522⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3976 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z920 84),(R Z4977 u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1658 u80 80),Z6801,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2578 49),Z7662,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4314,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1137,Z5263,Z1137,Z1137⟩,⟨(R Z1866 u108 108),Z6968,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2921 113),(R Z7767 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z395,(R Z4655 u106 106),Z395,Z395⟩,⟨Z1321,Z5537,Z1321,Z1321⟩,⟨(R Z2133 u106 106),Z7233,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3331⟩,⟨⟨(R u16 Z566 16),(R Z4840 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1444 84),Z5720,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7531,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4014 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),Z5002,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1760 u106 106),(R Z6828 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2617 113),(R Z7687 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4402,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,Z5422,Z1170,Z1170⟩,⟨Z1946,Z7012,Z1946,Z1946⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7803,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4742 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1352,Z5572,Z1352,Z1352⟩,⟨Z2231,Z7318,Z2231,Z2231⟩,Z3382⟩,⟨⟨(R u16 Z582 16),(R (R Z4866 u8 8) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1485 93),(R Z5769 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7555,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4064,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1033 84),(R (R Z5029 u103 103) u106 106),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1818,Z6848,Z1818,Z1818⟩,⟨(R u56 Z2749 56),Z7710,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z288 78),Z4520,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1201,(R Z5457 u106 106),Z1201,Z1201⟩,⟨Z1975,Z7089,Z1975,Z1975⟩,⟨(R u60 Z3056 60),Z7844,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z513,(R Z4779 u8 8),Z513,Z513⟩,⟨Z1383,(R Z5610 u106 106),Z1383,Z1383⟩,⟨(R u44 Z2251 44),(R Z7391 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3489⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4922,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5845 u106 106) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z7592,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4198,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1088 93),(R Z5228 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1834,Z6875,Z1834,Z1834⟩,⟨(R u56 Z2841 56),(R Z7740 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z332,(R Z4564 u106 106),Z332,Z332⟩,⟨(R Z1251 u120 120),Z5494,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2041,Z7132,Z2041,Z2041⟩,(R u127 Z3244 127)⟩,⟨⟨Z545,(R (R Z4818 u8 8) u103 103),Z545,Z545⟩,⟨Z1411,(R Z5670 u126 126),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z7509,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3536⟩,⟨⟨(R u16 Z796 16),Z4956,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6743,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2528 49),Z7643,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4961,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1612 16),Z6765,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2549 113),Z7649,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4220,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1106,(R Z5239 u103 103),Z1106,Z1106⟩,⟨Z1845,Z6898,Z1845,Z1845⟩,⟨(R u56 Z2852 56),Z7746,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4591 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1287 93),(R Z5514 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,(R Z7151 u64 64),Z2069,Z2069⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z551,(R Z4826 u8 8),Z551,Z551⟩,⟨(R u60 Z1417 60),(R Z5688 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),Z7514,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3991 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R Z4983 u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6810,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z7673,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4330,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1144,(R Z5275 u126 126),Z1144,Z1144⟩,⟨Z1871,Z6974,Z1871,Z1871⟩,⟨(R u113 Z2939 113),Z7774,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4676,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1329,(R Z5549 u126 126),Z1329,Z1329⟩,⟨(R u44 Z2150 44),Z7284,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3352⟩,⟨⟨(R u16 Z571 16),(R Z4849 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u84 Z1453 84),(R Z5733 u106 106),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2393 45),Z7537,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4023 u8 8) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),Z5007,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1770,Z6834,Z1770,Z1770⟩,⟨(R (R Z2675 u120 120) u124 124),Z7693,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4443 u106 106),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1184,Z5434,Z1184,Z1184⟩,⟨Z1960,(R Z7030 u64 64),Z1960,Z1960⟩,⟨(R u60 Z3003 60),(R Z7811 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4749 u8 8) u126 126),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1357,Z5593,Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z7345,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3422⟩,⟨⟨Z594,(R (R Z4874 u8 8) u126 126),Z594,Z594⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5789 u103 103) u106 106),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R Z2485 u80 80),(R Z7565 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4084,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1038 84),(R (R Z5040 u106 106) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u44 Z1823 44),(R Z6855 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7724,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z296,Z4531,Z296,Z296⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5466 u106 106),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1989,(R Z7094 u64 64),Z1989,Z1989⟩,⟨(R u60 Z3067 60),(R Z7850 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z528,(R Z4802 u8 8),Z528,Z528⟩,⟨Z1395,(R Z5623 u126 126),Z1395,Z1395⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7495,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3498⟩,⟨⟨(R u16 Z729 16),Z4927,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),Z6677,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z7611 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4968,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,Z6775,Z1645,Z1645⟩,⟨(R u113 Z2553 113),Z7654,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z172,Z4231,Z172,Z172⟩,⟨Z1112,Z5248,Z1112,Z1112⟩,⟨Z1851,Z6948,Z1851,Z1851⟩,⟨(R (R u56 Z2861 56) u64 64),Z7756,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z380,Z4604,Z380,Z380⟩,⟨Z1304,Z5522,Z1304,Z1304⟩,⟨(R (R Z2079 u103 103) u120 120),Z7183,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z559,(R (R Z4830 u8 8) u103 103),Z559,Z559⟩,⟨Z1425,(R Z5709 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2331 45),Z7520,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z959 u20 20),(R Z4989 u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1712,Z6820,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z7678,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z4346,Z189,Z189⟩,⟨Z1148,(R (R Z5285 u103 103) u106 106),Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z6987,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2958 60),Z7784,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4734 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R Z5557 u126 126),Z1335,Z1335⟩,⟨Z2189,Z7308,Z2189,Z2189⟩,Z3359⟩,⟨⟨(R u44 Z575 44),(R Z4854 u8 8),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1471 29),(R Z5753 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7542,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4032 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1025 84),(R Z5014 u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1789,Z6840,Z1789,Z1789⟩,⟨(R u113 Z2719 113),Z7699,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z4496,Z277,Z277⟩,⟨Z1193,Z5444,Z1193,Z1193⟩,⟨Z1966,Z7060,Z1966,Z1966⟩,⟨(R u127 Z3038 127),Z7835,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4772 u8 8),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1365,(R Z5600 u103 103),Z1365,Z1365⟩,⟨(R u44 Z2244 44),(R Z7376 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3465⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4881 u8 8) u103 103) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1504 29),(R Z5797 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),Z7572,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4096 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z5208,Z1042,Z1042⟩,⟨(R u44 Z1827 44),Z6860,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2785 u126 126),Z7730,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4546 u126 126),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u84 Z1232 84),(R Z5473 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2001,Z7112,Z2001,Z2001⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z536,(R (R Z4806 u8 8) u106 106),Z536,Z536⟩,⟨Z1402,(R Z5633 u106 106),Z1402,Z1402⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7501,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3505⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4931,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R Z6687 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z7626 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z905 u20 20),(R Z4972 u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1655 u80 80),Z6796,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),Z7658,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,(R Z4246 u126 126),Z176,Z176⟩,⟨Z1119,Z5258,Z1119,Z1119⟩,⟨Z1860,Z6953,Z1860,Z1860⟩,⟨(R (R u56 Z2866 56) u64 64),Z7761,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z389,(R Z4631 u103 103),Z389,Z389⟩,⟨Z1315,(R Z5534 u103 103),Z1315,Z1315⟩,⟨(R u45 Z2084 45),Z7206,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3320⟩,⟨⟨Z563,(R (R Z4836 u8 8) u126 126),Z563,Z563⟩,⟨(R Z1434 u20 20),(R Z5715 u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2337 45),Z7525,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4010 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z969 84),(R Z4995 u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1736,Z6825,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R Z7684 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4363 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,Z5298,Z1160,Z1160⟩,⟨Z1940,Z7006,Z1940,Z1940⟩,⟨Z2965,(R Z7790 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z4739 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R Z5566 u106 106),Z1345,Z1345⟩,⟨Z2209,Z7312,Z2209,Z2209⟩,Z3375⟩,⟨⟨Z579,(R (R Z4861 u8 8) u106 106),Z579,Z579⟩,⟨(R u29 Z1477 29),(R Z5762 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7552,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4054,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1030 84),(R Z5022 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1814 u103 103),Z6845,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,(R Z7704 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z285,Z4516,Z285,Z285⟩,⟨Z1198,Z5454,Z1198,Z1198⟩,⟨Z1972,Z7085,Z1972,Z1972⟩,⟨(R Z3049 u124 124),(R Z7841 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4776 u8 8) u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1377,(R Z5606 u126 126),Z1377,Z1377⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7388,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3471⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4889 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z5830 u103 103) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z7588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R Z5215 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z6870,Z1831,Z1831⟩,⟨(R u127 Z2828 127),Z7736,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z328,Z4556,Z328,Z328⟩,⟨(R u84 Z1239 84),(R (R Z5486 u103 103) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2035,(R Z7127 u64 64),Z2035,Z2035⟩,(R Z3182 u64 64)⟩,⟨⟨Z542,(R Z4814 u8 8),Z542,Z542⟩,⟨Z1408,Z5658,Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z7506,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3530⟩,⟨⟨(R u16 Z783 16),Z4953,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6734,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2525 49),Z7638,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3982 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),Z4979,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6803,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z7663,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z180,Z4318,Z180,Z180⟩,⟨Z1139,(R Z5269 u103 103),Z1139,Z1139⟩,⟨Z1867,(R Z6970 u64 64),Z1867,Z1867⟩,⟨(R u113 Z2927 113),Z7770,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z398,(R Z4656 u106 106),Z398,Z398⟩,⟨Z1322,(R Z5540 u126 126),Z1322,Z1322⟩,⟨(R u44 Z2138 44),(R Z7237 u64 64),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3335⟩,⟨⟨Z567,(R (R Z4842 u8 8) u106 106),Z567,Z567⟩,⟨Z1445,(R Z5723 u126 126),Z1445,Z1445⟩,⟨Z2382,Z7533,Z2382,Z2382⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4015 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),Z5003,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1761,Z6829,Z1761,Z1761⟩,⟨Z2628,Z7688,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z4404,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,(R Z5424 u106 106),Z1172,Z1172⟩,⟨Z1948,Z7024,Z1948,Z1948⟩,⟨(R (R Z2996 u106 106) u124 124),Z7804,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4743 u8 8) u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,(R Z5575 u126 126),Z1353,Z1353⟩,⟨Z2232,(R Z7319 u64 64),Z2232,Z2232⟩,Z3385⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4868 u8 8) u103 103),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1486 93),(R (R Z5772 u106 106) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2469,(R Z7556 u64 64),Z2469,Z2469⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4066,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1034 84),(R Z5031 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1819,Z6850,Z1819,Z1819⟩,⟨(R u56 Z2750 56),(R Z7711 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z289,(R Z4522 u103 103),Z289,Z289⟩,⟨Z1203,Z5459,Z1203,Z1203⟩,⟨Z1976,Z7090,Z1976,Z1976⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7845 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z518,(R (R Z4782 u8 8) u126 126),Z518,Z518⟩,⟨Z1389,Z5611,Z1389,Z1389⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7489,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3491⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4923,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5855 u126 126),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2510 113),Z7597,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3729⟩⟩,⟨⟨⟨Z139,Z4210,Z139,Z139⟩,⟨Z1091,Z5230,Z1091,Z1091⟩,⟨(R u44 Z1835 44),Z6876,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2844 56),Z7742,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z334,Z4571,Z334,Z334⟩,⟨Z1254,(R Z5501 u126 126),Z1254,Z1254⟩,⟨(R u56 Z2042 56),(R Z7136 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 Z3245 127)⟩,⟨⟨Z546,(R (R Z4819 u8 8) u106 106),Z546,Z546⟩,⟨Z1412,Z5675,Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z7510,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3538⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4957,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u93 Z1593 93),Z6745,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z7644,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29031 ok29031)
