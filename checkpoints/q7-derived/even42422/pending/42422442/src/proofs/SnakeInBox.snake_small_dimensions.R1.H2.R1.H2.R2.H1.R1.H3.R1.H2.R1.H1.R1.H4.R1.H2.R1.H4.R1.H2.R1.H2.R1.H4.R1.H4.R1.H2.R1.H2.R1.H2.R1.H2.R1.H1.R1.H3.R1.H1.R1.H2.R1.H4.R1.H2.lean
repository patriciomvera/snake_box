import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s18071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080987067414872108) (lf 57349) (lf 57349)) (node (lf 31339638579237) (lf 8560118009296671146032) (lf 31339638579237) (lf 31339638579237)) (lf 1827031) (lf 3359007)) (node (node (lf 13624254603) (lf 1130531058946473992) (lf 13624254603) (lf 13624254603)) (lf 499755) (lf 16577781959) (lf 3514795)) (node (node (lf 84122774184073) (lf 1130531062167699512) (lf 84122774184073) (lf 84122774184073)) (lf 11953940565910645915652) (lf 62129856913457) (lf 819749701120606252)) (node (node (lf 97318390292645) (lf 6125057700878335901710) (lf 97318390292645) (lf 97318390292645)) (lf 64327403610133) (lf 7986815033) (lf 123158993764428))) (node (node (node (lf 1597587) (lf 1008918478797242420) (lf 1597587) (lf 1597587)) (node (lf 103916265447573) (lf 9003074058645175894072) (lf 103916265447573) (lf 103916265447573)) (lf 1876131) (lf 3457325)) (node (node (lf 122893) (lf 1130511268139532302) (lf 122893) (lf 122893)) (lf 4094074925) (lf 68727060930667) (lf 3482023)) (node (node (lf 14765162636) (lf 1130534361642156102) (lf 14765162636) (lf 14765162636)) (lf 13356277897) (lf 141303419347121) (lf 12886237268)) (node (node (lf 8707709974640019669132) (lf 9002803819577788989454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 135804116164807) (lf 14020088513050675347548) (lf 15033794604))) (node (node (node (lf 11074117765) (lf 123158994092108) (lf 11074117765) (lf 11074117765)) (node (lf 65424767508503) (lf 1153055660864077932) (lf 65424767508503) (lf 65424767508503)) (lf 7852630117) (lf 3522875)) (node (node (lf 663601) (lf 137998776270870) (lf 663601) (lf 663601)) (lf 8523341879) (lf 139104396091597) (lf 3408255)) (node (node (lf 1026919682631049378) (lf 1130533264412213352) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1925323) (lf 8389566517) (lf 131956429054064)) (node (node (lf 131403519221903) (lf 9076861016248450646038) (lf 131403519221903) (lf 131403519221903)) (lf 778333) (lf 141304358953199) (lf 16107700336))) (node (node (node (lf 10134560903) (lf 131956428636244) (lf 10134560903) (lf 10134560903)) (lf 9076626847213796245654) (lf 7986815079) (lf 3457357)) (node (node (lf 12147925125) (lf 1130538757541249062) (lf 12147925125) (lf 12147925125)) (lf 1153027620231151800) (lf 13503584176538450182190) (lf 12080930868)) (node (node (lf 11611234443) (lf 1098953083654373384) (lf 11611234443) (lf 11611234443)) (lf 130856783528134) (lf 7986667575) (lf 105564794454062)) (node (node (lf 132504104607917) (lf 891802891542118436) (lf 132504104607917) (lf 132504104607917)) (lf 1810525) (lf 1157564759124345024) (lf 16913268860)))) (node (node (node (node (lf 1138821) (lf 1008906383766503470) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 1062946276331094064) (lf 31339638464533) (lf 31339638464533)) (lf 123709958095064) (lf 3490079)) (node (node (lf 5167751181) (lf 1130538755527983112) (lf 5167751181) (lf 5167751181)) (lf 11585104751533025017898) (lf 7584161895) (lf 3211625)) (node (node (lf 119307280507017) (lf 1130512371275055172) (lf 119307280507017) (lf 119307280507017)) (lf 1468229559387742274) (lf 62129454063665) (lf 123156980588590)) (node (node (lf 130303739125925) (lf 7305649321597894688782) (lf 130303739125925) (lf 130303739125925)) (lf 102762974708232082422267924) (lf 7852466233) (lf 131951596798036))) (node (node (node (lf 1409359877) (lf 1144037462735044660) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025301) (lf 9076861041537218084932) (lf 134702591025301) (lf 134702591025301)) (lf 1892515) (lf 3375413)) (node (node (lf 5435940873) (lf 1130533258372415502) (lf 5435940873) (lf 5435940873)) (lf 12953559213) (lf 68727060930637) (lf 3449251)) (node (node (lf 188431) (lf 138003205521488) (lf 188431) (lf 188431)) (lf 15638143173) (lf 1990771) (lf 138551351337084)) (node (node (lf 61026049810471) (lf 1107963581578215438) (lf 61026049810471) (lf 61026049810471)) (lf 9076798002144061571222) (lf 114852565098911132447113276) (lf 138550143057966))) (node (node (node (lf 13221798021) (lf 139650862661716) (lf 13221798021) (lf 13221798021)) (lf 101717107957927) (lf 15906709733) (lf 3195205)) (node (node (lf 12013707411) (lf 1130537657895387172) (lf 12013707411) (lf 12013707411)) (lf 12953575607) (lf 139104127393965) (lf 3539327)) (node (node (lf 10847144907794593103878) (lf 1130534364192292972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 59928820162629) (lf 139104664461493) (lf 1144046257687216240)) (node (node (lf 7010555477762724118670) (lf 7231916400593078714404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12765696389844770111562) (lf 9408965512754617893054) (lf 117661435084876))) (node (node (node (lf 11208351879) (lf 1144037465016746070) (lf 11208351879) (lf 11208351879)) (lf 3825655861) (lf 7449927751) (lf 3375445)) (node (node (lf 10256777044238822162438) (lf 1130512369932877872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 565315) (lf 140203907735727) (lf 13691805772)) (node (node (lf 1417261) (lf 9076897037348888281096) (lf 1417261) (lf 1417261)) (lf 130856783495310) (lf 140204310421719) (lf 98966247735348)) (node (node (lf 131954281685166) (lf 1062939679261327396) (lf 131954281685166) (lf 131954281685166)) (lf 15101305037) (lf 3187075) (lf 864786797509853228)))) (node (node (node (node (lf 1138823) (lf 8855355985369596788782) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337380) (lf 9002983982254581809200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140752589652184) (lf 3162407)) (node (node (lf 13758472325) (lf 1130504670935449612) (lf 13758472325) (lf 13758472325)) (lf 2056381) (lf 131957033582820) (lf 3309933)) (node (node (lf 119309428007061) (lf 1130533261996294212) (lf 119309428007061) (lf 119309428007061)) (lf 1892551) (lf 132507192107241) (lf 123157383241780)) (node (node (lf 130304007577765) (lf 8781388847497343172622) (lf 130304007577765) (lf 130304007577765)) (lf 65426915254343) (lf 1024123) (lf 131956428963952))) (node (node (node (lf 2483200005) (lf 1135012671428460598) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 1071986461069115472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990851) (lf 3424567)) (node (node (lf 3288440841) (lf 1130511268542185492) (lf 3288440841) (lf 3288440841)) (lf 1548469) (lf 110016382146554406048989228) (lf 3375485)) (node (node (lf 1351843) (lf 138005084799056) (lf 1351843) (lf 1351843)) (lf 127557845958852) (lf 16443662547) (lf 112155823800355)) (node (node (lf 91277957943850287122169870) (lf 9076897040647423164430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1777753) (lf 9445872513899808129212) (lf 131953475846196))) (node (node (node (lf 2617319431) (lf 1135039060378615920) (lf 2617319431) (lf 2617319431)) (lf 135802102669479) (lf 16443613413) (lf 3342661)) (node (node (lf 1220629) (lf 1130511269750145062) (lf 1220629) (lf 1220629)) (lf 17114325175) (lf 9298240007368015970476) (lf 12886147139)) (node (node (lf 819750800901554310) (lf 1130538762775740532) (lf 819750800901554310) (lf 819750800901554310)) (lf 100344237589254090412032012) (lf 134706416615604) (lf 14362542166)) (node (node (lf 1450033) (lf 8560081973902582349860) (lf 1450033) (lf 1450033)) (lf 2056413) (lf 141304358904033) (lf 139651667968076))) (node (node (node (lf 13356032135) (lf 1130480481410842632) (lf 13356032135) (lf 13356032135)) (lf 106115288719513) (lf 6912794663) (lf 3408215)) (node (node (lf 118207768879239) (lf 1130533260654116912) (lf 118207768879239) (lf 118207768879239)) (lf 1614019) (lf 16040911023) (lf 1835075)) (node (node (lf 59926672416805) (lf 9002803818478277361676) (lf 59926672416805) (lf 59926672416805)) (lf 1728595) (lf 1144050111280365750) (lf 112163072180300)) (node (node (lf 12282405043) (lf 140748494864420) (lf 12282405043) (lf 12282405043)) (lf 1810637) (lf 3178761) (lf 123158188621868)))) (node (node (node (node (lf 1204363) (lf 1008906384169156660) (lf 1204363) (lf 1204363)) (node (lf 101716973740181) (lf 9076861030542101807152) (lf 101716973740181) (lf 101716973740181)) (lf 1892581) (lf 3326247)) (node (node (lf 385039) (lf 1130531059214909452) (lf 385039) (lf 385039)) (lf 1466539) (lf 15906726059) (lf 3342703)) (node (node (lf 972878684850667668) (lf 140754334285892) (lf 972878684850667668) (lf 972878684850667668)) (lf 15503909063) (lf 132507192074417) (lf 123157517459510)) (node (node (lf 130303739076749) (lf 8707610878401625505806) (lf 130303739076749) (lf 130303739076749)) (lf 103367511432038939215151126) (lf 2089211) (lf 1144046256949018736))) (node (node (node (lf 10000343173) (lf 1008923976489680950) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424645268) (lf 1153055659521900632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7315726437) (lf 3391803)) (node (node (lf 5436219405) (lf 1130533258775068692) (lf 5436219405) (lf 5436219405)) (lf 2072765) (lf 139104127639725) (lf 3473789)) (node (node (lf 1351717) (lf 1130533263338471512) (lf 1351717) (lf 1351717)) (lf 127557845958792) (lf 16309182643) (lf 15033983060)) (node (node (lf 105015240155303) (lf 6493992586751244533782) (lf 105015240155303) (lf 105015240155303)) (lf 123709622509721) (lf 14093884496544902529086) (lf 15033876534))) (node (node (node (lf 2617434119) (lf 1135019264605585484) (lf 2617434119) (lf 2617434119)) (lf 135801968320663) (lf 16443547813) (lf 3260743)) (node (node (lf 99516071190675) (lf 1130531060959739942) (lf 99516071190675) (lf 99516071190675)) (lf 141300197744817) (lf 62129856929839) (lf 138548666662979)) (node (node (lf 1400875) (lf 9076437670186895654920) (lf 1400875) (lf 1400875)) (lf 990904631520952460) (lf 8523800691) (lf 94568201224236)) (node (node (lf 7583703085) (lf 9076590807967389319204) (lf 7583703085) (lf 7583703085)) (lf 1728715) (lf 141304224686273) (lf 17046683732))) (node (node (node (lf 10268778629) (lf 1130504670667014152) (lf 10268778629) (lf 10268778629)) (lf 105565532897432) (lf 15638257831) (lf 3391835)) (node (node (lf 963870386017198226) (lf 1130511270958104632) (lf 963870386017198226) (lf 963870386017198226)) (lf 1613893) (lf 62129856946281) (lf 16912769148)) (node (node (lf 90673421238059478307651620) (lf 9076897039547911536652) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16309182611) (lf 9372058511608756486326) (lf 131954281480304)) (node (node (lf 16308953267) (lf 9076590809066900946982) (lf 16308953267) (lf 16308953267)) (lf 1040479) (lf 3326217) (lf 1008918478260371500))))) (node (node (node (node (node (lf 155653) (lf 1135030262943416364) (lf 155653) (lf 155653)) (node (lf 64325255864371) (lf 9076626843361478115376) (lf 64325255864371) (lf 64325255864371)) (lf 17114587351) (lf 3408159)) (node (node (lf 11476787339) (lf 1130533257969762312) (lf 11476787339) (lf 11476787339)) (lf 516147) (lf 16577781927) (lf 3162467)) (node (node (lf 101715094462613) (lf 1130533261190987832) (lf 101715094462613) (lf 101715094462613)) (lf 15369609413) (lf 62129722695761) (lf 107215270019116)) (node (node (lf 97318390292621) (lf 6493992582353198022670) (lf 97318390292621) (lf 97318390292621)) (lf 64327135043605) (lf 7986683961) (lf 1135019266484961356))) (node (node (node (lf 7158066364012550996100) (lf 123157382594612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702859493557) (lf 9076861034940148318264) (lf 134702859493557) (lf 134702859493557)) (lf 1925351) (lf 3359023)) (node (node (lf 3288457229) (lf 1130512367651176462) (lf 3288457229) (lf 3288457229)) (lf 8389107765) (lf 62129722712141) (lf 3359091)) (node (node (lf 14765490324) (lf 1130537660177088582) (lf 14765490324) (lf 14765490324)) (lf 15638143175) (lf 141303419314353) (lf 117660630409302)) (node (node (lf 1433647) (lf 9076590795872761413646) (lf 1433647) (lf 1433647)) (lf 135804116066455) (lf 14020088513050675347516) (lf 100067235512366))) (node (node (node (lf 13221601413) (lf 1135019269169315916) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 1153056760375722092) (lf 65424633159703) (lf 65424633159703)) (lf 7315693637) (lf 3350935)) (node (node (lf 1204243) (lf 1130538756467507222) (lf 1204243) (lf 1204243)) (lf 516143) (lf 139104396091565) (lf 3441023)) (node (node (lf 1026915284114751620) (lf 1130534363923857512) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1663115) (lf 7852433461) (lf 131956429316208)) (node (node (lf 96218744414351) (lf 6494001601647080685604) (lf 96218744414351) (lf 96218744414351)) (lf 761939) (lf 9445881521099734106334) (lf 16913006716))) (node (node (node (lf 11208302727) (lf 138553498501204) (lf 11208302727) (lf 11208302727)) (lf 9076653869361651826838) (lf 7047274567) (lf 3178833)) (node (node (lf 810731505810817156) (lf 140754334040102) (lf 810731505810817156) (lf 810731505810817156)) (lf 1153027620231151792) (lf 16175194347) (lf 12215148598)) (node (node (lf 11745452171) (lf 1107960283043332104) (lf 11745452171) (lf 11745452171)) (lf 122059348295822) (lf 69826975260727) (lf 123156980498478)) (node (node (lf 105564995961004) (lf 8560181053094384680996) (lf 105564995961004) (lf 105564995961004)) (lf 6241820749) (lf 1157564759124213952) (lf 17047486590)))) (node (node (node (node (lf 1204357) (lf 123158188638254) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 1071953475720052784) (lf 64325255864357) (lf 64325255864357)) (lf 1153045214564942040) (lf 3178789)) (node (node (lf 11610988683) (lf 1130484879725854732) (lf 11610988683) (lf 11610988683)) (lf 1564861) (lf 7584161893) (lf 3309929)) (node (node (lf 119309428007063) (lf 138001863278660) (lf 119309428007063) (lf 119309428007063)) (lf 1468229558381068294) (lf 13577312605488510992432) (lf 105565197197364)) (node (node (lf 130303739125901) (lf 738668409583337486) (lf 130303739125901) (lf 130303739125901)) (lf 102762974726246480931749908) (lf 7047159865) (lf 138548666662996))) (node (node (node (lf 2483101701) (lf 918839889314283574) (lf 2483101701) (lf 2483101701)) (node (lf 103915996881045) (lf 9076861042636729712710) (lf 103915996881045) (lf 103915996881045)) (lf 1990891) (lf 3391797)) (node (node (lf 401423) (lf 1130493676355878932) (lf 401423) (lf 401423)) (lf 1581245) (lf 68727060930605) (lf 3539321)) (node (node (lf 1288081174635397134) (lf 138004279394384) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 14564237449) (lf 7986913395) (lf 138551552901244)) (node (node (lf 61026049777679) (lf 9003074035555431710734) (lf 61026049777679) (lf 61026049777679)) (lf 9076770979996205891734) (lf 141304224719085) (lf 112162266251316))) (node (node (node (lf 1105927) (lf 131956429291632) (lf 1105927) (lf 1105927)) (lf 135802102669491) (lf 16443580645) (lf 3227973)) (node (node (lf 14161191059) (lf 140754334023716) (lf 14161191059) (lf 14161191059)) (lf 12953575599) (lf 9298240007368016167116) (lf 1597475)) (node (node (lf 10847144912192639614982) (lf 1130537662727225452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 44535388872717) (lf 138554908754148) (lf 1573016)) (node (node (lf 8781505959783715651750) (lf 7305703376888051138596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1827037) (lf 141304359002353) (lf 15034056780))) (node (node (node (lf 13355835527) (lf 1135039062526099568) (lf 13355835527) (lf 13355835527)) (lf 171527639580724) (lf 7449927719) (lf 3391829)) (node (node (lf 100615582834835) (lf 138000521101360) (lf 100615582834835) (lf 100615582834835)) (lf 581699) (lf 17114718443) (lf 1597524)) (node (node (lf 24741897609229) (lf 6051171644292049518604) (lf 24741897609229) (lf 24741897609229)) (lf 1071978770662473870) (lf 140204310421687) (lf 123157383151668)) (node (node (lf 131954281685164) (lf 1071946878650286116) (lf 131954281685164) (lf 131954281685164)) (lf 16980386013) (lf 3350935) (lf 1008901985585709100)))) (node (node (node (node (lf 1204359) (lf 123156979941422) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337364) (lf 9076770958549554233392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 876645) (lf 3211559)) (node (node (lf 13758734477) (lf 1130511268005314572) (lf 13758734477) (lf 13758734477)) (lf 1564851) (lf 1925227) (lf 3211631)) (node (node (lf 119309428007049) (lf 1130534361507938372) (lf 119309428007049) (lf 119309428007049)) (lf 1630343) (lf 141303419363565) (lf 1080962877555081268)) (node (node (lf 103915728511117) (lf 9002749776382260445198) (lf 103915728511117) (lf 103915728511117)) (lf 48934106488855) (lf 1040507) (lf 138553498730620))) (node (node (node (lf 4630683653) (lf 1144019870683217974) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 1108015258624950352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1990819) (lf 3522871)) (node (node (lf 5435924489) (lf 1130512368053829652) (lf 5435924489) (lf 5435924489)) (lf 16980091061) (lf 139104396091627) (lf 3391869)) (node (node (lf 1368227) (lf 138005219033168) (lf 1368227) (lf 1368227)) (lf 118760544960648) (lf 16443662515) (lf 1080976073842098252)) (node (node (lf 91277957943850287122137102) (lf 6493992585651732906004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 5973401685) (lf 9335178535360133824700) (lf 112162400469046))) (node (node (node (lf 4764803079) (lf 1144052856703139964) (lf 4764803079) (lf 4764803079)) (lf 135802102669463) (lf 15906676933) (lf 3162439)) (node (node (lf 1243039678052057092) (lf 1130512369261789222) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 17114325167) (lf 9298226494919463764140) (lf 10201235523)) (node (node (lf 1035923583015338118) (lf 140754334679156) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 100344827939109294114947084) (lf 1135041812513980596) (lf 1835160)) (node (node (lf 3288719405) (lf 8707655926492527198244) (lf 3288719405) (lf 3288719405)) (lf 1827027) (lf 141304358904001) (lf 1835092))) (node (node (node (lf 1122313) (lf 1130484879457419272) (lf 1122313) (lf 1122313)) (lf 106115288703129) (lf 16040927463) (lf 3424599)) (node (node (lf 118209782161559) (lf 1130534360165761072) (lf 118209782161559) (lf 118209782161559)) (lf 1630403) (lf 17114718383) (lf 1835203)) (node (node (lf 59926672416781) (lf 1062926485121794060) (lf 59926672416781) (lf 59926672416781)) (lf 5839167571) (lf 1144050111280234678) (lf 12886147156)) (node (node (lf 12148170899) (lf 9003074047650059616292) (lf 12148170899) (lf 12148170899)) (lf 2072797) (lf 3211529) (lf 1080969475228827692)))) (node (node (node (node (lf 1335435) (lf 105565196550196) (lf 1335435) (lf 1335435)) (node (lf 134702591025331) (lf 1153052358302613552) (lf 134702591025331) (lf 134702591025331)) (lf 1925349) (lf 3375405)) (node (node (lf 11745222795) (lf 1130533258238197772) (lf 11745222795) (lf 11745222795)) (lf 2056371) (lf 16040943819) (lf 3375473)) (node (node (lf 972878684850667656) (lf 138001997496390) (lf 972878684850667656) (lf 972878684850667656)) (lf 14430036103) (lf 141303419363505) (lf 1080963977066709046)) (node (node (lf 6936768500368374268044) (lf 6789194530728616263694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 135804250415303) (lf 2056435) (lf 1144052854018785404))) (node (node (node (lf 11074084997) (lf 1135030263614505014) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 9076861061328427384936) (lf 1499191) (lf 1499191)) (lf 7852597349) (lf 3440955)) (node (node (lf 401417) (lf 1130537656821645332) (lf 401417) (lf 401417)) (lf 1564735) (lf 139104396091621) (lf 3539325)) (node (node (lf 10773348923200854310916) (lf 1130537661385048152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 127557845942408) (lf 2007157) (lf 131952334995540)) (node (node (lf 97318524477583) (lf 738672807629848598) (lf 97318524477583) (lf 97318524477583)) (lf 14564384921) (lf 14093884496544902398014) (lf 138550679928886))) (node (node (node (lf 4764917767) (lf 1080987069562355788) (lf 4764917767) (lf 4764917767)) (lf 7010591510958326464662) (lf 15369543845) (lf 3293511)) (node (node (lf 12147925139) (lf 1130533259983028262) (lf 12147925139) (lf 12147925139)) (lf 141300197728433) (lf 69826572574767) (lf 139648178307139)) (node (node (lf 3154485291) (lf 6493992579054663139336) (lf 3154485291) (lf 3154485291)) (lf 1062970472097464460) (lf 7986896951) (lf 123156846280748)) (node (node (lf 106114751783085) (lf 1153018272636338212) (lf 106114751783085) (lf 106114751783085)) (lf 2056403) (lf 141304224555201) (lf 15034138710))) (node (node (node (lf 83572078723204) (lf 1130511267736879112) (lf 83572078723204) (lf 83572078723204)) (lf 105565532881048) (lf 16577847527) (lf 3440987)) (node (node (lf 7896026202252887867526) (lf 1130512370469748792) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11953940565911115702338) (lf 62129856946257) (lf 16913031292)) (node (node (lf 90673421184014633310388236) (lf 6051198666989325418510) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1089988771729391762) (lf 7986913385) (lf 138551351246972)) (node (node (lf 16308920467) (lf 891803991053746214) (lf 16308920467) (lf 16308920467)) (lf 15101321431) (lf 3195157) (lf 8855355984270085161004))))) (node (node (node (node (node (lf 286727) (lf 1144037462198173740) (lf 286727) (lf 286727)) (node (lf 29140480991253) (lf 9002902917461288992816) (lf 29140480991253) (lf 29140480991253)) (lf 2089183) (lf 3440927)) (node (node (lf 13624270987) (lf 1130534357481406472) (lf 13624270987) (lf 13624270987)) (lf 516139) (lf 15503777959) (lf 3195235)) (node (node (lf 119307280507029) (lf 1130537659237564472) (lf 119307280507029) (lf 119307280507029)) (lf 1026932878448541828) (lf 62129722695729) (lf 94568939421740)) (node (node (lf 130304007577771) (lf 6789140487533087719438) (lf 130304007577771) (lf 130304007577771)) (lf 102762974726248130400632900) (lf 7852597337) (lf 1144026465739718732))) (node (node (node (lf 1089541) (lf 1080987067951743028) (lf 1089541) (lf 1089541)) (node (lf 101716973625493) (lf 9076897063737167347768) (lf 101716973625493) (lf 101716973625493)) (lf 1990887) (lf 3408175)) (node (node (lf 122889) (lf 137998239399950) (lf 122889) (lf 122889)) (lf 8389107757) (lf 68726792478797) (lf 3252619)) (node (node (lf 14765490316) (lf 1130538759688732742) (lf 14765490316) (lf 14765490316)) (lf 14564253833) (lf 1153054011731837160) (lf 15033958563)) (node (node (lf 26941189316623) (lf 8707691943194918322190) (lf 26941189316623) (lf 26941189316623)) (lf 9076798002144061571270) (lf 14020088513050675216444) (lf 112161863598126))) (node (node (node (lf 11074183301) (lf 15033958484) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407855638) (lf 1153056760509939822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564549) (lf 3547567)) (node (node (lf 1543675923) (lf 1130504672546062372) (lf 1543675923) (lf 1543675923)) (lf 8523341871) (lf 132507057627309) (lf 3473791)) (node (node (lf 1026919682161262724) (lf 1130537662458789992) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1679437) (lf 68727329169461) (lf 139653010448510)) (node (node (lf 131403384971407) (lf 747687703466000420) (lf 131403384971407) (lf 131403384971407)) (lf 778315) (lf 9445881521099733975230) (lf 17047224446))) (node (node (node (lf 13355786375) (lf 139653010145364) (lf 13355786375) (lf 13355786375)) (lf 9076653868811560468630) (lf 7047274535) (lf 3211601)) (node (node (lf 1237015) (lf 1130504673351368752) (lf 1237015) (lf 1237015)) (lf 1153027620231119024) (lf 16175194343) (lf 1573027)) (node (node (lf 15772016811) (lf 9002983960264349253640) (lf 15772016811) (lf 15772016811)) (lf 130855441318030) (lf 65428660084791) (lf 1135002773810544686)) (node (node (lf 131953275027628) (lf 972867685371740196) (lf 131953275027628) (lf 131953275027628)) (lf 8389369941) (lf 1157564758318907584) (lf 139654083887216)))) (node (node (node (node (lf 1335429) (lf 1080969475363045422) (lf 1335429) (lf 1335429)) (node (lf 64325255864341) (lf 1098975073886928944) (lf 64325255864341) (lf 64325255864341)) (lf 140752589668572) (lf 3195173)) (node (node (lf 13758472331) (lf 1130494775330652172) (lf 13758472331) (lf 13758472331)) (lf 1548467) (lf 1621357445551800420) (lf 3342697)) (node (node (lf 101715094446217) (lf 1130522266879852612) (lf 101715094446217) (lf 101715094446217)) (lf 12027736550504384708614) (lf 13577312605488510795824) (lf 107214463991860)) (node (node (lf 103915728511141) (lf 7969732108252646506510) (lf 103915728511141) (lf 103915728511141)) (lf 102762974726248130400518164) (lf 1693418338862825560) (lf 139648178307156))) (node (node (node (lf 4630585349) (lf 105565330767926) (lf 4630585349) (lf 4630585349)) (node (lf 134702322458773) (lf 1062977062656868432) (lf 134702322458773) (lf 134702322458773)) (lf 1925315) (lf 3424565)) (node (node (lf 663567) (lf 1130500273425743892) (lf 663567) (lf 663567)) (lf 16980123837) (lf 62129722466349) (lf 3187075)) (node (node (lf 303139) (lf 138004547862608) (lf 303139) (lf 303139)) (lf 15637979273) (lf 111830139851395719213236274) (lf 139650862964862)) (node (node (lf 91276186993368266130636814) (lf 9076861011850404134926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 9076798002144061472918) (lf 141304224719037) (lf 12080283700))) (node (node (node (lf 1006706695) (lf 138553499058300) (lf 1006706695) (lf 1006706695)) (lf 135802505339063) (lf 15638241477) (lf 3260741)) (node (node (lf 14161436819) (lf 1130500274633703462) (lf 14161436819) (lf 14161436819)) (lf 17114341567) (lf 9298240007368016167084) (lf 1335448)) (node (node (lf 88859811120685952352403462) (lf 1130537662861443182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928820162573) (lf 1135041812513980596) (lf 13691453516)) (node (node (lf 8781505959783715651726) (lf 792723699739787300) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1810643) (lf 141304359002337) (lf 131955086458956))) (node (node (node (lf 11208417415) (lf 1144046261780856944) (lf 11208417415) (lf 11208417415)) (lf 106115288719541) (lf 7986798663) (lf 3424597)) (node (node (lf 118207768879251) (lf 1130522265537675312) (lf 118207768879251) (lf 118207768879251)) (lf 614467) (lf 16040943791) (lf 1835043)) (node (node (lf 59926403964965) (lf 6493992581253686394892) (lf 59926403964965) (lf 59926403964965)) (lf 7583965261) (lf 140204310192311) (lf 100065759363126)) (node (node (lf 1466419) (lf 1098968476817162276) (lf 1466419) (lf 1466419)) (lf 1843421) (lf 3449251) (lf 1008905284120641580)))) (node (node (node (node (lf 1335431) (lf 1135030263077634094) (lf 1335431) (lf 1335431)) (node (lf 93091568025196665124454420) (lf 9076843016143592292400) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 843843) (lf 3260711)) (node (node (lf 918828891447050372) (lf 1130512367516958732) (lf 918828891447050372) (lf 918828891447050372)) (lf 1564843) (lf 7449976939) (lf 3285391)) (node (node (lf 828746454143238280) (lf 1130537660042870852) (lf 828746454143238280) (lf 828746454143238280)) (lf 15503909063) (lf 132507192107185) (lf 1144021519816441908)) (node (node (lf 130304812916909) (lf 9076536752677232869390) (lf 130304812916909) (lf 130304812916909)) (lf 65426780905495) (lf 1007731) (lf 139653010358398))) (node (node (node (lf 4630814725) (lf 1008918478931460150) (lf 4630814725) (lf 4630814725)) (node (lf 9002839869819446395028) (lf 140753998102608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8929278100447367282850) (lf 3277113)) (node (node (lf 401421) (lf 137998642053140) (lf 401421) (lf 401421)) (lf 1548461) (lf 132507057873101) (lf 3416479)) (node (node (lf 1400995) (lf 17181925456) (lf 1400995) (lf 1400995)) (lf 127556637982856) (lf 16577880275) (lf 117660831105108)) (node (node (lf 97318524510375) (lf 738671708118220820) (lf 97318524510375) (lf 97318524510375)) (lf 189121973370964) (lf 2089087) (lf 12214501430))) (node (node (node (lf 2617368583) (lf 123158993207372) (lf 2617368583) (lf 2617368583)) (lf 135801968418983) (lf 15906676901) (lf 3211591)) (node (node (lf 10182981059645083369476) (lf 137999850012710) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 106115691389105) (lf 9298240007367613317292) (lf 117657945423939)) (node (node (lf 1035927981061849222) (lf 140754334695542) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 130305886822541) (lf 138554908639412) (lf 16912679036)) (node (node (lf 62125695688749) (lf 8781442902787499622436) (lf 62125695688749) (lf 62125695688749)) (lf 1827019) (lf 141304358772929) (lf 16107044948))) (node (node (node (lf 145136138895364) (lf 1130494775062216712) (lf 145136138895364) (lf 145136138895364)) (lf 105565532897460) (lf 16577798375) (lf 3211609)) (node (node (lf 118209782145171) (lf 1130537658700693552) (lf 118209782145171) (lf 118209782145171)) (lf 1663171) (lf 9372026984762366017710) (lf 16107462768)) (node (node (lf 59926403915789) (lf 9003074034455920082956) (lf 59926403915789) (lf 59926403915789)) (lf 16309215443) (lf 1112522164304265398) (lf 117660630319190)) (node (node (lf 16308936883) (lf 9076861023945032040484) (lf 16308936883) (lf 16308936883)) (lf 8523604055) (lf 3260681) (lf 1135012670757371948)))) (node (node (node (node (lf 1597579) (lf 123158188687412) (lf 1597579) (lf 1597579)) (node (lf 99517816152213) (lf 9076897059339120836656) (lf 99517816152213) (lf 99517816152213)) (lf 1990885) (lf 3391789)) (node (node (lf 11745222791) (lf 1130534357749841932) (lf 11745222791) (lf 11745222791)) (lf 2056363) (lf 16040943787) (lf 3408241)) (node (node (lf 12684796045) (lf 1130531063107223622) (lf 12684796045) (lf 12684796045)) (lf 14564253893) (lf 141303419347177) (lf 112163072270412)) (node (node (lf 8707709976289488486564) (lf 792711605111881742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311441649815) (lf 2056427) (lf 12886310956))) (node (node (node (lf 13221568645) (lf 1144037462869262390) (lf 13221568645) (lf 13221568645)) (node (lf 31339772698647) (lf 9076870070726705397868) (lf 31339772698647) (lf 31339772698647)) (lf 7047258181) (lf 3473723)) (node (node (lf 663561) (lf 1130538756333289492) (lf 663561) (lf 663561)) (lf 4228309039) (lf 132507057823949) (lf 3359103)) (node (node (lf 10773348927598900822020) (lf 1130538760896692312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1663051) (lf 8389566579) (lf 139651063988308)) (node (node (lf 131403519221927) (lf 9002803823975835500566) (lf 131403519221927) (lf 131403519221927)) (lf 15101272217) (lf 14093884496544365527102) (lf 1572948))) (node (node (node (lf 4765048839) (lf 1135030265090900044) (lf 4765048839) (lf 4765048839)) (lf 9076653869361651925158) (lf 1892455) (lf 3342663)) (node (node (lf 10268876933) (lf 1130534359494672422) (lf 10268876933) (lf 10268876933)) (lf 141300197695665) (lf 110621361578709332567834670) (lf 11544059948)) (node (node (lf 7181017131) (lf 738665111048454152) (lf 7181017131) (lf 7181017131)) (lf 8707854107422429315212) (lf 8523800663) (lf 1135001674298916908)) (node (node (lf 132503030849709) (lf 828752496758816804) (lf 132503030849709) (lf 132503030849709)) (lf 2056395) (lf 141303419248833) (lf 131955757547606))) (node (node (node (lf 9597722763) (lf 1130512367248523272) (lf 9597722763) (lf 9597722763)) (lf 516157) (lf 16040911047) (lf 3490139)) (node (node (lf 963870386017198214) (lf 138001057972280) (lf 963870386017198214) (lf 963870386017198214)) (lf 11953868503918561476612) (lf 62129856946225) (lf 17046986878)) (node (node (lf 90673421238059478307651596) (lf 6051207674188580175886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 64327403610181) (lf 7986913369) (lf 139650862874750)) (node (node (lf 8929043885775664726162) (lf 9076861025044543668262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1843423) (lf 3277077) (lf 123156845723692))))) (node (node (node (node (node (lf 1106053) (lf 1008905284254859310) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 1044931877553176624) (lf 64324987412517) (lf 64324987412517)) (lf 141302345474265) (lf 3473695)) (node (node (lf 1155085) (lf 1130537656016338952) (lf 1155085) (lf 1155085)) (lf 417835) (lf 1908841) (lf 3178857)) (node (node (lf 101715094462601) (lf 140754334187576) (lf 101715094462601) (lf 101715094462601)) (lf 1630279) (lf 62129722499121) (lf 105564794544174)) (node (node (lf 95119232770189) (lf 7231862345302922264590) (lf 95119232770189) (lf 95119232770189)) (lf 102762974726248130400632852) (lf 7852597305) (lf 15033630804))) (node (node (node (lf 872488965) (lf 1135030263480287284) (lf 872488965) (lf 872488965)) (node (lf 134702591025317) (lf 1153056756886061112) (lf 134702591025317) (lf 134702591025317)) (lf 1892547) (lf 3457327)) (node (node (lf 3288457225) (lf 1130531059349127182) (lf 3288457225) (lf 3288457225)) (lf 12953559221) (lf 62129722662989) (lf 3424633)) (node (node (lf 120958896734348) (lf 140754334302278) (lf 120958896734348) (lf 120958896734348)) (lf 15637995657) (lf 1085498367919587504) (lf 131954281570416)) (node (node (lf 61026184060967) (lf 9002839848374808018958) (lf 61026184060967) (lf 61026184060967)) (lf 8191327264458147414166) (lf 14020088513050138345532) (lf 15033810990))) (node (node (node (lf 13221666949) (lf 138551351017556) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730988573316399126) (lf 1153056760912593012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6778560549) (lf 3178821)) (node (node (lf 10134659219) (lf 137999715794980) (lf 10134659219) (lf 10134659219)) (lf 1040447) (lf 139104127590605) (lf 3506559)) (node (node (lf 1368103) (lf 1130538761970434152) (lf 1368103) (lf 1368103)) (lf 59928551710789) (lf 139104664576181) (lf 1135039058432458864)) (node (node (lf 131403384938639) (lf 6789194542823244169252) (lf 131403384938639) (lf 131403384938639)) (lf 680011) (lf 9445881521099197104318) (lf 13690896460))) (node (node (node (lf 10134610055) (lf 1144052852273938516) (lf 10134610055) (lf 10134610055)) (lf 1515577) (lf 7986864231) (lf 3244369)) (node (node (lf 5838921751) (lf 1130511270421233712) (lf 5838921751) (lf 5838921751)) (lf 1153027620096901296) (lf 17114734831) (lf 13690830883)) (node (node (lf 8633859947400709554314) (lf 9076861008551869251592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 130856783528078) (lf 69826975031351) (lf 105565197107252)) (node (node (lf 1080969475564880044) (lf 1044925280483409956) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8389369933) (lf 1157563658807279808) (lf 139654889193596)))) (node (node (node (node (lf 1597573) (lf 1008918478394589230) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 8560262124484747264048) (lf 64324987297813) (lf 64324987297813)) (lf 140752589668568) (lf 3326245)) (node (node (lf 11610988677) (lf 1130500272888872972) (lf 11610988677) (lf 11610988677)) (lf 1548459) (lf 16175145191) (lf 3244397)) (node (node (lf 119307280490633) (lf 1130531062973005892) (lf 119307280490633) (lf 119307280490633)) (lf 1761479) (lf 13577312604388730732592) (lf 963877534721294388)) (node (node (lf 97318390243469) (lf 8560027918612425900046) (lf 97318390243469) (lf 97318390243469)) (lf 1761367) (lf 1693418338862694456) (lf 123159664853078))) (node (node (node (lf 4630618117) (lf 123158188703798) (lf 4630618117) (lf 4630618117)) (node (lf 6936804533563976614036) (lf 1071984262045827152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925283) (lf 3359031)) (node (node (lf 106505) (lf 1130504671472320532) (lf 106505) (lf 106505)) (lf 12685058221) (lf 68726792233005) (lf 3219847)) (node (node (lf 319523) (lf 138004682096720) (lf 319523) (lf 319523)) (lf 15638143113) (lf 16577896691) (lf 139651064529022)) (node (node (lf 91277957880799342247591950) (lf 9003083042754686468110) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 9076798001593970114710) (lf 9445872513900345000124) (lf 15033860148))) (node (node (node (lf 1543577607) (lf 139653010686078) (lf 1543577607) (lf 1543577607)) (lf 101717107859607) (lf 15638241445) (lf 3293509)) (node (node (lf 945853788350218387) (lf 1130504672680280102) (lf 945853788350218387) (lf 945853788350218387)) (lf 12819292335) (lf 8855504637150434525356) (lf 12886237336)) (node (node (lf 100617059360903) (lf 1130538762373087342) (lf 100617059360903) (lf 100617059360903)) (lf 59928551661581) (lf 138554908754100) (lf 1245268)) (node (node (lf 8781505959233624260750) (lf 7969786163542802956324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810635) (lf 141304359002305) (lf 138552156323916))) (node (node (node (lf 13355901063) (lf 1144052858850623612) (lf 13355901063) (lf 13355901063)) (lf 101717107974297) (lf 7986798631) (lf 3359063)) (node (node (lf 100615582834823) (lf 1130531061630828592) (lf 100615582834823) (lf 100615582834823)) (lf 680003) (lf 17114718439) (lf 1835171)) (node (node (lf 26941055082509) (lf 738667310071709708) (lf 26941055082509) (lf 26941055082509)) (lf 184725470322764) (lf 1144050111280365782) (lf 1135007171857055798)) (node (node (lf 3691421747) (lf 1107975676206120996) (lf 3691421747) (lf 3691421747)) (lf 16980353229) (lf 3482023) (lf 1008906383632285740)))) (node (node (node (node (lf 1597575) (lf 1144037462332391470) (lf 1597575) (lf 1597575)) (node (lf 101716973740197) (lf 9003074054247129382960) (lf 101716973740197) (lf 101716973740197)) (lf 106994141370981130044981282) (lf 3309863)) (node (node (lf 1171471) (lf 137998105182220) (lf 1171471) (lf 1171471)) (lf 2056383) (lf 16040960235) (lf 3309935)) (node (node (lf 972861642219094152) (lf 1130538759554515012) (lf 972861642219094152) (lf 972861642219094152)) (lf 14430036103) (lf 141303419363561) (lf 105565331415094)) (node (node (lf 130304007577741) (lf 1153011674090078222) (lf 130304007577741) (lf 130304007577741)) (lf 103367511432038939215151174) (lf 2072827) (lf 1135039057694261360))) (node (node (node (lf 9463472261) (lf 123157516812342) (lf 9463472261) (lf 9463472261)) (node (lf 9002857884217955877012) (lf 9076861052532334362712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1876069) (lf 3359035)) (node (node (lf 663565) (lf 1130522263658627092) (lf 663565) (lf 663565)) (lf 16980091053) (lf 132507057873069) (lf 3441021)) (node (node (lf 1466531) (lf 1130531064315183192) (lf 1466531) (lf 1466531)) (lf 1044953874094915720) (lf 16577880243) (lf 15033720916)) (node (node (lf 97318524510351) (lf 9076861015148939018260) (lf 97318524510351) (lf 97318524510351)) (lf 15101272279) (lf 14093884496544902529118) (lf 117659958689846))) (node (node (node (lf 4764852231) (lf 1080976068271833164) (lf 4764852231) (lf 4764852231)) (lf 135802505322663) (lf 16443547845) (lf 3227975)) (node (node (lf 10268876947) (lf 1130522264866586662) (lf 10268876947) (lf 10268876947)) (lf 141300197744825) (lf 1957999) (lf 131952335323248)) (node (node (lf 8486322024707295297670) (lf 9002650693891923230728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1062970472097464516) (lf 2023543) (lf 105564660236332)) (node (node (lf 7583703087) (lf 9002803831672416895012) (lf 7583703087) (lf 7583703087)) (lf 2056415) (lf 141304224686305) (lf 16912449620))) (node (node (node (lf 10268778631) (lf 1130500272620437512) (lf 10268778631) (lf 10268778631)) (lf 101717040857240) (lf 15638257863) (lf 3277145)) (node (node (lf 819738705199775878) (lf 1130538758212337712) (lf 819738705199775878) (lf 819738705199775878)) (lf 1728707) (lf 1974385) (lf 16107724912)) (node (node (lf 90671650296583557193433100) (lf 9076861010750892507148) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 14430134419) (lf 1144050110474928310) (lf 15033958552)) (node (node (lf 12282388627) (lf 9002803832771928522790) (lf 12282388627) (lf 12282388627)) (lf 778327) (lf 3293449) (lf 918828887621337132)))) (node (node (node (node (lf 1335443) (lf 1135012671294242868) (lf 1335443) (lf 1335443)) (node (lf 134702322573461) (lf 1153056756349190192) (lf 134702322573461) (lf 134702322573461)) (lf 1876163) (lf 3440941)) (node (node (lf 95667109314694) (lf 1130537656284774412) (lf 95667109314694) (lf 95667109314694)) (lf 1126004373065187498) (lf 1941613) (lf 3457393)) (node (node (lf 12617678988) (lf 1130533262130511942) (lf 12617678988) (lf 12617678988)) (lf 15637995717) (lf 132507057856689) (lf 112163273834572)) (node (node (lf 8707709976289488486540) (lf 8781442890692871716878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 135804250415255) (lf 2072701) (lf 11543412780))) (node (node (node (lf 10000375941) (lf 9372080996614564446262) (lf 10000375941) (lf 10000375941)) (node (lf 65424767508519) (lf 9076897092324469669996) (lf 65424767508519) (lf 65424767508519)) (lf 7047258149) (lf 3506491)) (node (node (lf 5436219401) (lf 140754333892628) (lf 5436219401) (lf 5436219401)) (lf 516151) (lf 132507057823917) (lf 3383707)) (node (node (lf 810742502000967812) (lf 140754334449752) (lf 810742502000967812) (lf 810742502000967812)) (lf 1679563) (lf 8389566549) (lf 1080981569252753494)) (node (node (lf 105015240155279) (lf 9076590800270807924758) (lf 105015240155279) (lf 105015240155279)) (lf 123159866687640) (lf 115457101795695841518534718) (lf 1835200))) (node (node (node (lf 9597689991) (lf 1144037464345657420) (lf 9597689991) (lf 9597689991)) (lf 9076653869361651925142) (lf 7449944167) (lf 3391821)) (node (node (lf 12147957909) (lf 1130537658029604902) (lf 12147957909) (lf 12147957909)) (lf 869299194305118384) (lf 13503521126143666995246) (lf 11678277678)) (node (node (lf 11745468587) (lf 9002803816279254106120) (lf 11745468587) (lf 11745468587)) (lf 16040648847) (lf 8523800631) (lf 1144008873553674284)) (node (node (lf 132504104607919) (lf 882795692287361060) (lf 132504104607919) (lf 132504104607919)) (lf 1126021967398977738) (lf 1157564759124345056) (lf 16107962480))) (node (node (node (lf 11476770955) (lf 1130522262853320712) (lf 11476770955) (lf 11476770955)) (lf 499763) (lf 16040911015) (lf 3318163)) (node (node (lf 963870385950048390) (lf 1130522266074546232) (lf 963870385950048390) (lf 963870385950048390)) (lf 11953940561512599404548) (lf 62129856913489) (lf 810742501865848876)) (node (node (lf 90673421238059478307602444) (lf 9076473702282449567758) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 48933972254741) (lf 7986815065) (lf 112160387268684)) (node (node (lf 1482805) (lf 7969822198936891752496) (lf 1482805) (lf 1482805)) (lf 17114603743) (lf 3277079) (lf 1080958476085788716))))))
set_option maxRecDepth 524288 in
private def p18071 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27b42978b67047608f45b183a313752d9e0978477029611ac4f58b658b820c3c2b7416582ca0a7a5b1c4770aea0c7c29789df13da00b45924577805a2c944f6844b0aed2d86016831f13bd2d7e23c852309212d76097847102952d6e23c8aaa96af2d5c4e24b598b8227c25abc479026605525aac02d0652277a5a9c1a502912d4632d8b3f02912d3e2fc8b4d8c8619745744b4b85d611b41c8830c93f706f4554426384c6012c5a6895d00ca0184031805f13c226ec4e289fb13162d2c19589e4969b27a402580a5131601a40358067138a27ec4f089bb15d61ab4343848d09ee13e44f589f1167b0eb459e4b4b825e0bac1c9830d0cb619fc30b868b029212340d584f713d62cf44f8426393d2012c4ef8b4512ba00b4052898b00d201ac03389c513f627844dd82630c252d26232807513e217e42fb86430cfe1a3430b848d09ee13e459e89ea8327064c0c1829e968f183c4f64b4580c2017c4dd8b438252262a1d6c3ad0c312d0611480e2956315cc2ba847b15612cfe33f86168c2704bc174848d09ee13e44f589f1167a184c30c86af0c861a14324865d05fe0c3458a84a3071e27bc20b847b0b8214a42b74b3d825e052c58d8149047627bc0d1847b0b822bcc59dc42b09e92ce60cb8095068a0d544ef802d05fd2cde0038011087227a421e819713be0d5404a4b3580c22574599c067166302944c54b2f957e1a1a596c25313dd2cae01489b5018e00b44ef82f1004e009446380bb014a27344c5807d004604dc09a811d053e06fc57c4b29825e119420b4b278b561334215854a964b0ba4222837d06010eb6321865d15cd0eae1d583d307592c8e1bf830096430ba402d8395163f2c5458b80e8963b013c074800300e92c6e1218b109633162c2c289dd045227b2013c02b004e25ba58bc2390cb12c5623683950619098e34580750cfe17da130c2610526098a589c037141104f6096813c962304bc2328059029508e634a85fe846b08e41468234961f100418783a4951b01c45464b0d87fa10322e1c40509ce170a54cc2d3153103f601b807b0022025207cc0fd002603e2585c131008204fa2aac33f06c5153e2aa841d0a9d135600c808d14cd134626a841b09a12c262c883e701122acc257817d160f1ae4310c6a10c412c162a08543108d02161b48361010a027a581c49709e92c06167825a95ff106420d84f494bb06c42c98a5c8bd317a434349fb88c611944fd4afd8a5e2bca57dc0c701c52be603e809e941710041ef4a0980fa02522bbc52f0aa115ce2b984250aed281e5048a0b09f2281a562c289158a1ac20abc48302ad10461f48ab4881f10441e5840e95ef0fb455a46c98d92190614486450c812bd612286c30c631aa43184af388f617042b84af185e2115c1824a01859613d24ffc9ff1401058609a816100452bbe11f814a95db0b2c16f45e98bd22bae3298ae695d311c4573c2eb06152b96175805d06192b8e0f8829e95c304cc23f843495bf298c2f84add8be217a4329830a95b712340a48ad994c61a1a331cabf0cc51af632986ad0be119a635e86bf0cd12b5e498857b12652b560af81c895a7241410488ba95a314fc45d4acf8d6e19b6354866c959b13cc04f8362959710d42cd853507bd2b26175812f0c22194c0a5856106192b1e2398490958b1afc31b46a78d6e163c2f6c5ed0d4d2b0e17482fe95830bac1844abf8d5a194a09dc12d0275168e2c885a28b4316442d04abd8b220a8c2d145318b3614c255dca4d09992ae6174843d05fd2ade2d584510a952ad61fe84088a6314c41ef413d841210fc018813c8b6f164c2ae85b695670a9425785a695630ffc5584a5787ce12a452b4ab18b32175453cc2cd0b8d285654486048b630fbc2d84a138b2e16bc2d8852f08a210d2173c13100761164113814485cb0b9c14582e4941f076c53c4a01941e28042c18a1493ff2ac44ff858114252ac62c5857f14052abe16985c8955b10fc09d4aab8266093c0aa4aa9826611e40a94aa788961242552c4810a5e094c2ba4aa383f20a7a550c0c701f517262cc85c8953f19fc327460d8d5e1832307c52f0ae917ae064829e837317ac30741b5837206d414f46778d2a19da54ec59902ae11fc24185c89537120c0aa40f7818e03da525c3ed14952a662cc840509e6171a54bc5cb0ba6213254ac2ad05c503562fe80d48d1f1a943474a938a5e152a548c5970b612a3e3578648951b12140aa4a8b8d1e1a94325461d8d6a1872337c66f0d7e1ac2544c5ed0ce52a1e1f88a858556049233ac6490d5e19d2526c3f114992a061f98a8095071924357868895030ae40924a7f8a820a8c2d2469b8d36143253ec15f03951a7e20c85708d371af435f869a8bdf17bc34f4a7b94a21ac253cc2a905bd29de1398a4e839f0a640e74a7581220492539c135026e0a7a315c6b50c5529c617a82f707bd29be297854e94db0ecc1b9838694ab29542874a6b83e2057c157829e94d30ac406f812294cf049409082b101c529960f7824494c71ab430846838bd21a0c20b4a5d94ba16f2530c0ef0235297e0d88a5d8d8a189e350862694b706c434d86238d7e188a52cc0c70045295e28685a714ab1a74359c6b50d65180635f860094a71b1c304c6810c11294635f86bc949f0a9c16f4a4d8126292e15a8124949310ac20d82b907e6048c2d980df0aa1) (ReplayFast.packedGroup 6 0x26e04d802296572cac03a4b5587260c325a7c58b13b919ee0288b4f02662712339c3c90ce61aa433d4b53863a277a5a7c051009e27144dd8b4b849e2a322bbc4650aed2d162c089ee966b10f422f850109192cce297845716f52cc62418b6e965b00a403a4b258b56132a58fc4f3155d0f56282848c81d303140744369867e0f7a1b2c36507aa0da24f3c17308860d3c5b047ad8ba218de1ff840c8beb1afc31b8288809717fc34a85f48007000c025806512ba01ac598404b80062d140254697859a174c17145fb8656277a025c9e70096000a2bbc12f16a50c7e05d895c815f14bc2b7404b92ba2ccc4f087ad138a11c4097895d063e0bac02589bb0aee27941c9830d0cb619fc30b80bb139a02bc4f78243029a27c40d182dd0a4607a2057c47516f202ba18fc9e10bf6018c4e2847113ba01844dd82eb00960c7a2fdc9dd13c2012c4ae869713ca1eb44e285fb166a26ea2fdc3930bf51eb603687ac8d2f012c34b806d0aee271234bcb5513ba012c4dd8697138a1eb63d689ba8bf70bac2fd4adf872a090458f47ad80d22d0a11ac9b513ba27b411a820d07061eb234bc07515be11ba2fdc471170211be11e8b5c8007279c001895d064e000c4ae89e713c20bac2378b4b065e01ec4f2832d0016009401c803713be26d44b7837f0bf62d6c59689c500ba11c434b830d139a19543578649164a0bf418089ed068a0d3c21b89e90a3e124421184cb0b5627c22fdc00312ba279c237832d13be0cbc2fd4b4b93ce000c4ae846f020e044c19685fb13bd11be4ee846f00f60cbc5ba89e48d2f00dc05a896e88df2784197832d08de04044ee89e513be26d434b89c508e201741bf8033169e0e445a5847513dd2d3e175830d0caa1abc3248b4f06012d2e4ee89e50d2e27141c889ef071e16244f6852f0aea08ec5a6446f93ba27844dd8b57065e27941c9805b05d611bc4e28471169511be4ee89bb13c2279423c813302a6068c2374b57847608f45ab4b4f886e2d3a5bac03712de02d45ba4b4d80ba2d345ae4b9182662a32592c025007a2c944ef4b8d807201ea577c05d15dd2d365a68618970f01745ae4b2d871e0e4459680fa8bf72794001895d13c20bac4dd805b07262e1c238830d0caa1abc2fd8b8d00f6009401c8b9113692e361c982eb00b60c3432a86af0bf604344da80c500662e325c3c9e113ca26ec1c9805b13ce000c4ae82eb138a2e1c099847902aa043411d8251136a27bc0628b1e972b112c28b8ac6972700bc5c8c0c5171b0dfc0694b8793c227944dd839313ce2714099847902aa09441d5875097032cfc1864b4f888627a42c189f113de14745a74b75939a16242c189f113da27bc5b8c52316bf112c5a7c47509211a5e09984790d2e05525a5cb4f06192bee32486af00ba2dd234bc25916e111be1c9805b05d616244f689f10896124427b851d0a2e27a44f58469092a1a5c186431f847a2d7430c86430cba0c341c9832f13c9000e4f3846f000611dc18f89df08862bec4f449fb847a052a26fc3d9074906de0db829e88df27840298003086e2e1c26f802716aa2d7c4e280a51656262c4dd846f13de11d45c842218442086414f44df80a601d426f85f9138a190c32e89fa95df2d2c59f8aee89bf014c26f4b69867e0d9a577c12f15dd2d8624a84b094d729ac0f5446f88e20bac0978243162a196c33f8617082b05340d18af8815f124422683328007000c028804d138a262c5548b8680072e044f08b61000627bc05789c508de04bc19189e500ea17dc33f86170292052c11f89dd082a2da44f44aa983762aa25c0c053000627bc05789c516c626ec5958053015e137c4e24b6385d6090c58a8b4f96ba2cfe59f865a815f2e1c55481bb1661000e23a800308922e045c3400393d2000c4e28051015e278419189e516c22d3c4ee841500e92d3e19189e500a22d8c03a40af800627140288475171a02ec4e68b4f014a02bc4c5896f00ea00b44ef844d172312442918af9081e077c3df4b8f80ea00a44da4b8d80062714028857796aa137e5a78074814f11c4175823b04a62d744dd86190726190c32e830c800711d446381330006278419189e502a6055418f825504b2277c4dd802d009e01d42f986af0c9215dc59280bb13da2734225852f0a960acc0da4003826627a423a82eb00a6054c0aa823b04b226ec26f807500062d544f2839301d217fc34a865913f60c344e68469014e27ac0e3898a89bf068c02985f90c86197434c89fb139a029c4c581c713d6125427e846909bd27ee4fd8b8b93d62e262348ae6970f02ec4e64b8581e6046a5c1c533053d2e0628f849096ff095412b829e96fb1abc342841696bf2d7c4f846978cb6137c33f869696f708a42a84b798a4627c25bbc6490d5e2dd632a8ae896d32da423b844909212bee2248afa96e704bc0288aef88de2bba5b8c58313dd2dbe128815496d3144428f8b6913d52a860818aa096db14742484afb95f612425b5c52f16cf16ac2a54afb8a3a27c220ac5f30d5e192420a831f13be0ba4016830105fe2c941bf8b67069e27b44da89ef12de08a4121803f1376040c57d4b69834e27325b3c2e916cd1056028812f0be617dc357867f0c92185c0a5841508de27bc18f89df16cf00b41808b2506fe15dc4f6822913692d8e2f986af0c9217dc33f861700a2160c2c489f113de)) (q (ReplayFast.packedGroup 6 0x54601289e502260e3c0a8823b0ac209e44f7852f15620efa0a8c12f0006118c0a8814a875b069c2808ada873b2b64246431d93e227a418e84510b5614a42a54235863a27c20e1c235000505460018463075901be0278003004a018c01489ef00de0094027811300c600a44f78133136a000c4f088c70af627b419589df02aa26ec0628b210476054413b8279054e086c165829f03862d0a0aac003004a018c01489ef0af627b40898133118e093c0a8815504ee09e423f82a704360b2c14f81c306c908d623185e8809f08d4027431f8b162792135c00308c62baa11ac9dd000627842318235137609ac4ef843d063e2714097858113de17a424683ad029608ec001858713da14bc4f8839f168e2bcc20c89eb09f22d9c4f4431f804a08d44dd800300c227745a2830b8266096454d426b8656009211ac9dd136a278401280c504d627bc1ce89c500c608d412bc48304ad09ae1758ade84af04cc0a981bb168508d64da80c513ba00941ce89c5026608d419589df063e27bc241830b02aa1a5411d82570c6a1d2c13582df055a0a9c1068a6f13d908d64da89dd000627341ce89c5026600942c089ef0906055419583bb0476277c11a830b0a5e1a542b7863504d607fc2a8854f13e211442e785cb13d214143e04407965e12321cec00308c600945b181930b0e27bc30c89ed0c860cac34689df087a00cc1cac61313d22e5c4f8431f84822c82185c00308c60bac32c830a832b093c07c406f8afe2792029c33f06c1012e1f884d4805304cc59840278d6a19aa012c95d00962714028804b138a014c0378027004a27944ae838f000615fc2c289ef13da27c41d1852f137600a44da8b191666277c21e802d169227a422885ab0a99012e029806f004a2dbc4f240298a5e000c0148b2d009617cc2fc823b0d5e190c57986490d1a27ac22f810b13be06544f48439049313e4246419588ae2daa085c2e9087a2c8a029c06f004e0e3c01289e512ba000c4f082eb08c6014c18686530d5a17c42c289ed165a26d4001857f13de2ccc4ef802d00e9009e037802513ca2574001857f0b0a27bc4f689f10a5e042c4e2846500a206544dd82530c1e2bcc24089eb13c2009c175898b00ce2a844da8add16590656001857f13de16144f6810b138a01440ca8b2d00ea26d40168b3313bd0656001810b138a11942fc85f70c8619fc32e8617162208ec307848113c20bac5aa410b89060944307406f804a013e5a789e4809b2cec2b7402580062574026838f004a0e6c4f7839d137616044ee831f139a231c2bd89f113da013c4e28b1b0486184430a86ad0d2a17c42ff8b1c809f04cc0388485151a054c12481b5044616b42a7404d804a2574026867b072a009408589bb00de01344ae80030be617e42fb804f0d5e190c33f89c50d0a19243468617025e11940a5823b154226d4014819513de000c2ad857b13e227b45a9831d80060ba421e82ff082e12341a2849309ee128c4f48451164906560378aa1136a000c240860f063a27b44ef843b0706055e174830082170e5401280030be617e42fb86af0c8619fc342868d0c2e013c4e2812f08ca2c6c0a48b1113de08ec240860f0ae615d44f68529087612345ac89eb09b22ca41748b52809f17e4321868d009a009418f89cd0006231c0998071090a2a340a9831d04a209240de81b513be27bc4f5843d08c2123427b84f90af627a44f889ed08a20654593404d800627745a2831f139a25740858051009e01344e289bb131606ec0ab410b82160e56012895d00ea00b45a94263825e052a085c10b0049064e097846513f5042e2fc86430d1a000c2c3858113da27bc4f884810a5e2e744f5845f063a277c21e848d09f22adc4f4402592ba2784029800308c60bac012838f061a194c35685f10caa1abc324826312ba278402981930006118c1758025071e0c3432986ad0be2042c32c86950bfe0c7c4e689bb13e20b7413c823b1639042e0888b8e804b27840c983951376042c01289ef12ba014c0018463063e27344f882dd080e271456486ad0be2191c1314407849e09e21cac02513de27840c9895d00a60bac58a83950ca61ab42f880750ea200a408889b4823b0b7413c4027825e2e240d58b50804b27845c0819312ba014c001846305d60c7c4e688c700ea00940168029004e277c4da811116660efc4f6843b13e20b7420380a513162bac08e807d0d5a191c3438b39091a27a42d984f709f217842e089ea832725740298b7b13ba064c4e2846f137625740298b7704c7257402982eb165601d40038263004d11be4ae80530006118c175846f0c32190c59b419393ba000c5a2800308c60bac4ae805303260e3c18686590d2a17fc32986ad0be21954357864902660e7c24189bb163a01d411d8025004e098c0aa419393ba000c5a289dd12ba014c18f89cd16f2190c2fc8075005a009c4ef84830006231c2c38b4713da27c412b82550a5e115c2a581930ade173c2e581ea973b000c2c389ed13e214bc5cdc5c10add2cae0298b2a973316d42b94b378cba0c2a0abc06d026609640ab4263863e27344ae800300222cdc59c8262968f000c2c38b46972f11445b54b8192ba014c5bdc5f90c862de632e800316eb118c5734b5796ae000a5a7cb4f0005012e0278b2d009603a25a5c13316952dbe0018133151a09445abc57f13dd) (ReplayFast.packedGroup 6 0xdba114c58b0b12160c4c78993132a2dc44cb422387620bcc19380650642263c2c5857f0b0a26144ca8993132e0b74240852f0bf6183c2b785a704a6092c202836707b20f3c1a1862d04f608a411181228c5b261c03c810d12f6033c1bf8737004518661a48ab88b5b13542d64617815a000a30ac1a303c917fe2ff896a8c270b4414f4611832e14540f245bd85ba146c0f4405980b2064a2bbc5770a1216f2203cae709fe101a2ffcafb0b6517f655f821a8b6700bc2d945fb8a5e08d22fcc28b04c917de1f68a668be7119423889e28be307c411845e98b8a26122e3c2ab0245171611e8b4c8b87018c0de45bf950616e22decad90b7116ee2dc843d00661a2454781568aef01542bb45b9887a12322dbcb3f170d16ce1a58ab88b5316a410d45b187a60f641b145af87da04822d6c0ad016e25aa2d4c65d034205222d3cab507fa031a2d2c365037b06f42adc47f028914b605680c1130514a62c88a56838711940e143d588720f52026c47b009914861528b0889bb04cc54e44d98b3a292226ac03700f5128e02f807a892704445a0446f89fa279a096c12d155911862c88ab2882f0fd42db44158ba22a5a209c3f114e90f262c885a885f70ba417d42fd85d20bf20a6c12f02990c36175830c829304bc0a443bf8b2616e21d6c5930b7d0e8e2c985ba873f164453f43958b2216921bdc5910b4d0c7e2c985bc863b191431942798d0209e2185c6a10cc10c26354862c84eb1ad413a424d8d6a0932182c6b50cbd0a2635f828886031afc31742ff8d4a199a144c6a30a5909e633e83c884eb19e41e4426b8c7e0a2212cc63b0511095e31e8288849b18e414442498b32170a10dc05d15d107f62cb85b083c70b2c50741bf8b3229e20dbc06d1555059e09a816682a716642e2414b8b32171a0a2c13302a5050e0988144828304c40a0413f8262050a085c2f1060903ee2cb85ae81ab04dc0fe40c585ee0dea053c131027d01be2cb85b280af101458f404f80da2d6a012c0691551001602b805d1301000e06a802500de018403d8003018a27841758463014e0e3c184865b0cfe1a2c027805d138a00940378061061627bc2bd89ed0caa1abc32486850002001401e803713be25bc21e82ff069e0c72053c0d5018a2784027805d138a01bc07c824f014d035606289e1009e01744e2806f004a041c053c0a713b90316012832513ca01bc001858b0afe16144ee89ef13da0e8c552406f804a26ec062805b00de2782069c063026606ec0a940c7879e0d9a062c04f004a01be037832513c901be5a780c5004a01bc4f289bb00b60c944f040c5804a01bc07d89e480df0094037802916ad01be4dd89c5018e279402c804f00061194012832113be10f403789cd038627ac23e857f0b0a27bc4f689f10a5e2d92037c9bb138a035406289b50216031c03789e4818b016402780250642277c06389e5000603141bf80c30066193434a85fd01a5042e0018059009e009419089df018e27940328465021a26d4061864f0c9a19fc34a86170bfa2e4c4b7812913160c3c0858059025e1052085c0c713ca0164027823b048627bc24080030c1e16144f640fb864a013a06ac00313ba0c7c4dd89c5018f016402783250049030e019810a814f000c2c580fb13c901be001858b163227740a589f0809f27840128003009e01bc4f2858b0afe16144ee89ef13da27c408680290a5e271405383948053018c014406f809e01bc012810f0006278423180c3138a03544ee80c713762d8c4f789f104d61ab434381b7139a0b7413c827b049a000c463848d09ee29ac0f441b78006118c0e1848d13d613dc59e41a18c8618620aac5c10ae5052e16e827a818f00940878039000601840638b4113da15ec4f78253073e2a8206ac06f0006118c17585870b0227b44f789f10a5e2e5c4f480d51376064c30c86430cba1a34186848d071e13e411a89ea81ab01bc012810f0006118c03080c7073e035411a86ad13d61a1c12440c3804a013c087803913c2000c031814b137605544ee802913de0cac2bd89df13da08a413b80e30476030c5904155829626ec012806300de000c4f084630b0e16044f689ef13e2055432d867f0d162e5c4f483d504ae27320aac0030b0227bc2c389ed0a5e27c423182eb061a0e3c11a8b8a8297000c0aa89dd01f716044f78483073e09645a340d5825e0bac308865302960c3411d838f01f501be0128003087a17ea027c00313c2009446389b5009e01bc4e280d50afe16144f789ed13e214bc1d68af3072a27ac08383011376273409482dd131609d402f8223043606840df81b68343027c0f18af903d2020c29081a0875b000c23182eb0476094c4dd839301d22c5c186439580062bcc4f58301023a2732180c12f08c60bac28081a70386052420986190c86197434c830d09ba0e3c5cc4151867e0d6a06ac025009e2794089806f138a26d44f080d5137605444f6832b13be0e0c3a7423588f62e6a0a8c0250656277c0198150838704bc1d64151800610f45b189ef08c6070c1ca40d5804a279408989b505d6000c030832b13be10f4019815113da15ec1c189ef0602094c1cf864d04ee03ec34a81ff018603520a8c9b5004a279419589df0066000c089812f08c60bac0a8830d0caa196c357867f0d0a192430b868b16ba009419589df0ea20e7c4f7855b0469))) (q (q (ReplayFast.packedGroup 6 0x261e169814a930b0fb4534498181be19fa4bec111156925ee1f583ff0b9a103233fc2b9024518a61f5867e86030c0431449778abe291a122c1ef04d20264122496f82b6074c290496b81ae259e1bb80ce8d1b0ab42ed830c8c37026434681b10c46186a4aec2ad15210eb61fc82c70ace0eb2463c2a704e60b82333c6670d6d0c7e26d8309858e0fe418f4211861208423dbc2cd0b9e0b823c7c403037d1cde06f811e8d7f115409f46bd8bb603ec548843f88a210fc26746b5884a2cea357c3e706f51ab60ad84368d53164c2af81ef0d920e8a352c14f04ed18de1f686368d4714dc24e46a187d6176c58645fd8b1e17f41d143ad81ce0eb4529812a8c6f175431b469d8bea186c0bc43bf89b60efa34dc2ab05c11a6616581df05c51a5610985f50c511a360ad81d502f91a2e25783e707911a1615c8a9088c30f9c230468186e60ecc1cc467f8bae2c32333c66d070d12fe0a78b00896f12fc25b84348c6b0fd433345a5859216921e2c6390a1a0f1431a869c8a53136c294467d83c21a5a335c3730cd30ecc2ae83870cd20e8a25cc3eb056e0ffc2e682d11522054c0a584b90cd518f615b863c8cf70fa4204467989b60c7a2e1c3f90b8519de1f68a4b024600fc04580d7004519860f782a30cc1091615f83f701ce158409582450c62181231ec3eb0c7919ae23d8a128c7b175c31e46678aba0e8a330c2130612197e35b83948cb70b3415485cf05c6196654083f3032e2a422fdc2a903b617ea329c3b91569194603480228c9f136c31c464d863603c41d5464985ca0444322c3fd0815190e1b685288c7f0fb4319463d89862a4231dc3e5073d18e634d831e8c6b0c141a946338bba2c32317c5310aa118b636086b3073d185e16685d505c5183e1f2853f072918362af8a448c1729ec1ca45ff8b1e17f62f686c28bf70b2c17145e987da171a2e2c5670745170e160855f074516fe35c830b06a516f6164826d149d16b602280a68283113c0a045a987da2a122adc3ed02490c36164827105c101d6028847100ea1af41864533889e00ec09f44a380ce296224ec0c901a9095e0d8862704ad111e034855a887f10ac2a844378bea186c0be441b88b6012409f4407808204fa0f4c04503d10c0e29980d485fb116c024810a82cf12740b3424f8856106c2a8422d808a08b4096423988be101a0f4c44f037308940a141ab83e2097a012ca33004a02f44b3413d890a051209dcac315061232096c459028504261e583a881a703b40674059889e04fa012c02514320304519403188b6050a012c059004a00c411c89fc80b300c44fe8025135a2e441928327146e28ec2c58a23049e16b2018c0d3146e01644db803114760cb4514803306fe0c9c5198a2b04361954547815705fa10dc223834b13ea25dc01d8101831e04fa018c0d3146e16fc01289ad00b226dc069803113ea16a451b403188ca28dc02a8031087e042409e812d144605a4080868714c605240d181ab03ca28f428d8a428203123427b810103d50426232860b0c1a298c3448149091a068c27b858b03d2288c080c2dd1485034e02c89b706560c941978a29145628cc51d803304361954547860d157216cc1a2897701a603f40898109144617144e040d382d2063c09689f480b300e402c89c100c2040403d4059804a04a44d64025804a01641958a2880b300940698325065e28ac51d8a3308c606e2012ca37027626dc02c8a3b004a27f41968a2900660dfc069803b13ea111c193815715f628aa09dc05f007201ec08680d3144628a4196858b1475034e2518059147600944fe8327065e28ac51b80d30bfa191c09d89b7020227041d583930bd2099c130823d0f6d04ee019837f05fa055c1a284471626063c4fa405980b2034e2de8a3280b328cc2e1807d00be0c0c4fa843f00b228a41908a2b08c6123434385fd13fa06ec04f4059860627d402f8a330b86016409d89fd08ba034a181c05f006e28cc03e818f012a04fc20c830301a628a402c89fc8be7037c15883f1024504ee01a843f091a1a24547860d158604ec1a28169162517a60868a228b87142450c805f0b85016623281b90b7a01ec02c85b90a12170c50c40598d121a1c5478a630bfa28ac1928a37018626dc0868101144601644e045c389fe28f40e08af88b7b02dc4bb41b9807600e401b89f5136e25dc2d983790ca213fc28481b9147a290c50c813d038216f451145bf8b16288a2d6c129138115de23285768b530b9c2c28a3e8b4f11c402e81a70b51156e0e3855a86f316fc2d9422386f214dc06740058006185c0028989064a2634111852c800b0014001830706ca170c29645a584e20b7a24cc499045109ee28484ff13a9092e0f8822e84870f4c1ec8366832b041c0ca423980c61692114c07f02cd04762c589c6800b000c002852c81d311cc22485110921001630b8981000603a44c6832f064a0cac4c785f31312261c00282290bfe1354030811d12f9064e1f885c6823b086c08e865d130a06840c9411d843619740d08263132e08ec08e42298212044c2f4897c81d3185c4c080030762088c4c4800504522614074823912fa0e4c3c7840f05ba1dd211cc0610b5903a62388079020e04344be897b07260c3432b865905fe08e433b80e9076a08ec121837f070226544c38993065a115c307898f021611ec1a2899109fe) (ReplayFast.packedGroup 6 0x1f7c29487e1148212a43e541858c22061408f86a3053d143605082ab059a0b8c05084050b320aac1668a7302a606fc27584ef0c36135c54c8a4503ca14341388a4d0ed61e443c987810546190a30dc3f3144517ee22c854c8a5314a456488268a53150455b450d814212661558a3685c3023c06e811e85ab0064009809e836314dc06a40a18fc61efc05087df036227742fd86851502127c04387a70f9629fc3e941b181420ab43a9830d13221a1433f8a811302114410f81b10596059417084cf062a0434088835509220cea0d8c0a1150226441568753061a19fc10f8685130211443ef859709320a7c0d882d502ce154435a8a1b09b61e9a0d8c0a1055a1d4c1868a671502021c342849f132226043ef82e503a2143418a8aab0a521fb40d888068a5309a4513450d8fde202440c84db02b60a8430d41b182b6075c26d82c10361085e0f282e28363085c36286270bde06c4056850c878b0f3458740a181421efa140c3f101ba2baa050c7e1145627942fd87df15ea299c52680a104e6291429482a30f5d02863b1878109b6075c1b683e709520f14321850d01420a0452d4af584e21d8c52284db058a29343c0836d09520fe431c4a2b93ca1f7c3f085fb0ea628ac52687af0f4e1f4c3e5873707ca12a404383c4945717ec17281d105462934294c7a70a521f2a4f2c7df0ea62bd413887e10f420a945158a7b13c92bd617281e505961a6a142c0e70509101e06f8737118e06ce149840682d70a840b5820b040206ca56fc4ab15bd2bae0488120959712045654ae982b60a841264adf8a82168a1e4c2a30791081e30e824d040e05e2519c7f910ba200c256886a8ff328cc25487f8946728cc40049dd856e277256ec2b7053d2b6e22a84ca95b3006c00a809e8b1f15841d9858e8a6b0a1c0f6853503592b262a18862956f14fc4114ab38a720ddc06a40c78796031a41cc55f107107ee2cd81fb053d2ac61878338955f106427a425983ee097a108c21104b12ab63608634955714bc2b8447788ee10d2554c52f062a15c2533ca6710120b0440b4083838a020a316c287040205da142c2c10ace2bd42e241b38c821aec2d141af83660a140d740498c5a170a018c04900612a96005801300f514a61b68528825b067c0ce80410259291652287a69543010401f822e90d321a441c883c90d3157c2b08868953f00440038094953b0ac406f84070e6d28ce257885a8d570c3c2008a32863b0c743554575890615d254dc1350266072a285c5ef0a152a5e58385a2952b100c2e444f188aa13320b2c59d02c913b627684f1086927a62cd89e882cf1e840ec87de8107020c0b34a8d8a7a1a0a545c37707bd29fe1f183c48a6b051c12d404b85620fc42f98413009614d44d6440793fa101c11749fd845e11641194351860a009c1a883c70709182627289fc84d718241354a79854a183a53ac15b09c90fbe1f784c100dd29661668a5894bf136c1628a5f0cb129be16284db036113961528303160e1392535c4810ae1299e15e82c510790e662b083730766039c1cc4a598ba6283a1e2c36d03ae0b1426d83c4897f0fcc540819700dd018e02f806303910efe07784be833306640934217857a0efa0c4c2af042e062252bc5d905c9289e2af8a269073157441c4a5583e2096a1a9c36d06a506260c4829e949f01ec26a8039023d292656785a0948b075c3ef4a43861e28fe2008360947b03141ef4a3b858a18d210ec21d053d28de16682e0946716c41d344e789ce1722515c5c30f710efe2af83be94530c3c1994a2394e2284a507c4e7141d07f626081fc9433101427389cc87570c5c1d54a0f880a052a4fec5f31081026e04e809a848f06b4143824693f72be40038a0893eb152c118414580da05124f8c54b046512c654584b081c3036c070802293df11642a549ed870616ea3a1c7410e8610d23fcc4ab0ff114d606d802286e30dc41cc43a18b322abc1ef84810a6a0e842ba41258246049401f809493d70494091803f141127a60fa829e932f0bd44cb49e7855e067410b829e93cb1f4c3d0837b87ca12ac1bd44e5895e1392080c04102011abe254836d14aa12a435749e3883604fc01d833a89cb02240be44e389c6139421a49ad8562048a3dbc40106cd19e623289ac809700240254659858a19e22cac2b70cb10a262ca828887470fe41d145c585821712345c3fd16d1115e15687b686070a94345421f843e0c0a023c457008d26461f9899093c304944c9809487470b1c1d145c587ea171233bc2b50ced277e2ec8a948ca3072c0e6807d0ca127364e6836693bb13240fe49cd95f201ac1b0430381920c0a023c0470215270602e8238873b2a3c55c4149873a0522229c453008627024e2c051038527061aa810a936b01044da49bb88922db24dbc0490d7d26d622a8199027d1afe0c886be935b10e4246413d80e204f203ac39300e9265e1798360932b11e4248469180ba070a25ec691153e2b0a25ac4b5097a10d224dc59d09360f7a4c9ca81007e19fa2a4c2f105ea0d5a2a3c5470a9210d218ac425083215420bfc48f062a0cc20bdc17f050205ea4c8c2b901f516fe1f385bf0d151a161f986848cff0fcc33f498187e626024c7c40106360daa39bc2b10e6d19a61fb82c706e60f8c2a18668930f17442748986931b155c12e498b81e2046a4c4c2d10ae9)) (q (ReplayFast.packedGroup 6 0x166c2cb88eb0a0a13fa278c04108860184019859b0b2e13dc3d98463091a16ec3448383151e186427847b389ee0104221806100660d5c183859b026224ac1a486e915860cd4325803b0d1e04fc0b48b6109c6250a3d4c44308c612343448a8f0c3200bc44b404180c20d5c2ce859b0b2e01044968455099613dc3d9892b08c613fe2dd838309e3152c498404180c20d5c4f784f109fe1ea41c186eb1182250444d88b50082222a460c59d0b36165c09889b508aa226421a848f099513fe1a587c70706252c43980e9128913c61ab89ef00c2118c460834b06f21f1c28484ff070623d44a684f112952306030835713de118c3d483830f8e0db42dd489195c227923e4c7d10aba1f223d5c4630a0616e23d4c94b136a227a364c48f0bbd07a60c780fc80c31eac1ab83070d9201840f48897066a08b449885970f52224449647a9889e16742cb87b3099507a611689310b3a0a742cd82970b2e04c445d88eb1182113c0f489050df610d423c847311aa072c49781a70f5124162ce859b126a28ac24784350a7e1baa460c307066922ee1838101089e0cd2030c6c900c21eaa452c0a701be03f2448c34f02531f3c29f87c680c30114552822d126223f4030858912510186022810f00f6017c03088a502522302017c02f146d1ece28e89348d931eac1168357060e16742cb87b306920d2c364844f112222d4265851113c922d6227859d0b3604c44a5889b020223c445a843508f211cc46d85a7129122d6375832f06fa24e2448c0451117113c44589b50202220c05f88f0911721c444d86bf017e223a364c34b069208b44458891045a26d448186c912812246448889f0b0e2262445c30711151ece3d58357060e1f1c3d981e911172aac19a47b386ae165c3e7853f0f560d5c2cb822d0b3a1ecc4a284631116252c4da84550996227c27b8378911710f42318503091a1a243438a8f157e286a439c30713c91ece48286e90b3a166c14b829b0262113c21a847908ea097446f8951047e1eca3d5c357116a21cc3d587c70b2e1f3c28a8ad090e70d241a588b9136a222a3d5c357116a1eac2cd85970a9622d4148829b0466050c01d804110e602cc44547ab8522165c14d845508b227f445c88bb06921f1c3e785450f552ade2c2858b120923fe2c388fe84a3166c2cc848304a215c2555c03b154b08940868aa501c506e602281b894b7296c4684a8d891e1f521acca8d0c8d0d5e1ee83d106b226d41ab4a9b8b2e16642ef4a99853a0a44053814308aa067a4d4c4770642243a486c3dd07a226dc4d4835a8737166c2cc890d11f20e6c48b48f98b0215ec47c851512291e8e2bd88868343221443a829d052e072c3d18876829b06840a644778262113c23b47a3834e1e8a2bcc59b0b3212042bc49ed920223e448288af0a0627b253fc02d0c310abe2ce859b05e60aba533c8f9121e161c48a49ef8b36165c4f748e18b361664241856e91af299c46b851511be29ac2bd88e094d7166c2cc839a94cf0bcc2ce83dd07ae0f44098857f11c22b2c22c858511bd23ce05f88d48bf7166c2cc8a6a873712041cd856e8aa724542c2890c8a2b166c2cb85148473233c02888e90472154c47a4239887615ec47b847b11e608e4475455388b6166c2cb82270aa5145611385fa816302c447744f18a2a13c252dc59b0b3215bc2b8838f047616da4aac55d12a916de2db84bc88ef16742cd82f308ed2826020818f141129562ce83dd07ae0f4448b890905e62b2a522c587126129062cd85970a9528f62c08024946f0d3c56144f18b3a165c0c884f08af30e6c2bc4a2b85220a5c2cb859905be1782513c9330b0223f2467c59d0b3604c4178845b08691106220837d06920bea1eac3d5119e23e423285b90a1223f21eac2f30b3a0f742cd83d707a204c41ea8acb086a11f45138581122d289e59a8581129d0f5622a845907aa11942c388de87ab0f54364c58712950696231846511a5052615686c880ab01540d2814894470aac08f4a1b8692110c573800115850526232814894330fa458649f58552078417149a9831e106a25ec47115c911be1a7802f097a11ba3ffc7ff095e215a364c5db01f51af615685d903f9199e16386348cb3164c0ad86c90cb1066631d85450ccd06260c483d1033112fe15b84be87330fdc1cc4301857e0c02354c3eb0d79194654d86508cd70fd433542c185821aa226fc40109bd0366152839481a703640694959817a02b44ac496392c602944d443d387ae0f741b343a788020e9a1b5c3d306d50abe242843483330abc11281988017006400580948f0304c43c049f187e601ba4f2c3d707ba0d824eec2a715d91e4607081228f0304d40ce46a388aa134a069c37701a5186e1f98a8100fa2782021c043023d07ce0f9829b03ea28f2309c421085e134a069c1f301a500260048007013d137e26f83608c2316640f886128b7f117c246406780ce01a452a450d884a10642a543d9826204dc1ec450b879e28621ecc433084227d21b5c3d906d513be119852f13fa27c2275c4af054a16fa180c3f701ce04aa109c3010425061628586c4814302843df40ef81de053c13040a181420b340c288c70ea50d7658585ad023d0956043835c836b09540da418581420b3415582e301420b3454c850d0b320aac539840502a606fc27584ef0c36079452681850a9e) (q (ReplayFast.packedGroup 6 0x2d8201dc033121207a4022891f069200bc01684431586191c531844f05d216742cd813102820164007843508ea11e4097892511a6248c5b9822711f500be0f48357006604c401d844f08ee24240178045123e0d244f2807b8b3a166c23984350e66145c4934045806611dc1ab80610a3a249a017c033007611dc01788e903d20d5c27b850700c2247a017c03b006611dc43e853302d2242422781e906ae16741ee83d70b3204c40208101123e22542218349005e192c347807b09ee13ec022892080f716742cd8b61124211cc28c8733086900ee0f4803300fa21f401d80b7112900ee03d803b06ae0f44053407b83d200cc484891d02e6247c1a4803b06ae0a441e8813111d2028c44a80b911a615dc37488a300be01ea05cc18f13c9028e281843d08de028c05c8921088e228a0b9c033121207a41ab89b50082018444a88e909ee16cc54786890146228c05c8447166a248205cc1a506f101f60f4835700fa02e40b9888310f626d403081bb10e213dc22f837883770bcc0f483570b3a166c09889b508aa018421a84f708ba11f41bc889c83230bcc2ce859b02622444489845508fa10d20b9c32505e60d5c2cd813113de05cc2c2857f12962544030834f090212da0b9c2f30b3a0f741eb83d1026224e449d84550af62b2c49e40b980fa07a41ab8941136a010444c80b911dd01f617981e906ae16742cd813100fa05cc0c8890f12860d2423e843508b22514192893706fa0f5c1e8840910a906460c88913064a04c42cd859d05e611f421a84590aa506461928190833f06f40dd83d2832307a41a4835707ae0f4420487ca82e701f4179859d0b3604c4440888508fa10d422c8887027f15ec2c2888914d621fa03ec1e909f601f4440887b08be04fc43b817306f221c20b9c4d706ae28241e9413f83d201f443d834909f6135c24f835703a2149c3e6407d83d213ec26b849f06ae04c401d813f03220744293807d06921f3203ec1d10872019427d84d705e60a74148829707a205cc03d81cd114204f402a88d080f701f403d802301ae048a0b9c1d1093e0a74148819f11260d340b987fa832304fc0c88459064a154c0f4835703221164188813f09ae127c1eb83d10b2e166419284670a4a0bec55b82dd0812178a17dc1e906920ba422f8439092a0d5c2cb893b08d60bec398835910b111ae1c188b7155623fa233c1e9069213ec1ab87cc862313ec26b849f11ce149c47a8349064a1294476419185e616742cd8131062210d209fc03b03d213ec24a849f121e110c1a484a111de119c09f810102d2064444c446788b20c944a281e9121e0d2422182e9092a0d5c49b837d08821cc432384b10d0611ac233858911b2251c014890089630df42cb853d10b1128648784d706ae07442938325126e128422c8945094b0df442b44a186ae074426b829702620abc4f188d914fa069c408412f88ba11cc23a84791242249446984950a5604bc341448f929615ec5358024891b23e452a41e98066246c23b892b03d200cc48d847712560bcc2ce83dd07ae0f44098845915961454513434f8b3a165c35141e9926215ec2c2893314d624a20c8c4b1005d063e1ee83d70941029e0c781e914d2029a030c59d0b2e2b6a022c47309ea07041b140418b3a165c22a819109a500ce019890b00820304473404180660104449834f116201141ab818f114a22ea020c0330082243c1a788b1008a242c1ab830700c2239c35f8911069a140c3e689190a362792030c087008200cc1a788b1045a01140e88a99044a299a020c03306ae16742cb844f0082244403084ca869f00cc1ab83070b3a165c1a7891108aa132c4f2851312310d3e0198041121e118c4858307066a0d3c20c8459091a245c52d8915121e0344014858713d912360198041121e10e4231890b0a0612343438357060e0f741eb85970b32123c43988d10943111c1b1434f808200cc487834f11f2245a247cabf14c60bac0978b87097a15942b386830fce12943e8434f806601044878439121616742cd8131069e10d4241847b11a22704489434f808200cc487843908c6242c281848d0d0e0d5c175859b0b2e1bec36586e9094a1a0c29e854b1229010601983570b3a166c2cb8131089e0184020891708ea10d437d86e909521bda094c47313c901060988033089e01844858357060e1664020834d1126040447385070fca26542af855d0b6e2342030c3071232145c4f240418aae16742cd83d70b2e16641ed86e90f9210d41d283b70d922462019c35705d616742cd85970b3204c403080330082110c1a7844f02520d243e786e90dce1f4456184350c8e11742398475091e1f3427d84a1129e15643414129869e113c020806106ae04c4520859d0b36165c498838302521f5c37584a9151a10d21a7c04100c200cc1ab8597069e1164278846309f224c41c187d70f8e12a42dd44f98c322a0c3d544f1925625141a483830f8d0d3e020844300c200cc1ab82eb0b3a166c2cb8599026213c41a7892b06921f3c37486e70fa22b0c3e684a1086a191c27d845d14c6250c3418ae108f623644a38563170d0d3e278804106ae0d3c1a485030f990d3e231804108860184019835705d616742cd85970b3204c427f81010f52225c27c834f005e24bc3e786e90dce1f4432384a1086a1a0c23d8559126513fe231804100c2) (ReplayFast.packedGroup 6 0x22aa0d0cad30416083c457419f88921474266405180a224b20c8c05f15f101b614b829b04ba01b412f418f859a2a520c4c53f07ca19aa0b9c5e1161905a61e883d7081904ee29f866a8203173c0df40a3858a1962007c00f0de501ee16581df05bd01c615585a480a300b4001817111d500c614e8172801f01c400786f307da18cc37980510e5e0fb40b48a71005a0a7414880a3001e135c018851b0a26067403d87030e3e0c2405cca7b08c100c637983ed02d2028c2cf841f0862152c01840a381461caa018c031017102fe13881e2806b0f2c1d7402184e60b9200bc43d006a04ea007c017001d00761548616801f003c05180bf0de5003e213842d09ea040417982f501461bcc1fe8363038a0704010800f003a0ef40c480950bed0626216841f09960fb415a8a7102e700b40ce414d829a1972051c0a302d30ff437940b183b602c20abc2ab05bd005e20282f3002e0bd400e8acd06c1052626086848283150c536413f87e60ae434281fd0986278209ec5d9025f130c4ae41298572049a051c59707e629c203ec2c904b500c6538829b052200b403e8031025204bc01688cb05e2246405188be825f00b44658111120e082c1dd812e825308dc0888230806300c429f85970df500c61788919088a00b4148829b02521c34118813d071e0bc448c802d11960bcc493842705ee00c43238abf097a238c12881b7075d04f62cc873d084e10c439a856f12a904be2cc8715084e10c42b789550e1d04a601688cb0042003c0ff820f01c622fa03ec2f1123201f449f837d0e7102e617a82f712a60f7a03ec101017201f420741018172109c20f849080a30fb402840bf885a107c55d807a81730bcc1788330816709cc4ee40b185962b52054c2a90cf9029e20183de81470e0c107870c80fb145c038407b87d21522038c3fd132d01862ae802480b30ff41ef40518b320ffc53840458832108c267404185561a6201dc2e505be0ab42ef4033892e2abc2654031806a055a017c3eb029100b6019802f125200b44678031008223f411389310b0a15f401d40418b06162c01dc93308ea24aa019c03b005e00cc495403b865200b2019c033005e23f44f78a44806700bc01688cf0062089c019848315ae00b4467803308f200ea019c02f005a233c0198041125500ce019802f005a24cc01882270af624c201dc02f125500ce0168031044e00ec01688cf08f611d4240802f11d6246c49888d5125624bc21d8690805f00cc016845b05e216742cd8321112200b4019832113ca00b417e890d00660cac1908045005e233c20d83d70b320f6c23d83a500a224e4476893d098a14243ee855d0fc901461eb802d08b600cc190832b07b6233c23d83a505fa2434022802f083601440388061045a06e455b4051805a116c0198321119e11ec17e890d008a00bc20d82f10b3604c402c82e700f6138c028407187ae00b422d803306420cac1ed83a505fa2434022802f0836166c2cb83810a9601c203dc8e911ca233457788f680c322cc45688b900c222f2038c923129623d44a88061898a14241c887dc80b316144a588f5098a014628487d4808b00cc017802d0062106c14b832d12820624019802d065a00bc4a089b711de0cac49b8045123a233c22d82f10b3a166c480805111222362028caef0b4e251c23d8942808b00b417c89a8806700b40198051005a00c402c8227008a21f44438477027e220202cc045005a233c22d82f10b3a0f741eb829707a20a6c098805900c221f443c82af159611f443a825d111208fc0d0406180a20166022802f005a116c178859d07ba0f5c1e88131136e247c481847715960152022c03b0089015651e8940808b0c1c2ce802d05e2166c22d8891005a233c0228051060e04a44404045808a014443b88750b4e2212028c02f017e02cc47889b5111d0116022805111e62332028c02d119e11ec18380bf11ee160411c88e4808b00b4467847b006222242c08879044e1e8a020c477025100ee0168033921a0bf2017c02d05fa106c1ee83d1093e024c1ad402d807600b409e8071033e00ec23b802f03d20104098803b005a0abc22c8477005e01cc0f480bf11ea15ec19d8a6b11ed00b6016803b08ee00bc0f480330082140c21c804511ce234402a80511142070c1af8912808b07a4016802f007611dc01980410a0629fc54786890cf2233446b83d4808302fc4774033806600ec23b802f03d20d5c05480b3114e282444c4033806600ec23b802f00e60cec1d8839a806700bc01681e90a0629fc54786890cf20d241ab87cd0b72117c471851b11b900b601781e906ae00b401989110696226c05f88f1141202a44544033805a00ec23b82f3005e07a41ab859b026226d422a804100c20d3c25b82af08fa00cc1a58899113a223c446843d138900ce098803b08aa11dc019848d121d00b601d8357053a0a5c098802d1222064422a804109ae0abc47381cb11a2069c3d2402d807611dc179802f06ae00b44a0804101622302016c02f005a01cc01d847706760d5c2cc843d1572191c5478a630d121f440228061037613dc2df4045807600bc02288db08ca0144131823b0abe15e40124045807604c41578459091d00ee0178073066a00bc0198909005a07a41ab8131089e011448f844306922b0c325868f007605a402c892100f613dc563405989f6))))) (q (q (q (ReplayFast.packedGroup 6 0xc461de867a861f14ec1c543098ea21f6c17ec3ed02e10b8615a82e0831b024454340b383b602ca0c0c181031a0a7a17dc54514e90bde06f811885eb03740478a2285e7166c551420f841e2df2177c4a906a50bb60ad81d302f90bae152837a85d329241c342e784520a7a09ec3f3027901062ee804085bf0b442b585c88583179c05042ad88ea0ab424842af80ee2a04048c08d0122008a156c44b08920a1214ec15b0029083e10786f085370fac2ed840a82970b4c0a54297876e04a420783eb0bc109d613a8aac8473290c2e08b0e841f083c57b421b87da04a20e5c21b0395083e1d883b7077a083a10dca890d86199a107c2ef05d61b5436983f7041e19c41cb85570aba1b6c11c86d0841f0ba417782ed004e097c36c867f01a2082c368853b005d08361538ae284170e241e1838c839f10142734187830e02520e6c4c30b961a120e5c3c3078215741cb41c587da1eb20e1c2b90c3506fe14981ce829b0ff4029410180ba053410d400d801a040203cc00d00f106ee00681ba837b00340de414b801a052a007c00d001d0686006820e81c300340704175801a0832025c00d009505a6006820a8137003404d4137801a072a09ac00d038904ce00681c2825f00340df4105801a0732011c00d004500765c180fa802b0b1452e400d8dca1bbc0068015003a1bf40828429084210cc3668071130a05d42b8854d05361b8c2ee8976813f148c28f8684803f056c537400d803e003431f86ee801b1c9408287290d9e261400f870b0546150400683b90e421c8c1f2801b013e1cb200dc60b0ccd0036385854107da0a8c208800d0e3a03441f38721072a1adc3368a6d0ca61c8a006c3ed001a006c09182df0b5d007e00f8727003e04143a38741026a1b5c2f480d1025e1d241f68133026e261439d871307ca150430786b10d6e29443368a6d0e7e0fec1dc840b0b860e8c16e82d9131a1c6a09ac105003e1d1c2178429084210cc15187130e86261436b412f855604d200fc6e505561bbc097810514e60f44210800d003e10cc55a8169077a0b741ec854b0dc2038c0d04171877a2ad2097c43308520b2c16682c902e20b64097429183ee259a145c42b099d0a1615c89f082eb04141574031852200c20b5c17502d50a0e1418534848f0af4123427f855a1aa2107c2b1041d09961508ade82a709fc316410188060ab416685cf02a60402124c1f701d62c020a5c5cd029504d609a81370b3208de166829e83fb165c56e419f85a60a7a0b8c42f08520b34500416f83de0a12098c3bd081d04be37e86df0dc6136c2b8860c820b04bc0828724825f006c09885d90d7a0ab41f9812f024904c6082829d05962b642178429059a13d421084330e1202843a1874501320b640eb84db133d04a61db8ab4820b0a741f58429086604142eb85db0b9a1cb40b8898502de19fc38587210a8604a416781310e2e15c4134897d144904a621784290e0e2b6427a8129013226ba0b8c1050bb61b3a082c99102de05c436782b9053a0fac2178429003616a416582cd0b2a041456c84f50d1627820b8c99107d6003400f81710bd20b94249864482e305c44c8416f884210cc0b74171884210cc367816f930a1542098c133026e155c2af855d0e2e1c8c07982cf04c904a6393870709b61cb2082c5d703f9027e2e88429086609244c48a0e80a30ffc4c3401787e604a200ac017059a1bf400a82f50866005c16682c9085215c40288015051604dc0988231045e027c21484210266157c5018237137e1b3408289ff05ca12442ec82f2813f04c400b828b002a04dc11882cb0dbe1b740ea86f514ae0bca028c01705921b8a00ac017059a1bf40b780170596005400d809f00a20b24210843302e21c040e980990aa226820b8c433002e0b3416484290ae205bc16580150036027c04c817103a61b720b8c55f134505be00b82cb0dbd014602886ff0a861c12028c29b002e0b3416482cb0a7600bc3a287190e121c4415083f902b60b0200bc42108660a5c2cc859705220bdc2a686dd00a20b8c2ef84f70536165c21781330262232446f88f502de05c444f894b0c26067c1a28355128a2454232801680a30a5c14882e30dba0bdc2108433052e165c2a6842f0bba133417d82e70e8e0144283829b11e90bee21084330b2e153414d894a85cf108421985970a9a04c425582e7119205c447a42f7852e0a442cb83d905eb09cc36642f3884210cc2a542f18bba2862173c7130a821d1a16fc2b501290abe2178421149a0ad4265878083fb003400d863d03fa025214ec597057229ca14dc6e10a821be214bc2ab14e5098e07382690ac20afc532423383e209bc119425f8b220f9413a42518a8619aa120c44b1525054e0de8152840f081c1e4409387e613240498150847b0c3c1d3423987fe1754166815282970ffc1f58153037a052a11bc241047a27e203cc07900ee008a116c36f0cc62dd20dec47b1522125c0de41bb892e11f40dd422792b2258a007c00f0945083e007879081c3003c070420d801e13b2025c00f0095082e00784e28137003c04d41e9801e19420e6c00f0ced072e00784b6838b003c25a41c3801e151a0dfc00f097105860078160837b003c50941bb801e10d2011c00f004506e62ef80a083330f940cc41a78bf60ea20d2c59d0b2e112426541a1805a068446288c9041a) (ReplayFast.packedGroup 6 0xb41ca41bf8136015e02b84f301ab03540df420384e21262090cb0b0b5a04820fec35712d6008a0fdc55d0ac220ca0f9c593086d05fe1bb817e82970f940a540d591c207ca066c0cd01a907ce14c8328803b166c00e41e380f2298401141d586861eda0ddc281150e02341a641a58b9e085a09dc54304d204ea0d0c4af0749065e12181bb0b6106060ec8180831719bc1cc40d98d4e03620c3c7370be6002c54f80fe8307100419f837a82a316642028368826b10ac1144053867e100402989cd063204d40a8418189b60a720bcca6907a2037c13982a7059207c403881810495005e13781f10566037c00b8611045e2a8403f818681ab14e406a416b94ee231c0b2c5d303c9055617980c4815f0a8416180ae8277098c18e858e81d703ac12c40e1854616443598206815f056c255859101c208040b580ae81c3164434e8203152e05e206dc28d0bf1032e1b986730731032623a89ba81731ebc0f787b8815f0754356408585ba0282036c3bb0665019e1cc8a150601018e2ae85ff1475018618a80ae80ab12ec2a8404d84de07c454e403f87e629a4342843f132100ce1dd86aa800f1d4c06d821b0c7e1a84003878306121dfc01985e901a20b1c0c44033800e18dc3c240318a820a8c00d400787da2c342f480d10c6e1a841848275000e1e243cb82c707c604ea003c6a107da16a42f4863707fa015401f82ab0066018401880070596078c0af838d070d001e03083090c6e17a406882750aba001c2de857301f20094254876f0eca039c0eb89be800f01841f685e90012001c184863701a209d41b682ab0aba293c1fe8409044e0134042832306f901862d4808b061218dc2f480d104ea00fc15583ed05b20b740c181db00c206840318637041a019c036804d07a5018e2ae857303fa0092030c3fd01c6002406585eb07a60f7416a847d06c500ce35083ed0b5217a431b83fd00aa062c0cb830901a209d401f82ab0aba00cc16581e300c2038c04781e906d608840318155111202ec47b4061819207ec2f58165034a132c20c856f11ee251c284893280671a8418486370bd2034413a83ed0b520ff402a818b011600cc03081a108a60ff44e6834101c20c4c265805f08920cd2030c63700660ff42d485e9007e021c15583ed01c6002406580c907a60f7c14f833d057618d4360830504561d5202ac30901a209d401f82ab09a20494005807f0102038c0f9805505de02e43cb405580aa16f42b9806080ab0b6416e89e9053e0874118854b12061434225856f00a909d63cc879b0f1a0f9c254853f149229b211cc3eb0bb610320fec4a90ea905ce529830081730f9c163866701721b043ac802703f9052e1b9835e81b71d4c06d821b0ee207143be814b061218f43bd83e707da0ad4163812301a204ec3b9414b861207143be87710eae18a43bd82c7017302e431a40db8ea6052c11c83ed02e608e43be83f9058e1dc41f682b50246292c045859707fa1df406883ed156a0a3c14b876706121dcc0d080db04ea0f8c189833d06ca0f7c1b0809d05bf1ad406242398ee20fb415a812301a21de44bd877b07ce12a411c8ab506120ec43b983730a7e0ba211cc129076e0f341e78239081d052e3a9814b0ef21dc43ab81d901120db4152859f05de0fb426884610716190c35c83fd09ae0c2c1158ab5067a0edc586892d12e60d841ef85e100160e8416f80c483fb14fc536414b8e9a1d4c0fe877b0ef2052c54083ed0572049404081c30eae076425682c707f20db431c84d707fa0d9a0a5c2b90efa052c3b0427587c609d21b2c3b107fa04a43ba87730aba18d41b982750d860cf454483b906c50a3e09487750ee608661f1825083fb1d343bd81c30346079c0fe877906da02644ce41fd8ef207543ab40b183c6057c16581fd1502264c33f80c9043202c40474163851e058c09242758b260dcc13a40e186ce0d941a1831301c1073e0ee81ce84db09b42f843b9860e0e5a0a9c15315d10e962568850872b0b3c57143878bd6038a1b5c26d072905a62a78a168267165c20083870a620f7c099816906320daa1d1c3f300190bbe25484ad0eb905f60ec817c84570f9c17741bb8d6a06ea10ec22b04390bde13982f6803f075400f410188e20402106c2c904190e6e02f84d4872b076c4ee416b8b2205aa1c6c03113cd04ce159813301f50e2e3b8876112de1dea1c4c389101a07643f4438983ae074c3f94387880218ba0ddcaff03750d3e0d8834e82ff0d5c0bf4383892e11cc28884f487030b2417940a78b32029a067c299019e0582148c41d0d3d03d607a829086fb281c1be8a2d0a0228c21bec4fd0a0a28ba16ac49b09e9002616a800901c508f61ed8ab3053d05fe1dd823c826f05fc09b437b9516026a0cfc59902be067a093c2b5011e058406e8126862f0c5c19b4379960a207c29f881a82130f34084435f8a7e0e1a10ec02d04390d6e045835781e20d5a047c08b011d0d661dd864c81631a9404d80b086af03b401143538116066a08cc0ed01ae04621a6c3bb06990d3e0b0829e869b008c03c898a8537165417283fd02220a6a145c12500fe0a7c10f849d050a107414540078026001c07143498bae04fa187c30f0509023e047802282fb0224256817c85a7122c253850e839f057c2cc82d309d20a7c53e81cf06532dfc29b8574802b056c26d80990029)) (q (ReplayFast.packedGroup 6 0x1f4a033c7e10f7e19fc06b827105560c3400a838f00ce06341df80ef03f208d404e80d480cf1efc13884570cfe03443f182c70fa608643e540618aba0b1c2fe401b881e043c113401585fa005200bcacf0295005600a8017100e260440a88130a7e0ecc2c88a6907c217cc4078737010e0fdc40580931012019c0658399015a19c41a886b30419005e00b82c30036018443288370c6a02640b940618256006e00b801500c2167c3df82ab00e20c342ef81e1009a20a441185290fda0f94152801a80c303fc030809382f20132030c0ff05560c3403881d105860e3c41388291046157431a83f70132176436186c5104a2a2431384db0d02007c0d780e50fda051c03040178fa6005400b8135025e024c166816a825f04bc40c4135802e005409a814100e2059410141418fe220740e9815b0a7e182209ac01501fe01c4101841503c903fe42689811039005e00a801701fe04ae09787b881ff167c16887af056a037c0f8826f046613bc12e850d028a06aa00bc015002e196c41381790281005e00b8093825e20ba00bc015109a2074049801681c31ffc25584a90fed036e41a896f0fdd03662f0854f06f2291a05aca8105720fcc145403f854616440f7826b0601005617e803f01b207fc00a859f0a9e14a407082ab071e03fc09580db03a21a5c2b98869016904ae4098245106d036e1f2812b01b6019c40440db94b21f8c06d87b88257026452c8031102d03fe15582a3059201c4138830d03a2174c07f86b10c761f4a07fc3f70b221804528862301fe0b0c04c812b01ca0a0c2fa815b0c6a201207fc667102d03862cf838f01520784294854f00e215cc4348a1d016b02ac05a80bb136225e40c8896881b70b0c151859101ce07bc2b38301075a180c3038605049a189c31881a9048d036600a82a30a820364427801b07ca211206cc015026a21142a0880b0fe2074c0ad84e510820fc4161809907ee0f941d98067105e0b4407086030c4a04ac0d680e5028e03fc1f88123051a036c12d855704ce0362070c3b307ca0dcc0ad85410546164430e802701c22ba412f8a6d070a127c102833d05f209540bb4135802a00fc42282b501fe048c285811e807f0bf401f40ff81a2033201fc7a7002a167c05081b9013200fa066c3730766066201fc0150b3e179c54d82cd01fe0aac0ff838f034200fc1f88a8702a2171c06680d7053e04d4062403f83fe00542cf85e70a9e0aac2a08a33007e134435886b71356180433689eb13f60c041f08a23106e034453640ff85860fdc526803f0d621adc35d86010c4619b4180812b01ca1ee403881d105560a8c2c88271050619040ac829f03ee03fc06887d30766052a07fca23022a022c03c403f873e18ec1f38854802b00fc00a814901fe18fc3f040ff81fe18fc3d340ff8c7e19fc06b82ab0bb20c341c78a810d7a04f454f80ff0bb21af409e83f3055627ac18680990b6a0e3c41c857312fe039c3dc414985fa00540a48a4d007e0fd40a9886b102a200c04c818082a71e9c1f885c701ae034452683f50132054c162855d0766150c128866703961b043618307004e17b4105858d05f2121c157833482930bf401f87e10cfe03440a4880f0cd2204a0a9c86103021ff20a4c099058a19fc068814910aa216c26d831f076604ec12886c50396189c5a681d7035d0526162867f01a208643e9401585fa0052031c5d70291005601f83f502aa00545268593109a202c3f882c705722a041f781d3108a021c333853b0766018c360861d02a5005652682fd0712202c3f880151095055601f8155042e18a433f80d1108219a44224155807e0bf41fa8593109a2104405884b058e19fc0aa81d706da211406886c10d8e193c1b983e3004e09e424f8347061d055618f884a807f00fc0aa817d0fce2a1c1f885c701ae29341c785970d7a05a4432822103430794038417d949a0aac0be814100e20594186417d859a1af40d24155807e0554426885307fe0c420aac03f07e20e3c2cb82b902aa213c2ad867f011a035c1a4884f02d30cfc1fe83df05be27320aac97b0f7d050631b881510c620ec097c09900cd00fe01f812f0282055452c816882ab0aac2cb8a810cfe264c2ec809513220c3403f821f053e0b3431f87e2828304bc0a08a811326002c04a807f01020554314884e82ab07140aa8844825f04bc054813d02d318fc437412f825e050642681c510a504be31e81cd109d00fe0ff812f02d2050401f817d10cd00fe01f827f10c905060ff814102fa0bf4437417d89a218dc519885d102a200c2a78529013202244ba89fb135505060ff867f01a200fc13f886d10be205c40283e30542056c0be861f0cda050201fc5cf007d05a60978169108e211410d884882d304bc0f3838903fe087426888430fea06841bc8168843b2a044c9800b012a01fc040821d05fa213a10ec1550437173401f415585720fcc2cb838f080a086c1ef82d102a904be097821d0456219c31b8862845719fc1f9865b10ca176c2ca8648843b2114423897b109104be097821d045608c431b813b107d08c609d883a845719fc32d82210bb60a6a110c13b1079087610e87e10c6e1f9a10ec65b0d1a1f8a097c12f05fa086e09d882e825f04bc10bc2fd109904be3df812f0f8908361a385a080c301c4138826100c212fa103c33f141500b606f826f0496) (ReplayFast.packedGroup 6 0x65c0ba824280030dbc116866500020e72042c9810ea502060eb809900cf1d6c3ca815b07f2297a01aca85005900861338139004200d43d0804f80321d4a010c2a70ea626042f980df00321f843e5822f0f4225bc1498020806b1ebc01a82690f7100d63d78201054200d43ef85d30bb21f8c3a987e100ce0b1c03880330fa6056c562863a806b1ebc0ec80350fc6173c3a987e1015e00cc03840358f5e0a841fc80a300660b241338156804706dc0118485090611fc26f40239696013c0ca8338804300cc0ab401985ea006415480110036260406f873714d205e4139830901160f3c069835700460bdc08a803500be13bc0fa8af3131d006605081e100420042006c7df0fc2003400386bd0eed00363ef87e1010200344c08010801b00344c0802d0bb20064172400d930207443d787a101721ee43e582a1011200b42ec803302b60af400d83f30d0a0c24006849f03e61f8a040c7e10fbe1af401640798c2a00ca020c26f008101de3f6882709561ec202cc3e9067e0162036c1d30f41019e2c9859110dd00c61bf803080ab136c02a406386ee038a030c7b1104e0bac41140338ea61e9c0ed87a103be1f7c01987e100c2074403187e3054a1bb400d87d30fb614fc53c86b10d7217bc1dd811903761f2c1b680890a42190c35784eb05a60a1c0ae84d7091213841e3818f0d26155c144820e80c7077c2da81b880671e9c0ef80a100c2076c16585cf0ea600cc33f89810126006c06e8a8101ae02341a687da8067077c050806105960b6c2cb80630cfe006c06e87db013603cc0194063849206d4075406183be021202ac185082d014621582290701011e10f824f05cd006633f86bd05560fcc2ec80fb008e00644c98a81001603f413b84930592277c04f833a80330aac1f985d9152212cc07d84510d7a006c5408019061100e60eb81d3100100de01c8037144501361128120808307c400d80df05622a7439b8a6913020c2407a84ef079a0f2c079808f075e019408a4031818619d41da4027907a09a4414401d80a2257c05289a0803304fc0e180810265004617e8011009a010401682f5149a006c18482b500320a440858143004e14a40dc81e1006227d414982950336022c00e81fc80630784030826705ea293415a82d700aa00c403180d701da088c06781370339018e15a8161011e066a030c2f5056a04640ab834d052a0d4a013c13d0cfe2a0415680d70116023c03c831680330bd415a807104e20c340f08119069a009c2ef4011809a010401682f500360c242cc83a3059a02a42b685290032021415a8119069a00441a7401980360c242b6802d059a0e8c2cc82f5149a0ad40ab826700aa0d3c00c817e80af26840568a0c80ab03c403b811701a21f2c3dc87af0fc20f9c3304051817602ac4ab4041805a006c184804d0082035c028808f078a2a12028c04d00361934184404d80360eec184403581e2043c0328123079a00d2020c2e1056a048c08f835b021100c615a83cd06ee049c11e402f942202ec4b2402d85fa1efa013c08b1501007618d807700d9006e00d8985003a005415885f3130209cc059804d00f60b2c46385df01be288c54e838f030e04545898056803b007400d898503fe03fc2f9804d108a21043f8882f0a7e062c181401d803a006c4c282b1002a0e3c0af802d058207740e788690ae6178c50f80c1146900764c0801b85fa019a00bc01714f1004e009801500ce00742f480d10c6e006c01382a30a8203343da81ef04d2084c1314027804e199c361863104c61eea013c83f0276219a00ec5e901ae037416585db005e1a6c249840e803717a406b80dd01a218dc2d480410d1a02fc138801b0b220a8c2a080cd0fb2199c16386c10c561acc55e80e1031a0efc0f68215049a05b43cf401b8fce1f5c16385430cd60f8c05a87ce8027019c009801d0036005402880270cce00c436183e50c62098c4164027906604ec424401b802a019c0098051003a07ec1c78573002a014400d88310122214a00dc3ed057218f433f80630bae27ac00d401d803a009c01883e50f79009e0098067002a01443e2401d802a019c00982cf0f860fb415c863d00c6175c0b1801d132201543424013802601840fd838f0ae6019c06c802704d204ec0b78848804f19fc06b80d1106620b433382c70a860ecc36086c304a2072c01385ed07c60c1c105858d10560ef417c8487055e0cda048c26902dd0186033801300c2167c2f0813080c31ef404e801300ce150c1d980cb1502019c33f80d713260ae400a82cf07da0e3c0f580c5012201841df80ef01aa0a640de81e880c30fdc03040d5859e0efc077829903f208d40f440c580ce19fc06b82b90b2e005416783ed071e058c09282f30102031402c40cb8bc2153c1de8a38816b02341de81e2813b004c03383ed002a041415a81230f7a03445268543076602744298669108502760a782cf02be02d404e81c8816b0fdc1c782cf056a057c17984bf062a15bc077806184ce01843e240138f8202d42a0806712f600542a780130f3a07643de81eb07660ef450840b580ce25ec3e14013871e0ad408282e1033e004c0df40678f5e019c3e9813b0f71024e54d85df016a19fa033c0150f7e019c2cf82ab00e2077c05f835d04e214a42a780cb07e2171c06880928197167c3fc84d1144227cc1048093819a))) (q (q (ReplayFast.packedGroup 6 0x13dc0064003800600142ed8085002202c2002c00300260fcc2cb82ab132627ac01681830035000e00f85db0bb21f7c00185ab000a02140048013012e173c0138a81003601c457c8aa906b100262ed80090025000e2ed801305560fcc03780090bb2176c001849f00261f7c2e783f305562a044f58af9067e0d54035805f066a121c1c18a3f0612006c3ca80550ec5007e2ed80310026176c01981a3001319fc04280110011004e2ed8085003e004c2ed85d9007600143ef85cf0101009e0eb80668027176c2ec87df007600140eb81a3050a02142e783f30b2e0aac00c803509b20c5433f809909ea004c02382d905ae267c4cd84db004d004e2ed80190b9e1764009403b8bb602142e785d907e600b400d8019008a00ec02040458b2e131c1038375011101061558045024a024c0ea82cb160500ee00c80138592004c01d401f8022007a01fc0210066068c02781e4807b021c543403b80f200ea01cc0390ea6009400c87be807317cc3a940058f4e001401982850d0a1d4c16585cf010a01c400d81570cfe2aa404981110206035c1d5818c800b021400280110eed001604280110ec61a14142815f010a00cc0024031804201e2016c0170ea500a6016874a804700b401481d1005a00c401182cb14ee030405d84f7001a167c0ab85290a9e002c4b04023804600b2018c02d0032059a014c01900da1e9a011c1d100e1006e00d8308800b0adc2d5812c80071f7c01c81d90fd500060288005065a274400089cf023a00a44dc80050642272c19689d1000600044e780410046001c4e1834500ba01642c289db13ae15fc4ec825315f900a6002832113960cb44e8803d000600044e7805b0b0a276c4eb857f13b22e5c57889d3068a140c11640058002273c002832713a2162c4e3803f139200c44d9804100ca2e32002c9c9007e000c00089cf13960cc403e8ac10caa2a3c00289d70afa11044ec89db0192274a002c9cb00020cc403e803f000600a44ea8ac10cae0bfc4e4844b0092271c020800509ee13ec55389db13a610945b3400580060dbc1a580050a5901262258001139e160c4ec89db0a5e2d7c2a585d7009100a64e58001066201f44e4803f0006273c07489d300a6275c2c4857d0882271c4ec864700522afc57289c280a70004029833080fb00044e7846d08d211c44ec89d5138600a44e3858913ae014e5ca89da807f014c00089cf076600fc00d8786807f00044e7807d010600fc4dc839300fd00fe23a8001139e00fc4ad8107138e103c2c489d70482175c55340838002273c4ec839100ff272c193805080fb0004208800680a700044e783b30e9e274400089cf007e256c020811c809314bc54980850aa100060008050800b0e6c4b640018092274419289cb08c6014c1db8005065627241de8003073625b41a585b30c8e2afc000844700f9016613d822c80a7014c4e5832500a1014e02989c900060124183833500b2001403f896d0736043c3df801903262c4a03fc04913a20d2c03f8447000309ec000407f809227442d98647157e118c03ec9c300ba2b9a02cc05300920c1c19a89c900060164056898280b30eec1c7804913a2118c1cd896d0b66191c55f8ac080a70cac028c03f12b5012601f832f12b500fe05e8002804300541788048802b01643a981e10f4200cc161815b004201fc15185910092077c2a0803f07e20aac00a8a8706120c34028851b00a500fe0ff87b9017209a410840218ea6016403f82a303fe164401981e103a21e840ad82c30132008416e82710f7202e401f8ae904ae1f6c36084d70b861e3c3f1402180b21d4c0f087a100fe00cc04c82c302b60a8c0ff859100921af42a083f1055600542e380d70612153c068818d01e2008434a89a703da02e4034807c80430084134830d0f7101fe3a980490be61eba02cc0490d7a1f82024c049055601640f081d109ee18fc00380250f421f4c3d782fb001a1f842ec830c80b318fc3e540498c7e00ca020c037005a04342f440378016004e13887be80171efc13987af00321ee40838113021a0aac51180370cfe004c2e387e106120f441f083f102120124005809503621f8c03f8236807f0afc01f401383fe004a00ac1a30029007e5268006802f007c00b823b000e0fb431b8411076204a418480f90ae617143618a890ace0fe407388c306e2016200fc00708220ec41fe8239002e17a406883ed02520c2400f876f01161db200fc2c90b52001c1f6812906120ff450c8411076208e400b8041149a021c2f480d10556007c3c5875903b20a9425586670d821874359817b04ca168c09c87690a7609b200fc55d07ea0ff4003837301161d7433381d90d861b145448627072e0c1c2aa814d012e020c00f82f30eca040411a81c7038227e2045c189029614fc1f2827d0cda197a00bc007149a17a406883ed0c6e1d7c1fe8411025208e41d883090f36005c3c640418c6e010431f8798808318fc00385e901a20ff420882c704721e5c1db830903121e22012c73701be26b43df82730116023c0ab8033034627ec012851b018d009604280410f7e022c139808f02ae00cc0488737034627ec06f89ad07962a7c2688a330372026426e80251331024606d883a804b269400d83090082037c4d683cf047e00942b48af30f6d023e158873701be1efc13981b2811709cc15884068113) (ReplayFast.packedGroup 3 0x400d87528003000400683bb0ea5001e2f9801900490006000800d00e600243a940018556100400383f10326104c19f8001001e155418d83190096063407b80631516029c1d4859b0ae1003e0038011000e2a1c04681930556104c007833f07e210041d381a707bd004600082ab0826064c006803900c5001e03982ab000e2ac4514844d021603740214001950e02341558413032629341f8800d00e600142f9802301ae0d5c0c6811b009a14a42a78031000226f400e802f005601a403589f700ea2812006c3ed02e2005a004c01b04e22e12002c003000a008435080a0800b0fcc15580030b3e0b8c1648b0d0142)) (q (ReplayFast.packedGroup 2 0x8c00480010006003403885290a9e0b344af800b02ad001e01c80070b3e20743b5801900ee1fb401180090002018435c8621001e201c1658157006e14a42a7895e801f00643f682a512de0bb401e8820800f0284003881d0006209a003c085109a001c3c9400d8142179400285de80130bf401f4001801a) (q (ReplayFast.packedGroup 1 0xe43a98023000e14a42a7807b00ae257c506805f016e2be44b840078f7e00040028003002a008c13885290a9e002c4af40038f7e001c0ff80a10ea6) (ReplayFast.packedGroup 0 0x5200b417e80030f7e005400282ab0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18071 : (runProg 6 (evenMask 217) (s18071,get4 s18071 0) p18071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h78 h79 h80 h84 h100 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s18071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5499 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1309,Z7637,Z1309,Z1309⟩,(R u109 (R u103 Z2419 103) 109),Z3460⟩,⟨⟨(R u65 Z227 65),Z6008,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1470 29),(R u113 Z2615 113),Z3763⟩,⟨⟨Z593,Z6512,Z593,Z593⟩,(R Z1736 u36 36),Z2847,Z4322⟩,⟨⟨Z1122,Z7082,Z1122,Z1122⟩,Z2152,(R u60 Z3061 60),(R (R Z5024 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5620 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1345,Z7724,Z1345,Z1345⟩,(R u113 Z2510 113),Z3531⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z6132,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,(R u29 Z1505 29),Z2736,Z3830⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z6588,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,(R u100 Z1848 100),Z2881,(R (R Z4526 u32 32) u106 106)⟩,⟨⟨Z1146,Z7115,Z1146,Z1146⟩,Z2229,(R Z3179 u64 64),(R (R (R Z5322 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5720 u32 32) u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1370,(R Z7847 u64 64),Z1370,Z1370⟩,(R u49 Z2527 49),Z3596⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z6264 u104 104),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,(R u29 Z1566 29),Z2774,Z3882⟩,⟨⟨(R Z931 u84 84),Z6656,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u109 (R u103 Z1911 103) 109),(R u60 Z2959 60),(R Z4694 u48 48)⟩,⟨⟨Z1184,Z7390,Z1184,Z1184⟩,(R u45 Z2297 45),Z3242,(R (R (R Z5369 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5843 u48 48) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1410,(R u49 Z2577 49),Z3675⟩,⟨⟨(R u78 Z502 78),Z6444,(R u78 Z502 78),(R u78 Z502 78)⟩,(R Z1655 u80 80),(R Z2813 u39 39),(R (R Z4262 u20 20) u84 84)⟩,⟨⟨(R u93 Z1076 93),(R Z6860 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R u103 Z2024 103) u104 104),(R u60 Z3009 60),(R (R Z4968 u12 12) u32 32)⟩,⟨⟨Z1242,(R Z7531 u104 104),Z1242,Z1242⟩,Z2329,(R Z3312 u124 124),(R (R (R Z5410 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5527 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,(R Z7662 u104 104),Z1321,Z1321⟩,(R (R Z2483 u80 80) u104 104),Z3465⟩,⟨⟨(R u8 Z263 8),Z6024,(R u8 Z263 8),(R u8 Z263 8)⟩,(R u29 (R Z1483 u13 13) 29),(R u60 Z2633 60),Z3794⟩,⟨⟨Z600,Z6536,Z600,Z600⟩,(R (R Z1786 u36 36) u39 39),Z2859,(R Z4402 u48 48)⟩,⟨⟨Z1128,Z7086,Z1128,Z1128⟩,Z2160,(R u60 Z3068 60),(R (R Z5038 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5646 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1349,Z7761,Z1349,Z1349⟩,(R u113 Z2514 113),Z3563⟩,⟨⟨(R u8 Z360 8),Z6152,(R u8 Z360 8),(R u8 Z360 8)⟩,(R u93 Z1528 93),Z2748,Z3861⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z6604 u104 104),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,(R u100 Z1858 100),Z2893,(R Z4546 u32 32)⟩,⟨⟨Z1161,(R Z7150 u104 104),Z1161,Z1161⟩,Z2238,Z3183,(R (R Z5338 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5737 u32 32) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1388,(R u113 Z2549 113),Z3633⟩,⟨⟨(R u65 Z440 65),Z6392,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1580 93),Z2780,Z3886⟩,⟨⟨(R Z959 u20 20),Z6676,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1936,Z2990,Z4718⟩,⟨⟨Z1195,Z7502,Z1195,Z1195⟩,(R u45 (R Z2312 u13 13) 45),Z3263,(R (R Z5384 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5856 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u60 Z1417 60),(R u49 Z2587 49),Z3707⟩,⟨⟨(R Z536 u12 12),Z6460,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u49 (R u1 Z1669 1) 49),Z2822,(R (R Z4280 u20 20) u84 84)⟩,⟨⟨Z1095,Z6881,Z1095,Z1095⟩,(R (R u103 Z2028 103) u104 104),Z3037,(R (R Z4984 u12 12) u106 106)⟩,⟨⟨(R (R Z1252 u72 72) u84 84),(R Z7541 u104 104),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u109 Z2357 109),Z3318,(R Z5420 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5555,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1329,Z7670,Z1329,Z1329⟩,(R (R Z2487 u80 80) u104 104),Z3498⟩,⟨⟨(R u78 Z291 78),Z6060,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u93 Z1488 93),(R (R Z2676 u84 84) u124 124),Z3816⟩,⟨⟨Z607,Z6552,Z607,Z607⟩,(R u103 (R u100 Z1797 100) 103),Z2867,(R Z4450 u48 48)⟩,⟨⟨Z1134,Z7091,Z1134,Z1134⟩,Z2197,(R u45 (R u29 Z3115 29) 45),(R (R Z5047 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5661 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1355,(R Z7808 u104 104),Z1355,Z1355⟩,(R u113 Z2518 113),Z3575⟩,⟨⟨(R u8 Z365 8),Z6196,(R u8 Z365 8),(R u8 Z365 8)⟩,(R u93 (R u78 Z1532 78) 93),Z2757,Z3873⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6620 u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R u100 Z1865 100) u104 104),(R u113 Z2927 113),(R Z4593 u106 106)⟩,⟨⟨Z1172,Z7170,Z1172,Z1172⟩,Z2242,Z3208,(R (R Z5348 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5748 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1395,(R u113 Z2553 113),Z3641⟩,⟨⟨Z459,Z6412,Z459,Z459⟩,(R u93 Z1592 93),Z2784,(R (R Z4079 u12 12) u32 32)⟩,⟨⟨(R Z983 u84 84),Z6704,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1946,(R (R Z2996 u106 106) u124 124),(R (R (R Z4946 u12 12) u20 20) u84 84)⟩,⟨⟨Z1201,Z7506,Z1201,Z1201⟩,(R u109 Z2316 109),Z3298,(R (R Z5389 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5956,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1445,(R u49 Z2591 49),Z3718⟩,⟨⟨Z547,Z6476,Z547,Z547⟩,(R u113 (R u65 Z1695 65) 113),(R u103 Z2832 103),(R (R (R Z4295 u20 20) u48 48) u84 84)⟩,⟨⟨Z1108,Z6979,Z1108,Z1108⟩,Z2083,(R Z3047 u124 124),(R (R Z5003 u12 12) u32 32)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7545 u64 64) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 (R u78 Z2364 78) 109),Z3351,(R (R Z5459 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5593 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1336,Z7680,Z1336,Z1336⟩,(R u113 Z2506 113),Z3506⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z6080,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,(R u93 Z1493 93),(R u113 Z2714 113),Z3825⟩,⟨⟨(R Z614 u80 80),(R Z6568 u64 64),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u103 Z1808 103),Z2873,(R Z4494 u48 48)⟩,⟨⟨Z1140,Z7102,Z1140,Z1140⟩,Z2212,(R u109 (R u93 Z3147 93) 109),(R Z5053 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5693 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1359,(R Z7831 u64 64),Z1359,Z1359⟩,(R u49 Z2523 49),Z3591⟩,⟨⟨(R u8 Z369 8),Z6216,(R u8 Z369 8),(R u8 Z369 8)⟩,(R u93 (R u78 Z1536 78) 93),Z2769,Z3877⟩,⟨⟨Z883,Z6636,Z883,Z883⟩,(R (R u100 Z1869 100) u104 104),(R u113 Z2939 113),(R (R Z4656 u48 48) u106 106)⟩,⟨⟨Z1179,Z7308,Z1179,Z1179⟩,Z2275,(R Z3233 u64 64),(R (R (R Z5358 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5800 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1406,(R u113 Z2557 113),Z3647⟩,⟨⟨Z488,Z6428,Z488,Z488⟩,Z1641,Z2791,(R Z4115 u12 12)⟩,⟨⟨Z1042,Z6746,Z1042,Z1042⟩,(R Z1972 u104 104),(R u60 Z3000 60),(R (R Z4959 u12 12) u106 106)⟩,⟨⟨(R u8 Z1217 8),Z7510,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u109 Z2322 109),Z3305,(R (R (R Z5402 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5988,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z1464 u84 84) u124 124),(R u113 Z2605 113),Z3735⟩,⟨⟨(R Z561 u79 79),Z6496,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1712,Z2841,(R (R Z4306 u20 20) u84 84)⟩,⟨⟨Z1117,Z7034,Z1117,Z1117⟩,(R u109 Z2128 109),Z3051,(R (R Z5008 u12 12) u32 32)⟩,⟨⟨(R u93 Z1293 93),Z7576,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 (R u15 Z2398 15) 45),Z3359,(R Z5476 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5501 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1311,Z7641,Z1311,Z1311⟩,(R u109 Z2420 109),Z3462⟩,⟨⟨(R u65 Z232 65),Z6012,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1473 29),(R u113 Z2616 113),Z3765⟩,⟨⟨Z594,Z6516,Z594,Z594⟩,(R u100 Z1750 100),Z2852,(R Z4328 u32 32)⟩,⟨⟨Z1124,Z7083,Z1124,Z1124⟩,Z2156,(R u60 Z3062 60),(R Z5027 u12 12)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5633 u48 48) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1346,Z7725,Z1346,Z1346⟩,(R u113 Z2511 113),Z3536⟩,⟨⟨(R u8 Z356 8),Z6136,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u29 Z1507 29),Z2737,Z3833⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z6592,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,(R u100 Z1852 100),Z2884,(R Z4530 u32 32)⟩,⟨⟨Z1148,Z7116,Z1148,Z1148⟩,Z2235,(R Z3180 u64 64),(R (R Z5328 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5723 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,(R Z7848 u64 64),Z1380,Z1380⟩,(R u49 Z2528 49),Z3613⟩,⟨⟨Z406,Z6288,Z406,Z406⟩,(R u29 (R u15 Z1567 15) 29),Z2775,Z3883⟩,⟨⟨(R Z932 u84 84),Z6660,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 (R u103 Z1912 103) 109),(R u60 Z2962 60),(R Z4696 u48 48)⟩,⟨⟨Z1186,Z7489,Z1186,Z1186⟩,(R u45 Z2298 45),Z3258,(R (R (R Z5371 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5845 u48 48) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1411,(R u49 Z2578 49),Z3689⟩,⟨⟨(R Z509 u106 106),(R Z6448 u64 64),(R Z509 u106 106),(R Z509 u106 106)⟩,(R Z1656 u80 80),(R u103 Z2816 103),(R (R Z4266 u20 20) u84 84)⟩,⟨⟨(R u93 Z1082 93),(R Z6861 u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u103 Z2025 103) u104 104),Z3012,(R (R Z4974 u12 12) u48 48)⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z7533,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u45 Z2334 45),(R Z3313 u124 124),(R (R (R Z5411 u20 20) u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5537 u32 32) u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,(R Z7663 u104 104),Z1322,Z1322⟩,(R Z2484 u80 80),Z3488⟩,⟨⟨(R u78 Z281 78),Z6036,(R u78 Z281 78),(R u78 Z281 78)⟩,(R u93 Z1484 93),(R u60 Z2639 60),Z3799⟩,⟨⟨Z601,(R Z6540 u104 104),Z601,Z601⟩,(R (R Z1788 u36 36) u39 39),(R Z2862 u64 64),(R Z4426 u32 32)⟩,⟨⟨Z1131,(R Z7087 u104 104),Z1131,Z1131⟩,Z2161,(R u60 Z3072 60),(R (R Z5040 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5654 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1350,Z7789,Z1350,Z1350⟩,(R u113 Z2515 113),Z3564⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z6180,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,(R u93 (R u78 Z1529 78) 93),Z2749,Z3864⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z6608 u104 104),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,(R u100 Z1859 100),(R u49 Z2895 49),(R Z4548 u32 32)⟩,⟨⟨Z1167,Z7164,Z1167,Z1167⟩,Z2239,Z3195,(R (R Z5343 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5743 u32 32) u48 48),Z88,Z88⟩,Z1390,(R u113 Z2550 113),Z3635⟩,⟨⟨(R u65 Z441 65),(R Z6400 u64 64),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1581 93),Z2781,(R (R Z3910 u20 20) u84 84)⟩,⟨⟨(R Z960 u20 20),Z6680,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1937,(R (R Z2993 u106 106) u124 124),(R (R (R (R Z4941 u12 12) u20 20) u32 32) u84 84)⟩,⟨⟨Z1196,Z7503,Z1196,Z1196⟩,(R u109 Z2313 109),Z3292,(R (R (R Z5385 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5864 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1434 u12 12) u20 20) u32 32),(R u49 Z2588 49),Z3708⟩,⟨⟨Z541,(R Z6464 u104 104),Z541,Z541⟩,(R u49 (R u1 Z1675 1) 49),(R u103 Z2827 103),(R (R (R Z4288 u20 20) u84 84) u106 106)⟩,⟨⟨Z1101,Z6887,Z1101,Z1101⟩,(R u103 Z2029 103),Z3038,(R (R Z4986 u12 12) u48 48)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R Z7542 u104 104),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u109 Z2358 109),Z3328,(R Z5426 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5567 u48 48) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1330,Z7671,Z1330,Z1330⟩,(R u49 Z2491 49),Z3500⟩,⟨⟨(R u78 Z293 78),Z6064,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u93 Z1489 93),Z2681,Z3820⟩,⟨⟨Z611,Z6556,Z611,Z611⟩,(R u103 (R u100 Z1798 100) 103),Z2868,Z4454⟩,⟨⟨Z1135,Z7092,Z1135,Z1135⟩,Z2198,(R u45 (R u29 Z3121 29) 45),(R (R Z5049 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5662 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,(R Z7810 u104 104),Z1356,Z1356⟩,(R u113 Z2519 113),Z3579⟩,⟨⟨(R u8 Z366 8),Z6200,(R u8 Z366 8),(R u8 Z366 8)⟩,(R u93 Z1533 93),Z2762,Z3874⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6624 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R u100 Z1866 100) u104 104),(R u113 Z2928 113),Z4608⟩,⟨⟨Z1173,Z7203,Z1173,Z1173⟩,(R u60 Z2245 60),Z3209,(R (R Z5354 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5752 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1396,(R u113 Z2554 113),Z3642⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z6416,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u93 Z1594 93),Z2785,(R (R Z4095 u12 12) u106 106)⟩,⟨⟨(R Z985 u84 84),(R Z6708 u64 64),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1948,(R Z2997 u106 106),(R (R (R (R Z4947 u12 12) u20 20) u48 48) u84 84)⟩,⟨⟨(R u8 Z1204 8),Z7507,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u109 Z2318 109),Z3299,(R (R (R (R Z5398 u20 20) u48 48) u84 84) u106 106)⟩⟩,⟨⟨⟨Z141,Z5964,Z141,Z141⟩,Z1451,(R u113 Z2602 113),Z3719⟩,⟨⟨Z548,Z6480,Z548,Z548⟩,(R u113 (R u65 Z1701 65) 113),(R u103 Z2833 103),(R (R (R Z4296 u20 20) u48 48) u84 84)⟩,⟨⟨Z1111,(R Z7011 u104 104),Z1111,Z1111⟩,(R u45 Z2084 45),(R Z3048 u124 124),(R (R (R Z5005 u12 12) u32 32) u106 106)⟩,⟨⟨(R u93 Z1286 93),Z7558,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 (R u78 Z2365 78) 109),Z3352,(R Z5460 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5601 u32 32) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1337,(R Z7684 u64 64),Z1337,Z1337⟩,(R u113 Z2507 113),Z3527⟩,⟨⟨(R u103 Z342 103),Z6084,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1495 93),(R u113 Z2719 113),Z3826⟩,⟨⟨(R Z616 u80 80),(R Z6572 u104 104),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u103 Z1809 103),Z2875,Z4498⟩,⟨⟨Z1142,Z7107,Z1142,Z1142⟩,Z2223,(R u109 (R u93 Z3150 93) 109),(R Z5056 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5700 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1360,Z7835,Z1360,Z1360⟩,(R u49 Z2524 49),Z3593⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z6224,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,Z1553,Z2771,Z3879⟩,⟨⟨(R Z906 u20 20),Z6644,(R Z906 u20 20),(R Z906 u20 20)⟩,(R (R u100 Z1870 100) u104 104),Z2946,(R Z4658 u106 106)⟩,⟨⟨Z1180,(R Z7312 u104 104),Z1180,Z1180⟩,(R u100 Z2277 100),(R Z3234 u64 64),(R (R Z5361 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5807 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1407,(R u113 Z2558 113),Z3649⟩,⟨⟨(R u78 Z491 78),Z6432,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1647,Z2796,(R Z4119 u12 12)⟩,⟨⟨(R u29 Z1044 29),Z6794,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1974 u104 104),(R u60 Z3003 60),(R (R Z4961 u12 12) u48 48)⟩,⟨⟨Z1229,(R Z7511 u64 64),Z1229,Z1229⟩,(R u109 Z2323 109),Z3306,(R (R (R Z5403 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5992,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R (R Z1465 u84 84) u124 124),(R u113 Z2612 113),Z3737⟩,⟨⟨Z562,Z6500,Z562,Z562⟩,(R Z1733 u36 36),Z2843,(R (R Z4308 u20 20) u84 84)⟩,⟨⟨Z1118,Z7039,Z1118,Z1118⟩,(R Z2133 u106 106),(R u60 Z3054 60),(R (R Z5010 u12 12) u32 32)⟩,⟨⟨(R u93 Z1299 93),(R Z7597 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2409 109),Z3413,Z5477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5502 u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1315,Z7657,Z1315,Z1315⟩,(R u109 (R u103 Z2422 103) 109),Z3463⟩,⟨⟨(R u65 Z233 65),Z6016,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1474 29),(R u113 Z2617 113),Z3767⟩,⟨⟨Z595,Z6524,Z595,Z595⟩,(R Z1763 u106 106),Z2853,(R Z4342 u106 106)⟩,⟨⟨Z1125,Z7084,Z1125,Z1125⟩,Z2157,(R u60 Z3066 60),(R Z5028 u12 12)⟩⟩,⟨⟨⟨Z35,(R Z5643 u48 48),Z35,Z35⟩,⟨Z1347,Z7730,Z1347,Z1347⟩,(R u113 Z2512 113),Z3538⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z6140 u104 104),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,(R u29 Z1509 29),Z2742,Z3854⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z6596,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,(R u100 Z1853 100),(R Z2887 u104 104),(R (R Z4534 u32 32) u48 48)⟩,⟨⟨Z1154,Z7123,Z1154,Z1154⟩,Z2236,(R Z3181 u64 64),(R (R Z5331 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5733 u32 32) u48 48) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1383,(R Z7851 u64 64),Z1383,Z1383⟩,(R u49 Z2530 49),Z3620⟩,⟨⟨(R u1 Z408 1),Z6360,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1568 29),Z2776,Z3884⟩,⟨⟨(R Z933 u84 84),Z6664,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1924,Z2965,(R Z4706 u48 48)⟩,⟨⟨Z1190,(R Z7493 u104 104),Z1190,Z1190⟩,(R u45 Z2303 45),Z3260,(R (R (R Z5372 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5846 u48 48) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1412,(R u49 Z2579 49),Z3690⟩,⟨⟨Z512,Z6452,Z512,Z512⟩,(R Z1657 u80 80),(R u103 Z2819 103),(R (R (R Z4270 u20 20) u32 32) u84 84)⟩,⟨⟨(R u93 Z1083 93),Z6866,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u103 Z2026 103) u104 104),Z3015,(R Z4977 u12 12)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R Z7539 u104 104),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u45 Z2335 45),(R Z3315 u124 124),(R (R Z5414 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5538 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1323,(R Z7664 u104 104),Z1323,Z1323⟩,(R (R Z2485 u80 80) u104 104),Z3489⟩,⟨⟨(R u78 Z282 78),Z6052,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u93 Z1485 93),(R (R Z2651 u20 20) u36 36),Z3800⟩,⟨⟨Z605,Z6544,Z605,Z605⟩,(R Z1789 u36 36),(R Z2864 u64 64),(R Z4444 u106 106)⟩,⟨⟨Z1132,Z7088,Z1132,Z1132⟩,Z2162,(R (R u60 Z3073 60) u64 64),(R (R Z5041 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5656 u32 32) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1353,(R Z7803 u104 104),Z1353,Z1353⟩,(R u113 Z2516 113),Z3566⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z6188,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,(R u93 Z1530 93),Z2750,Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6612 u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u100 Z1860 100),Z2916,(R Z4550 u32 32)⟩,⟨⟨Z1169,Z7165,Z1169,Z1169⟩,Z2240,Z3197,(R (R (R Z5345 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5745 u32 32) u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1393,(R u113 Z2551 113),Z3637⟩,⟨⟨(R u65 Z452 65),Z6404,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u93 Z1583 93),Z2782,(R (R (R Z4058 u12 12) u20 20) u84 84)⟩,⟨⟨Z962,Z6692,Z962,Z962⟩,Z1940,(R Z2994 u124 124),(R (R (R Z4943 u12 12) u20 20) u84 84)⟩,⟨⟨Z1198,(R Z7504 u104 104),Z1198,Z1198⟩,(R u109 Z2314 109),Z3293,(R (R Z5386 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5865 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1440,(R u49 Z2589 49),Z3710⟩,⟨⟨Z542,Z6468,Z542,Z542⟩,(R u49 (R u1 Z1678 1) 49),(R u103 Z2829 103),(R (R (R Z4293 u20 20) u48 48) u84 84)⟩,⟨⟨Z1102,Z6947,Z1102,Z1102⟩,(R u8 Z2046 8),Z3044,(R (R Z4995 u12 12) u106 106)⟩,⟨⟨Z1254,(R Z7543 u104 104),Z1254,Z1254⟩,(R u109 (R u78 Z2359 78) 109),Z3333,(R Z5438 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5579 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1332,Z7676,Z1332,Z1332⟩,(R u49 Z2497 49),Z3503⟩,⟨⟨(R Z296 u72 72),Z6068,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1490 93),(R u49 Z2682 49),Z3823⟩,⟨⟨(R Z612 u80 80),Z6560,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u100 Z1799 100),Z2870,Z4468⟩,⟨⟨Z1136,Z7093,Z1136,Z1136⟩,Z2209,(R u45 (R u29 Z3124 29) 45),(R (R Z5050 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5675 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1357,(R (R Z7817 u64 64) u104 104),Z1357,Z1357⟩,(R u113 Z2521 113),Z3585⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z6204 u104 104),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,(R u93 (R u78 Z1534 78) 93),Z2763,Z3875⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6628 u64 64) u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R u100 Z1867 100) u104 104),(R u113 Z2933 113),(R Z4652 u106 106)⟩,⟨⟨Z1175,(R Z7207 u104 104),Z1175,Z1175⟩,(R (R (R Z2264 u12 12) u36 36) u48 48),Z3211,(R (R (R Z5356 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5797 u48 48) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1401,(R u113 Z2555 113),Z3644⟩,⟨⟨(R Z483 u12 12),(R Z6420 u104 104),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1637,Z2786,(R Z4099 u12 12)⟩,⟨⟨(R Z986 u84 84),(R Z6712 u64 64),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1969,(R (R Z2998 u106 106) u124 124),(R (R (R Z4950 u12 12) u20 20) u84 84)⟩,⟨⟨Z1205,Z7508,Z1205,Z1205⟩,(R u109 Z2319 109),Z3300,(R (R (R Z5399 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5980,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,(R (R Z1461 u84 84) u124 124),(R u113 Z2603 113),Z3726⟩,⟨⟨Z554,Z6484,Z554,Z554⟩,(R u113 (R u65 Z1704 65) 113),Z2835,(R (R Z4298 u20 20) u84 84)⟩,⟨⟨Z1114,Z7028,Z1114,Z1114⟩,(R u109 Z2121 109),(R Z3049 u124 124),(R (R Z5006 u12 12) u32 32)⟩,⟨⟨(R u93 Z1287 93),Z7559,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2394 45),Z3355,(R Z5462 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5603 u32 32) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1341,Z7685,Z1341,Z1341⟩,(R u113 Z2508 113),Z3528⟩,⟨⟨(R u103 Z345 103),Z6088,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u93 Z1497 93),(R u113 Z2720 113),Z3827⟩,⟨⟨(R u78 Z714 78),Z6580,(R u78 Z714 78),(R u78 Z714 78)⟩,(R u100 Z1846 100),Z2877,(R Z4518 u32 32)⟩,⟨⟨Z1143,(R Z7110 u104 104),Z1143,Z1143⟩,Z2224,(R u109 (R u93 Z3151 93) 109),(R (R (R Z5316 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5701 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1368,Z7844,Z1368,Z1368⟩,(R u49 Z2525 49),Z3594⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z6228,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,(R u29 Z1564 29),Z2772,Z3880⟩,⟨⟨(R Z907 u20 20),Z6648,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1871,(R u60 Z2947 60),(R Z4672 u106 106)⟩,⟨⟨Z1181,Z7340,Z1181,Z1181⟩,(R u100 Z2286 100),(R Z3235 u64 64),(R (R (R (R Z5366 u20 20) u32 32) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5809 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1408,Z2575,Z3651⟩,⟨⟨(R u78 Z496 78),Z6436,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1650,Z2809,(R (R Z4254 u20 20) u84 84)⟩,⟨⟨(R u29 Z1051 29),(R Z6798 u104 104),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z1975,(R u60 Z3005 60),(R Z4964 u12 12)⟩,⟨⟨Z1231,(R Z7514 u104 104),Z1231,Z1231⟩,(R u109 Z2325 109),Z3310,(R (R Z5404 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5996,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1468 29),(R u113 Z2613 113),Z3739⟩,⟨⟨(R Z563 u79 79),(R Z6504 u104 104),(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1734 u36 36),Z2844,(R (R Z4310 u20 20) u84 84)⟩,⟨⟨Z1119,Z7054,Z1119,Z1119⟩,Z2150,(R u60 Z3055 60),(R (R Z5011 u12 12) u32 32)⟩,⟨⟨Z1304,Z7625,Z1304,Z1304⟩,(R u109 (R u103 Z2410 103) 109),Z3417,(R (R Z5489 u48 48) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5516 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1316,(R Z7661 u104 104),Z1316,Z1316⟩,Z2473,Z3464⟩,⟨⟨Z247,Z6020,Z247,Z247⟩,(R u29 Z1477 29),Z2628,Z3793⟩,⟨⟨Z599,(R Z6532 u64 64),Z599,Z599⟩,Z1765,Z2856,(R Z4378 u32 32)⟩,⟨⟨Z1127,Z7085,Z1127,Z1127⟩,Z2159,(R u60 Z3067 60),(R (R (R Z5037 u12 12) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5645 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1348,(R Z7732 u64 64),Z1348,Z1348⟩,(R u113 Z2513 113),Z3540⟩,⟨⟨(R u8 Z359 8),Z6148,(R u8 Z359 8),(R u8 Z359 8)⟩,(R u93 Z1527 93),Z2746,Z3860⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z6600 u64 64),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,(R u100 Z1854 100),(R Z2889 u104 104),(R Z4538 u32 32)⟩,⟨⟨Z1155,Z7125,Z1155,Z1155⟩,Z2237,(R Z3182 u64 64),(R (R (R Z5335 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5736 u32 32) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1386,(R Z7852 u64 64),Z1386,Z1386⟩,(R u49 Z2532 49),Z3632⟩,⟨⟨(R u65 Z434 65),(R Z6372 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 (R u15 Z1569 15) 29),Z2777,Z3885⟩,⟨⟨Z936,Z6668,Z936,Z936⟩,Z1930,Z2979,Z4714⟩,⟨⟨Z1193,Z7501,Z1193,Z1193⟩,(R u45 Z2306 45),Z3261,(R (R (R Z5383 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5852 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1413,(R u49 Z2586 49),Z3691⟩,⟨⟨(R u15 Z531 15),Z6456,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1658 u80 80),(R u103 Z2821 103),(R (R Z4277 u20 20) u84 84)⟩,⟨⟨Z1091,Z6876,Z1091,Z1091⟩,(R (R u103 Z2027 103) u104 104),Z3018,(R (R Z4980 u12 12) u32 32)⟩,⟨⟨(R Z1251 u72 72),(R Z7540 u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u45 Z2337 45),(R Z3316 u124 124),(R (R Z5417 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5554 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1327,Z7667,Z1327,Z1327⟩,(R (R Z2486 u80 80) u104 104),Z3496⟩,⟨⟨(R u78 Z290 78),Z6056,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u93 Z1486 93),(R u100 Z2660 100),Z3813⟩,⟨⟨Z606,Z6548,Z606,Z606⟩,(R u103 (R u100 Z1796 100) 103),(R Z2866 u64 64),Z4448⟩,⟨⟨Z1133,Z7089,Z1133,Z1133⟩,Z2189,(R (R u60 Z3075 60) u64 64),(R (R Z5042 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5658 u32 32) u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1354,(R Z7804 u104 104),Z1354,Z1354⟩,(R u113 Z2517 113),Z3572⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z6192,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,(R u93 Z1531 93),Z2754,Z3868⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6616 u104 104),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u100 Z1864 100),(R u113 Z2921 113),(R Z4552 u32 32)⟩,⟨⟨Z1171,Z7167,Z1171,Z1171⟩,Z2241,Z3207,(R (R (R Z5347 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5746 u32 32) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1394,(R u113 Z2552 113),Z3639⟩,⟨⟨(R Z455 u77 77),Z6408,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u93 Z1590 93),Z2783,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨Z979,Z6696,Z979,Z979⟩,Z1943,(R (R Z2995 u106 106) u124 124),(R (R (R (R Z4945 u12 12) u20 20) u84 84) u106 106)⟩,⟨⟨Z1200,Z7505,Z1200,Z1200⟩,(R u109 Z2315 109),Z3294,(R (R Z5388 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5868 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1442,(R u49 Z2590 49),Z3716⟩,⟨⟨Z546,Z6472,Z546,Z546⟩,(R u49 (R u1 Z1679 1) 49),(R u103 Z2830 103),(R (R (R Z4294 u20 20) u48 48) u84 84)⟩,⟨⟨Z1107,(R Z6951 u104 104),Z1107,Z1107⟩,(R (R (R Z2051 u36 36) u39 39) u48 48),(R Z3046 u124 124),(R Z5000 u12 12)⟩,⟨⟨(R u29 Z1255 29),(R Z7544 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2363 109),Z3335,(R Z5449 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5580 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1335,Z7679,Z1335,Z1335⟩,(R u49 Z2505 49),Z3505⟩,⟨⟨Z300,(R Z6072 u104 104),Z300,Z300⟩,(R u93 Z1492 93),(R u113 Z2708 113),Z3824⟩,⟨⟨(R Z613 u80 80),Z6564,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u100 Z1800 100),Z2871,(R Z4470 u32 32)⟩,⟨⟨Z1137,(R Z7094 u64 64),Z1137,Z1137⟩,Z2210,(R u109 (R u93 Z3141 93) 109),(R Z5052 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5688 u48 48) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z7825,Z1358,Z1358⟩,Z2522,Z3589⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z6208,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,(R u93 Z1535 93),Z2764,Z3876⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6632,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u100 Z1868 100),(R u113 Z2934 113),(R (R Z4654 u48 48) u106 106)⟩,⟨⟨Z1177,Z7285,Z1177,Z1177⟩,(R u100 Z2273 100),(R Z3232 u64 64),(R (R Z5357 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5798 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1404,(R u113 Z2556 113),Z3645⟩,⟨⟨(R u78 Z486 78),Z6424,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1639,Z2787,(R Z4106 u12 12)⟩,⟨⟨Z988,Z6745,Z988,Z988⟩,(R Z1971 u104 104),Z2999,(R (R Z4955 u12 12) u32 32)⟩,⟨⟨(R u8 Z1211 8),Z7509,(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u109 Z2320 109),Z3304,(R (R (R Z5401 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5984,(R u100 Z176 100),(R u100 Z176 100)⟩,(R (R Z1463 u84 84) u124 124),(R u113 Z2604 113),Z3729⟩,⟨⟨(R Z559 u79 79),Z6488,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u113 (R u65 Z1705 65) 113),Z2840,(R (R Z4300 u20 20) u84 84)⟩,⟨⟨Z1116,Z7029,Z1116,Z1116⟩,(R u109 Z2122 109),(R Z3050 u124 124),(R (R (R Z5007 u12 12) u32 32) u48 48)⟩,⟨⟨(R u93 Z1292 93),Z7575,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 (R u15 Z2395 15) 45),Z3357,(R Z5474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5606 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1343,(R Z7687 u64 64),Z1343,Z1343⟩,(R u113 Z2509 113),Z3530⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6092,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R u93 (R Z1499 u77 77) 93),Z2734,Z3829⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z6584,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,(R u100 Z1847 100),Z2879,(R Z4520 u32 32)⟩,⟨⟨Z1145,Z7114,Z1145,Z1145⟩,Z2225,Z3158,(R (R (R Z5320 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,Z7846,Z1369,Z1369⟩,(R u49 Z2526 49),Z3595⟩,⟨⟨(R u8 Z372 8),(R Z6232 u64 64),(R u8 Z372 8),(R u8 Z372 8)⟩,(R u29 (R u15 Z1565 15) 29),Z2773,Z3881⟩,⟨⟨(R Z930 u84 84),(R Z6652 u64 64),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u109 (R u103 Z1899 103) 109),(R u60 Z2958 60),Z4678⟩,⟨⟨Z1182,Z7341,Z1182,Z1182⟩,(R (R Z2291 u106 106) u124 124),Z3237,(R (R (R (R Z5368 u20 20) u32 32) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5810 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1409,(R u49 Z2576 49),Z3672⟩,⟨⟨(R u78 Z497 78),Z6440,(R u78 Z497 78),(R u78 Z497 78)⟩,(R Z1653 u80 80),(R Z2810 u39 39),(R (R Z4258 u20 20) u84 84)⟩,⟨⟨(R u93 Z1070 93),Z6826,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u103 Z2022 103),(R u60 Z3006 60),(R Z4965 u12 12)⟩,⟨⟨Z1236,(R Z7523 u104 104),Z1236,Z1236⟩,(R u109 (R Z2328 u77 77) 109),(R Z3311 u124 124),(R (R (R Z5408 u20 20) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6004,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1469 29),(R u113 Z2614 113),Z3756⟩,⟨⟨(R Z564 u79 79),Z6508,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1735 u36 36),Z2846,Z4318⟩,⟨⟨Z1121,Z7066,Z1121,Z1121⟩,Z2151,(R u60 Z3060 60),(R (R Z5022 u12 12) u106 106)⟩,⟨⟨Z1307,Z7636,Z1307,Z1307⟩,(R u109 Z2411 109),Z3427,(R Z5490 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18071 ok18071)
