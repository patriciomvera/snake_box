import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s19389 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136351119769646) (lf 90117) (lf 90117)) (node (lf 101716973625493) (lf 127552744914956) (lf 101716973625493) (lf 101716973625493)) (lf 189122443133000) (lf 136905708437736)) (node (node (lf 11476770955) (lf 1130494775062216712) (lf 11476770955) (lf 11476770955)) (node (lf 1564843) (lf 8560036937906308562980) (lf 1564843) (lf 1564843)) (lf 7852597349) (lf 3359007)) (node (node (lf 1237141) (lf 891802896575283236) (lf 1237141) (lf 1237141)) (node (lf 15369609413) (lf 8560226106682844512324) (lf 15369609413) (lf 15369609413)) (lf 62129722466349) (lf 3195253)) (node (node (lf 11611234443) (lf 15838961772) (lf 11611234443) (lf 11611234443)) (lf 130306960629957) (lf 16577880275) (lf 1490998))) (node (node (node (lf 1409392645) (lf 9372026952319524274228) (lf 1409392645) (lf 1409392645)) (node (lf 65424633159703) (lf 6789140490831622602772) (lf 65424633159703) (lf 65424633159703)) (lf 1728667) (lf 139104664527037)) (node (node (lf 112161729912964) (lf 10402988040) (lf 112161729912964) (lf 112161729912964)) (node (lf 8389107765) (lf 114360215797796) (lf 8389107765) (lf 8389107765)) (lf 9003074085041038983332) (lf 3277113)) (node (node (lf 1302559) (lf 1071947981182058534) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 9076897071433748742214) (lf 4899528773) (lf 4899528773)) (lf 139104127590605) (lf 3441023)) (node (node (lf 15906218125) (lf 6789140484234552836104) (lf 15906218125) (lf 15906218125)) (lf 123709085556937) (lf 139104933028021) (lf 136352864600136))) (node (node (node (lf 1543577607) (lf 8855355995265201438784) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651826838) (lf 9076536757075279380502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1826911) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 828747553117241358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 108862791794726) (lf 4228309023) (lf 4228309023)) (lf 16577781927) (lf 3342661)) (node (node (lf 98967590576260) (lf 16845832248) (lf 98967590576260) (lf 98967590576260)) (lf 128106595147973) (lf 132507192090799) (lf 98967589650476)) (node (node (lf 12953444525) (lf 9002839845076273135624) (lf 12953444525) (lf 12953444525)) (lf 14161584277) (lf 136905775538391) (lf 138552827412566))) (node (node (node (lf 11208417415) (lf 9372026963314640552008) (lf 11208417415) (lf 11208417415)) (node (lf 136901614297269) (lf 9002902903167637831702) (lf 136901614297269) (lf 136901614297269)) (lf 1585320401457348688) (lf 3326217)) (node (node (lf 10256777044238822162438) (lf 747682760361295894) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 9076689898154307928120) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1080992019110461640) (lf 3408225)) (node (node (lf 1035927981531652230) (lf 13288824902) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15772262603) (lf 62129722695761) (lf 1425454)) (node (node (lf 1089971177462849682) (lf 8707908112678497615880) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 118211661586583) (lf 9372063017957968363702) (lf 9150449838557864919070)))) (node (node (node (node (lf 1106053) (lf 8855301945472603127860) (lf 1106053) (lf 1106053)) (node (lf 134702322458773) (lf 6789140487533087719438) (lf 134702322458773) (lf 134702322458773)) (lf 12765696389844770111562) (lf 136905708339384)) (node (node (lf 7453250302387237781643) (lf 1130511267736879112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466523) (lf 7305739405685070168100) (lf 1466523) (lf 1466523)) (lf 7852564517) (lf 3490079)) (node (node (lf 12416376969) (lf 1098968479434702884) (lf 12416376969) (lf 12416376969)) (node (lf 1468220762355195910) (lf 8707908145663846449220) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 139104396091627) (lf 3309943)) (node (node (lf 1053937981860438154) (lf 16846274670) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8707800064226900869260) (lf 68727329415221) (lf 138550679928886))) (node (node (node (lf 10000343173) (lf 9150485880549023481910) (lf 10000343173) (lf 10000343173)) (node (lf 101717107957927) (lf 101165002326036) (lf 101717107957927) (lf 101717107957927)) (lf 6510321741) (lf 1139548160517701820)) (node (node (lf 1215997189164187654) (lf 828747552983023628) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953559221) (lf 129753378816036) (lf 12953559221) (lf 12953559221)) (lf 7986864231) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 882806692436803640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4899528713) (lf 130855843250256) (lf 4899528713) (lf 4899528713)) (lf 9298240007368016167116) (lf 95668115193886)) (node (node (lf 61026049810447) (lf 9076536749378697986056) (lf 61026049810447) (lf 61026049810447)) (lf 123159329734856) (lf 16980549861) (lf 123158993305676))) (node (node (node (lf 2617368583) (lf 139650862661696) (lf 2617368583) (lf 2617368583)) (node (lf 3825655861) (lf 91269531746326) (lf 3825655861) (lf 3825655861)) (lf 8523604055) (lf 3260675)) (node (node (lf 1243022085866012676) (lf 1130531059349127182) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8523341855) (lf 9076843010646034153510) (lf 8523341855) (lf 8523341855)) (lf 7047258185) (lf 3260743)) (node (node (lf 1026919682631049348) (lf 1130517868833275972) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128106595147913) (lf 140203773485231) (lf 1409068)) (node (node (lf 12886327468) (lf 8560172030501967134728) (lf 12886327468) (lf 12886327468)) (lf 134155184259268) (lf 140204444672183) (lf 138554572243056))) (node (node (node (lf 1122313) (lf 136353133035596) (lf 1122313) (lf 1122313)) (node (lf 16711688377) (lf 114359276273686) (lf 16711688377) (lf 16711688377)) (lf 942181) (lf 3326221)) (node (node (lf 10671546503) (lf 891797948437413910) (lf 10671546503) (lf 10671546503)) (node (lf 1581241) (lf 114361557975096) (lf 1581241) (lf 1581241)) (lf 1925227) (lf 3162467)) (node (node (lf 3825524745) (lf 1130533262801600592) (lf 3825524745) (lf 3825524745)) (lf 59928551710733) (lf 132507192107217) (lf 139649654702126)) (node (node (lf 31339638464533) (lf 129751499767816) (lf 31339638464533) (lf 31339638464533)) (lf 135804116066455) (lf 9372058511608756486326) (lf 138549069316126)))) (node (node (node (node (lf 1204359) (lf 9298059832039456702516) (lf 1204359) (lf 1204359)) (node (lf 9002839869819446395028) (lf 101164599672846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056413) (lf 2072827)) (node (node (lf 5167489029) (lf 1130517864806744072) (lf 5167489029) (lf 5167489029)) (node (lf 2056347) (lf 8560172045895129923620) (lf 2056347) (lf 2056347)) (lf 15638241477) (lf 3260711)) (node (node (lf 1515657) (lf 828753601303609382) (lf 1515657) (lf 1515657)) (node (lf 118210990497927) (lf 8560226107782356140102) (lf 118210990497927) (lf 118210990497927)) (lf 139104127639725) (lf 3375485)) (node (node (lf 11068532865973856059404) (lf 6051207670890045292552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1712209) (lf 13724918087124272316468) (lf 1572928))) (node (node (node (lf 11074117765) (lf 136351656640566) (lf 11074117765) (lf 11074117765)) (node (lf 135801968418983) (lf 108861583835156) (lf 135801968418983) (lf 135801968418983)) (lf 761933) (lf 14093884496544902398014)) (node (node (lf 86871016292486) (lf 1044920335097200652) (lf 86871016292486) (lf 86871016292486)) (node (lf 16980091061) (lf 8560118003799113007142) (lf 16980091061) (lf 16980091061)) (lf 16040927463) (lf 3506497)) (node (node (lf 15033958558) (lf 1130517868027969592) (lf 15033958558) (lf 15033958558)) (node (lf 7047028805) (lf 134155988795496) (lf 7047028805) (lf 7047028805)) (lf 9298240007367613317292) (lf 109961766567966)) (node (node (lf 11745452199) (lf 7674593206973476683784) (lf 11745452199) (lf 11745452199)) (lf 1080987069898653896) (lf 2023543) (lf 139651667968076))) (node (node (node (lf 4765048839) (lf 9298077857433082495048) (lf 4765048839) (lf 4765048839)) (node (lf 8120639543) (lf 101165136543766) (lf 8120639543) (lf 8120639543)) (lf 17114603743) (lf 3350935)) (node (node (lf 12147925125) (lf 10403037198) (lf 12147925125) (lf 12147925125)) (node (lf 12819292319) (lf 135251071254566) (lf 12819292319) (lf 12819292319)) (lf 136905372803303) (lf 3244369)) (node (node (lf 10847144912193109417990) (lf 1071964473856475204) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 128107132035209) (lf 1080995317913796782) (lf 136350985551916)) (node (node (lf 16107700396) (lf 7674737322161552801800) (lf 16107700396) (lf 16107700396)) (lf 134155184144532) (lf 140204310421719) (lf 139654889193596))) (node (node (node (lf 13490004101) (lf 138555109113976) (lf 13490004101) (lf 13490004101)) (node (lf 417835) (lf 129752439291926) (lf 417835) (lf 417835)) (lf 1925349) (lf 3211543)) (node (node (lf 14429642887) (lf 1130531059885998102) (lf 14429642887) (lf 14429642887)) (node (lf 11953940561512800755716) (lf 129754720993336) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040943819) (lf 3211625)) (node (node (lf 7046897701) (lf 16846028880) (lf 7046897701) (lf 7046897701)) (lf 59928551661581) (lf 132507057856721) (lf 1474612)) (node (node (lf 93091568025198314593337380) (lf 90169349013516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1108003719927611542) (lf 8121147449) (lf 9297969755648862617644)))) (node (node (node (node (lf 872488965) (lf 117659824472116) (lf 872488965) (lf 872488965)) (node (lf 31339772698647) (lf 8707908115977032499214) (lf 31339772698647) (lf 31339772698647)) (lf 2056415) (lf 68727329366109)) (node (node (lf 112711552835717) (lf 1071941932593037320) (lf 112711552835717) (lf 112711552835717)) (node (lf 532541) (lf 8781541981979301953572) (lf 532541) (lf 532541)) (lf 15906676901) (lf 3359023)) (node (node (lf 1269899) (lf 1130517866820010022) (lf 1269899) (lf 1269899)) (node (lf 126457260597382) (lf 114362497499206) (lf 126457260597382) (lf 126457260597382)) (lf 132507057823917) (lf 3539325)) (node (node (lf 11611185293) (lf 8559964864919107715080) (lf 11611185293) (lf 11611185293)) (lf 1513262256791060552) (lf 16980549875) (lf 139650862661696))) (node (node (node (lf 13221798021) (lf 8855337980866691924032) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 7231862349700968775702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980386013) (lf 1148555360443547838)) (node (node (lf 783713206178758790) (lf 10403020812) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362592311) (lf 8707745999584586399782) (lf 4362592311) (lf 4362592311)) (lf 16577847527) (lf 3195205)) (node (node (lf 6778429477) (lf 1071957876786708536) (lf 6778429477) (lf 6778429477)) (lf 5436416009) (lf 69826572574767) (lf 136350046027806)) (node (node (lf 16040452263) (lf 91268592222216) (lf 16040452263) (lf 16040452263)) (lf 1728659) (lf 69826975260727) (lf 2031736))) (node (node (node (lf 13355786375) (lf 8855401035659521736776) (lf 13355786375) (lf 13355786375)) (node (lf 8120705081) (lf 9076680872263355498518) (lf 8120705081) (lf 8120705081)) (lf 17114587295) (lf 3547567)) (node (node (lf 1237015) (lf 1130517865612050452) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 107764488110136) (lf 17114325151) (lf 17114325151)) (lf 132506789388489) (lf 3359067)) (node (node (lf 100067236438150) (lf 1130531063107223622) (lf 100067236438150) (lf 100067236438150)) (lf 1044945627757707400) (lf 1974385) (lf 100067235512366)) (node (node (lf 12282405043) (lf 8560226073697495678984) (lf 12282405043) (lf 12282405043)) (lf 5839052823) (lf 140204310323383) (lf 100066161770526))) (node (node (node (lf 2885787659) (lf 698136016694919176) (lf 2885787659) (lf 2885787659)) (node (lf 1548459) (lf 135249997512726) (lf 1548459) (lf 1548459)) (lf 1990891) (lf 3440925)) (node (node (lf 100615985488007) (lf 747687708499165220) (lf 100615985488007) (lf 100615985488007)) (node (lf 125907840344261) (lf 8560181070686570725444) (lf 125907840344261) (lf 125907840344261)) (lf 68727060930667) (lf 3375473)) (node (node (lf 1333122668064718884) (lf 1108013062084804712) (lf 1333122668064718884) (lf 1333122668064718884)) (lf 112713566560397) (lf 1085498367919587536) (lf 139650057355316)) (node (node (lf 99517816152213) (lf 8560172032700990390284) (lf 99517816152213) (lf 99517816152213)) (lf 8120967255) (lf 136905775554793) (lf 98967723868206))))) (node (node (node (node (node (lf 155653) (lf 138550143057966) (lf 155653) (lf 155653)) (node (lf 134702591025317) (lf 6051207674188580175886) (lf 134702591025317) (lf 134702591025317)) (lf 189124053745736) (lf 1121531563521933496)) (node (node (lf 13624254603) (lf 828747552714588168) (lf 13624254603) (lf 13624254603)) (node (lf 1564827) (lf 8707610890496253411364) (lf 1564827) (lf 1564827)) (lf 7047258181) (lf 3408159)) (node (node (lf 10134659209) (lf 1130512369127571492) (lf 10134659209) (lf 10134659209)) (node (lf 13758931077) (lf 8707800059272789360708) (lf 13758931077) (lf 13758931077)) (lf 68726792233005) (lf 3277173)) (node (node (lf 15772000427) (lf 16846258284) (lf 15772000427) (lf 15772000427)) (lf 130305886822541) (lf 16577880243) (lf 117659958689846))) (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (node (lf 93694038668630720082395158) (lf 7305649324896429572116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 2056395) (lf 1139548161054703836)) (node (node (lf 1171471) (lf 16845438984) (lf 1171471) (lf 1171471)) (node (lf 499757) (lf 8707908128071660404772) (lf 499757) (lf 499757)) (lf 1892455) (lf 3359035)) (node (node (lf 1288081174635470870) (lf 1130534359494672422) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259987013) (lf 135253218738246) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590573) (lf 3506559)) (node (node (lf 130303739076749) (lf 7305649318299359805448) (lf 130303739076749) (lf 130303739076749)) (lf 132505178579145) (lf 16712114405) (lf 138551887888456))) (node (node (node (lf 2617319431) (lf 131954281152576) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 90170020102166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338135) (lf 3195139)) (node (node (lf 1220629) (lf 882790748645785614) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 8560226090190170095654) (lf 8523341879) (lf 8523341879)) (lf 15503777959) (lf 3162439)) (node (node (lf 125356406571173) (lf 891820488761327684) (lf 125356406571173) (lf 125356406571173)) (lf 110514274869385) (lf 140203907735783) (lf 105564659515436)) (node (node (lf 16174669997) (lf 101164197019656) (lf 16174669997) (lf 16174669997)) (lf 16443482309) (lf 136905775538359) (lf 131956428636256))) (node (node (node (lf 13355901063) (lf 9298276015816687157320) (lf 13355901063) (lf 13355901063)) (node (lf 16711622839) (lf 9076689879462610255894) (lf 16711622839) (lf 16711622839)) (lf 15101321425) (lf 3178765)) (node (node (lf 10671546515) (lf 1130494776001740822) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028284) (lf 108863999754296) (lf 175926223028284) (lf 175926223028284)) (lf 1117020816129425608) (lf 3490145)) (node (node (lf 3825524773) (lf 16845946950) (lf 3825524773) (lf 3825524773)) (lf 13758980235) (lf 1657386792662171728) (lf 131953073193006)) (node (node (lf 1482805) (lf 8781695088973470040072) (lf 1482805) (lf 1482805)) (lf 135804116164759) (lf 9372063017957968232630) (lf 9150485867354883948574)))) (node (node (node (node (lf 1138821) (lf 9298023803242437673012) (lf 1138821) (lf 1138821)) (node (lf 6936804533563976614036) (lf 7305649321597894688782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827037) (lf 136905574121656)) (node (node (lf 1155085) (lf 891797947497889800) (lf 1155085) (lf 1155085)) (node (lf 2056371) (lf 8560118002699601379364) (lf 2056371) (lf 2056371)) (lf 6778560549) (lf 3309861)) (node (node (lf 1220745) (lf 1107975678689460260) (lf 1220745) (lf 1220745)) (node (lf 1468229558448218118) (lf 127556503011396) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 132507057873101) (lf 3449251)) (node (node (lf 1417261) (lf 16375832692) (lf 1417261) (lf 1417261)) (lf 8707854109071898132620) (lf 68727597867061) (lf 139650191573046))) (node (node (node (lf 11074084997) (lf 9371846809433940754486) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091751) (lf 7305793440084505690132) (lf 105015777091751) (lf 105015777091751)) (lf 8389402717) (lf 9335178535360133824700)) (node (node (lf 96217938911371) (lf 1130504670935449612) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953559213) (lf 134151425392676) (lf 12953559213) (lf 12953559213)) (lf 7449927751) (lf 3408193)) (node (node (lf 1581215) (lf 891813891691561016) (lf 1581215) (lf 1581215)) (node (lf 5436416069) (lf 134154378182736) (lf 5436416069) (lf 5436416069)) (lf 9298240007368016167084) (lf 98966650126366)) (node (node (lf 61026049777679) (lf 90169080578056) (lf 61026049777679) (lf 61026049777679)) (lf 131955422757064) (lf 16980549813) (lf 131955086458956))) (node (node (node (lf 4764852231) (lf 9150548936441364922432) (lf 4764852231) (lf 4764852231)) (node (lf 66524279136309) (lf 7305739397988488773654) (lf 66524279136309) (lf 66524279136309)) (lf 6376054815) (lf 3285391)) (node (node (lf 12147925139) (lf 1071941932995690510) (lf 12147925139) (lf 12147925139)) (node (lf 12953575607) (lf 127554489745446) (lf 12953575607) (lf 12953575607)) (lf 8121098345) (lf 3342663)) (node (node (lf 3691372583) (lf 1044942876092203076) (lf 3691372583) (lf 3691372583)) (lf 128107132035269) (lf 140203773452463) (lf 117659287601196)) (node (node (lf 16107552940) (lf 8707745983091911983112) (lf 16107552940) (lf 16107552940)) (lf 120960373522580) (lf 136905775440087) (lf 139654083887216))) (node (node (node (lf 4899020805) (lf 136353804124246) (lf 4899020805) (lf 4899020805)) (node (lf 1116998273120780468) (lf 8707908120375079010326) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 942187) (lf 3244303)) (node (node (lf 12282224791) (lf 1130512368188047382) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 8707908139066776682552) (lf 1613893) (lf 1613893)) (lf 7449976939) (lf 3195235)) (node (node (lf 7046897703) (lf 1130534362313244752) (lf 7046897703) (lf 7046897703)) (lf 59928820162629) (lf 16175194349) (lf 100067638165556)) (node (node (lf 64325255864357) (lf 134149546344456) (lf 64325255864357) (lf 64325255864357)) (lf 1108007568553951430) (lf 2039929) (lf 139648580960286)))) (node (node (node (node (lf 1204363) (lf 9371846808334429126708) (lf 1204363) (lf 1204363)) (node (lf 9002857884217955877012) (lf 7305793436785970806798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810587) (lf 2089211)) (node (node (lf 5167751181) (lf 1044920334828765192) (lf 5167751181) (lf 5167751181)) (node (lf 9224227824150015983770) (lf 8707745998485074772004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15638241445) (lf 3457321)) (node (node (lf 101165137297544) (lf 1130504672680280102) (lf 101165137297544) (lf 101165137297544)) (node (lf 127007083520135) (lf 8707800060372300988486) (lf 127007083520135) (lf 127007083520135)) (lf 130307900154029) (lf 3391869)) (node (node (lf 11611234469) (lf 6124994647185017716744) (lf 11611234469) (lf 11611234469)) (lf 53331750395977) (lf 139104933028083) (lf 131954281152576))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (node (lf 135801968418967) (lf 8707908119275567382548) (lf 135801968418967) (lf 135801968418967)) (lf 1024093) (lf 14093884496544365527102)) (node (node (lf 95667109314694) (lf 1130531059214909452) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091053) (lf 8707691956389057855526) (lf 16980091053) (lf 16980091053)) (lf 16577798375) (lf 3522881)) (node (node (lf 1351717) (lf 1044936279022436408) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 135255500439656) (lf 4899512329) (lf 4899512329)) (lf 1957999) (lf 112160789856286)) (node (node (lf 11745452175) (lf 8560036922513145774088) (lf 11745452175) (lf 11745452175)) (lf 1728595) (lf 69827109511255) (lf 1753174))) (node (node (node (lf 9597689991) (lf 9371864833728054919240) (lf 9597689991) (lf 9597689991)) (node (lf 4362543157) (lf 7305793441184017317910) (lf 4362543157) (lf 4362543157)) (lf 15101321375) (lf 3416479)) (node (node (lf 1220741) (lf 738675560972320788) (lf 1220741) (lf 1220741)) (node (lf 17114325175) (lf 7305793459875714990136) (lf 17114325175) (lf 17114325175)) (lf 132506789404873) (lf 3211609)) (node (node (lf 100617059360903) (lf 16845930564) (lf 100617059360903) (lf 100617059360903)) (lf 1044949476249747652) (lf 1144046262788374702) (lf 138550008840236)) (node (node (lf 1466419) (lf 8560181037701221892104) (lf 1466419) (lf 1466419)) (lf 1761367) (lf 140204310421687) (lf 95668115193886))) (node (node (node (lf 109960357789828) (lf 139654620758136) (lf 109960357789828) (lf 109960357789828)) (node (lf 11585104751533025017898) (lf 130851950936086) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1990885) (lf 3277079)) (node (node (lf 14429905047) (lf 1130538756467507222) (lf 14429905047) (lf 14429905047)) (node (lf 1459221259681832964) (lf 130854232637496) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16040943787) (lf 3309929)) (node (node (lf 7046733833) (lf 1130533264412213352) (lf 7046733833) (lf 7046733833)) (lf 114912724082885) (lf 16175177961) (lf 131953475846196)) (node (node (lf 93091568025198314593222676) (lf 9002839847275296391180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1108007568553853078) (lf 8121131113) (lf 9298023798844391161900)))) (node (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (node (lf 65424767508519) (lf 6051207677487115059220) (lf 65424767508519) (lf 65424767508519)) (lf 1826971) (lf 14020088513050675216444)) (node (node (lf 94567463469188) (lf 1130534357481406472) (lf 94567463469188) (lf 94567463469188)) (node (lf 8389140541) (lf 9002902910864219226148) (lf 8389140541) (lf 8389140541)) (lf 16443547845) (lf 3277107)) (node (node (lf 6241296397) (lf 1044926383417786406) (lf 6241296397) (lf 6241296397)) (node (lf 1035945575462789254) (lf 8781695123058330501190) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104396091597) (lf 3359103)) (node (node (lf 15906218149) (lf 8707538817509052563464) (lf 15906218149) (lf 15906218149)) (lf 1513271052884082760) (lf 16443662517) (lf 112163608428616))) (node (node (node (lf 7231862348606289805445) (lf 9150485886046581620800) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076653869361651925158) (lf 7305649325995941199894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810637) (lf 1148555359906676926)) (node (node (lf 1543675923) (lf 16845471756) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 107763280150566) (lf 4362592303) (lf 4362592303)) (lf 16040911047) (lf 3227973)) (node (node (lf 10773348927599370608644) (lf 1130534360702631992) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 57729796874249) (lf 69826438324271) (lf 138549069316126)) (node (node (lf 16040452239) (lf 7674674271766769500168) (lf 16040452239) (lf 16040452239)) (lf 16309215443) (lf 69826975031351) (lf 2064508))) (node (node (node (lf 10134610055) (lf 9150548940839411433544) (lf 10134610055) (lf 10134610055)) (node (lf 11511308769138242404404) (lf 107762206408726) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 1843297) (lf 3178761)) (node (node (lf 47830836371475) (lf 1130531059751780372) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581121) (lf 7674737348549831868472) (lf 1581121) (lf 1581121)) (lf 136904835899593) (lf 3490139)) (node (node (lf 126456052433063) (lf 1071965573368102982) (lf 126456052433063) (lf 126456052433063)) (lf 1044949476249747592) (lf 62129856946281) (lf 105564793733166)) (node (node (lf 12148170899) (lf 8707800026287440527368) (lf 12148170899) (lf 12148170899)) (lf 7986667543) (lf 140204310192311) (lf 9150404802561591132190))) (node (node (node (lf 2885804043) (lf 698139315229851656) (lf 2885804043) (lf 2885804043)) (node (lf 1548443) (lf 6789149506826970382372) (lf 1548443) (lf 1548443)) (lf 133056612319460) (lf 3473693)) (node (node (lf 118208171532423) (lf 828752501791981604) (lf 118208171532423) (lf 118208171532423)) (node (lf 112713432342661) (lf 8707755023276515573828) (lf 112713432342661) (lf 112713432342661)) (lf 68726792478765) (lf 3457393)) (node (node (lf 3154485291) (lf 1130538761970434152) (lf 3154485291) (lf 3154485291)) (lf 130306155323589) (lf 7986913395) (lf 105565330604086)) (node (node (lf 134702322573477) (lf 8560181039900245147660) (lf 134702322573477) (lf 134702322573477)) (lf 8120885321) (lf 136905775554745) (lf 100067235512366))))) (node (node (node (node (node (lf 155655) (lf 7379517383576880857140) (lf 155655) (lf 155655)) (node (lf 103915996881045) (lf 82472901722126) (lf 103915996881045) (lf 103915996881045)) (lf 1549304248956272712) (lf 136905708437688)) (node (node (lf 11476787339) (lf 1130504670667014152) (lf 11476787339) (lf 11476787339)) (node (lf 2056383) (lf 91270471270436) (lf 2056383) (lf 2056383)) (lf 7852630117) (lf 3440927)) (node (node (lf 1237129) (lf 1044925283906158628) (lf 1237129) (lf 1237129)) (node (lf 1026932878649892996) (lf 9076734940747651481668) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 110016382146554406048989228) (lf 3309941)) (node (node (lf 11745452171) (lf 1099009161364930670) (lf 11745452171) (lf 11745452171)) (lf 8707854109071898132676) (lf 9224480056519836713138) (lf 131953610063926))) (node (node (node (lf 4630814725) (lf 8855301946572114755638) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855654) (lf 8560027921910960783380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1663131) (lf 1139548161054703804)) (node (node (lf 25840603750411) (lf 738675560435449868) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389107757) (lf 9076843009546522525732) (lf 8389107757) (lf 8389107757)) (lf 7449944167) (lf 3391803)) (node (node (lf 1288081174635470862) (lf 11141341222) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5436416071) (lf 8781695128555888640080) (lf 5436416071) (lf 5436416071)) (lf 130307497500845) (lf 3539327)) (node (node (lf 8707709974640019669132) (lf 8560027915313891016712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 132506252353741) (lf 136905641205941) (lf 139651399532616))) (node (node (node (lf 4764803079) (lf 136352327729216) (lf 4764803079) (lf 4764803079)) (node (lf 1515577) (lf 6789149499130388987926) (lf 1515577) (lf 1515577)) (lf 8523620447) (lf 3219847)) (node (node (lf 3556941843) (lf 891797947900542990) (lf 3556941843) (lf 3556941843)) (node (lf 4228243487) (lf 114360350015526) (lf 4228243487) (lf 4228243487)) (lf 9076870068535266164902) (lf 3211591)) (node (node (lf 125355869642884) (lf 1130512371275055172) (lf 125355869642884) (lf 125355869642884)) (lf 128107132035271) (lf 132507192058031) (lf 109962706092076)) (node (node (lf 16174817455) (lf 7305793433487435923464) (lf 16174817455) (lf 16174817455)) (lf 14832672917) (lf 140204444672231) (lf 138553498501216))) (node (node (node (lf 13356032135) (lf 9372062992111659581512) (lf 13356032135) (lf 13356032135)) (node (lf 12953526453) (lf 108861718052886) (lf 12953526453) (lf 12953526453)) (lf 15101305041) (lf 3195149)) (node (node (lf 12282159251) (lf 828747553654112278) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 8560226100085774745656) (lf 175926223028280) (lf 175926223028280)) (lf 1117024664621465800) (lf 3514795)) (node (node (lf 2617548809) (lf 1044949473161969744) (lf 2617548809) (lf 2617548809)) (lf 128656552321162) (lf 1657386792662138960) (lf 136351119769646)) (node (node (lf 64324987412517) (lf 9076842994153359736840) (lf 64324987412517) (lf 64324987412517)) (lf 135804653068487) (lf 9150697582724241866934) (lf 9371846796239801221150)))) (node (node (node (node (lf 1204357) (lf 7896107282434980642868) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759972) (lf 8560027918612425900046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810643) (lf 1024123)) (node (node (lf 5167489035) (lf 1130512367248523272) (lf 5167489035) (lf 5167489035)) (node (lf 1400987) (lf 101166076067876) (lf 1400987) (lf 1400987)) (lf 15906709733) (lf 3326245)) (node (node (lf 1515669) (lf 11007123492) (lf 1515669) (lf 1515669)) (node (lf 12027736550504451858438) (lf 129755526299716) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 132507057873069) (lf 3187075)) (node (node (lf 59926403915789) (lf 16510050422) (lf 59926403915789) (lf 59926403915789)) (lf 8707854107422429315212) (lf 68727329300533) (lf 109964048269376))) (node (node (node (lf 13221568645) (lf 112162400469046) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 8560172037099036901396) (lf 101717107859607) (lf 101717107859607)) (lf 794717) (lf 69826975227967)) (node (node (lf 96217938911367) (lf 891797947766325260) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980123837) (lf 7305739406784581795878) (lf 16980123837) (lf 16980123837)) (lf 7986798663) (lf 3440961)) (node (node (lf 1843359) (lf 1130512370469748792) (lf 1843359) (lf 1843359)) (node (lf 57729796874309) (lf 135253889826896) (lf 57729796874309) (lf 57729796874309)) (lf 9298240007368015970476) (lf 100066161770526)) (node (node (lf 11142328842320922066958) (lf 6789149491433807593480) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 131956429430988) (lf 16443547829) (lf 136353133035596))) (node (node (node (lf 2617434119) (lf 112163608428616) (lf 2617434119) (lf 2617434119)) (node (lf 4362543159) (lf 8560117995003019984918) (lf 4362543159) (lf 4362543159)) (lf 8523603999) (lf 3293443)) (node (node (lf 1220755) (lf 1130534357884059662) (lf 1220755) (lf 1220755)) (node (lf 17114341567) (lf 129753513033766) (lf 17114341567) (lf 17114341567)) (lf 7584161865) (lf 3178833)) (node (node (lf 6912663591) (lf 1130531062973005892) (lf 6912663591) (lf 6912663591)) (lf 114912455598217) (lf 1144046262788374758) (lf 123156845821996)) (node (node (lf 131954281660588) (lf 9076680864566774104072) (lf 131954281660588) (lf 131954281660588)) (lf 134155184259220) (lf 136905775440055) (lf 138555109113976))) (node (node (node (lf 1188989884648439812) (lf 139652339056726) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516157) (lf 9076843001849941131286) (lf 516157) (lf 516157)) (lf 1594336947366314084) (lf 3195157)) (node (node (lf 14429708439) (lf 1130517865746268182) (lf 14429708439) (lf 14429708439)) (node (lf 1459221259950293061) (lf 127555697705016) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 16040960235) (lf 3228003)) (node (node (lf 7046750217) (lf 1130537660848177232) (lf 7046750217) (lf 7046750217)) (lf 44535388872717) (lf 16175194345) (lf 105565196386356)) (node (node (lf 64325255864341) (lf 135249057988616) (lf 64325255864341) (lf 64325255864341)) (lf 999917328870719638) (lf 8121147509) (lf 7084360466799689891884)))) (node (node (node (node (lf 80273610948740) (lf 112162266251316) (lf 80273610948740) (lf 80273610948740)) (node (lf 9002857885867424645268) (lf 8560172033800502018062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827027) (lf 2056435)) (node (node (lf 9887797121270128132100) (lf 1130531058946473992) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575925) (lf 107763145932836) (lf 4362575925) (lf 4362575925)) (lf 16443613413) (lf 3162411)) (node (node (lf 1302683) (lf 891803996086911014) (lf 1302683) (lf 1302683)) (node (lf 126458200129735) (lf 8781587036667273412678) (lf 126458200129735) (lf 126458200129735)) (lf 139104396091621) (lf 3416479)) (node (node (lf 11611234445) (lf 7231799291609604079624) (lf 11611234445) (lf 11611234445)) (lf 62128917192781) (lf 16712114419) (lf 136352327729216))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (node (lf 135802505322663) (lf 6125057705276382412822) (lf 135802505322663) (lf 135802505322663)) (lf 1843421) (lf 1148555360443678942)) (node (node (lf 95668115988618) (lf 1071933685383413772) (lf 95668115988618) (lf 95668115988618)) (node (lf 1135012671898681516) (lf 101166210285606) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15638257863) (lf 3547567)) (node (node (lf 3557138469) (lf 1130531062167699512) (lf 3557138469) (lf 3557138469)) (node (lf 57729259970569) (lf 135255768875116) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574823) (lf 1294366)) (node (node (lf 12819226791) (lf 8707610875103090622472) (lf 12819226791) (lf 12819226791)) (lf 1761491) (lf 69827109511223) (lf 1835104))) (node (node (node (lf 10134560903) (lf 131954818023496) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023605) (lf 7674728322658879438870) (lf 66524816023605) (lf 66524816023605)) (lf 17114587351) (lf 3482023)) (node (node (lf 1482901) (lf 747682760227078164) (lf 1482901) (lf 1482901)) (node (lf 12819226783) (lf 7674728341350577111096) (lf 12819226783) (lf 12819226783)) (lf 136904835915977) (lf 3277145)) (node (node (lf 127005875364007) (lf 1130517868967493702) (lf 127005875364007) (lf 127005875364007)) (lf 936859236700815496) (lf 1144046262788341934) (lf 139649520484396)) (node (node (lf 3691421747) (lf 9076689871766028861448) (lf 3691421747) (lf 3691421747)) (lf 5839151127) (lf 135805995245751) (lf 7084369466302363254814))) (node (node (node (lf 1138699) (lf 698134917183275016) (lf 1138699) (lf 1138699)) (node (lf 1564861) (lf 9076897045045469675542) (lf 1564861) (lf 1564861)) (lf 1925351) (lf 3375389)) (node (node (lf 100615985488019) (lf 10403102742) (lf 100615985488019) (lf 100615985488019)) (node (lf 1459221259950268420) (lf 134152767569976) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 7046897673) (lf 1071984265065775208) (lf 7046897673) (lf 7046897673)) (lf 130306155323595) (lf 16175177937) (lf 136351522422836)) (node (node (lf 101716973740197) (lf 101164465455116) (lf 101716973740197) (lf 101716973740197)) (lf 9076798001593970114710) (lf 8121131065) (lf 7527172396562072010796)))) (node (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508503) (lf 82473304375316) (lf 65424767508503) (lf 65424767508503)) (lf 1728715) (lf 14020088513050138345532)) (node (node (lf 112159649513604) (lf 1130537656016338952) (lf 112159649513604) (lf 112159649513604)) (node (lf 4094074925) (lf 9076689887159191650340) (lf 4094074925) (lf 4094074925)) (lf 16443547813) (lf 3424565)) (node (node (lf 156136825651220) (lf 1130531060959739942) (lf 156136825651220) (lf 156136825651220)) (node (lf 126458200121478) (lf 9076843028238220197958) (lf 126458200121478) (lf 126458200121478)) (lf 139104396091565) (lf 3383707)) (node (node (lf 12684992653) (lf 82472499068936) (lf 12684992653) (lf 12684992653)) (lf 1513271053890756680) (lf 139104933028069) (lf 1638472))) (node (node (node (lf 1105927) (lf 9298059838636526469184) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 8560027923010472411158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2072797) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 698139315632504846) (lf 14161191059) (lf 14161191059)) (node (lf 4362592287) (lf 8560181054193896308774) (lf 4362592287) (lf 4362592287)) (lf 16040911015) (lf 3260741)) (node (node (lf 99517413499013) (lf 1130538758749208632) (lf 99517413499013) (lf 99517413499013)) (lf 7047028745) (lf 69826438291503) (lf 139648580960286)) (node (node (lf 131403384971407) (lf 8560117987306438590472) (lf 131403384971407) (lf 131403384971407)) (lf 14430134419) (lf 113038991888536552793096246) (lf 2080894))) (node (node (node (lf 11208351879) (lf 9298122893429356281928) (lf 11208351879) (lf 11208351879)) (node (lf 106115288719541) (lf 7674737329858134196246) (lf 106115288719541) (lf 106115288719541)) (lf 6510338129) (lf 3211529)) (node (node (lf 47830836371463) (lf 16845537300) (lf 47830836371463) (lf 47830836371463)) (node (lf 1441187619047702584) (lf 8560181064089500958776) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 136905372803273) (lf 3318163)) (node (node (lf 126455515504774) (lf 1107994370387132486) (lf 126455515504774) (lf 126455515504774)) (lf 1044949476249731208) (lf 62129856946257) (lf 109962840309806)) (node (node (lf 16308936883) (lf 9076734907762302648328) (lf 16308936883) (lf 16308936883)) (lf 65426780905495) (lf 135805189939383) (lf 9371765731446508404766))) (node (node (node (lf 5033287691) (lf 738675560167014408) (lf 5033287691) (lf 5033287691)) (node (lf 2056381) (lf 7231871364596804927524) (lf 2056381) (lf 2056381)) (lf 1876069) (lf 3490077)) (node (node (lf 118209782210711) (lf 828752499644497956) (lf 118209782210711) (lf 118209782210711)) (node (lf 15369576645) (lf 9076689904751377694788) (lf 15369576645) (lf 15369576645)) (lf 68727060930637) (lf 3482023)) (node (node (lf 10994736874783114616842) (lf 15570526312) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 114912724033677) (lf 7986896947) (lf 109963377180726)) (node (node (lf 103916265447589) (lf 114358605185036) (lf 103916265447589) (lf 103916265447589)) (lf 8120967241) (lf 136905775456441) (lf 109962840309806))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855256909476329340980) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702859460773) (lf 6125057700878335901710) (lf 134702859460773) (lf 134702859460773)) (lf 189124053827656) (lf 1121531563521933496)) (node (node (lf 13624270987) (lf 882790748243132424) (lf 13624270987) (lf 13624270987)) (node (lf 1466539) (lf 7231952429390097743908) (lf 1466539) (lf 1466539)) (lf 7852564549) (lf 3473695)) (node (node (lf 1515671) (lf 1071946881670430756) (lf 1515671) (lf 1515671)) (node (lf 1630279) (lf 114362363281476) (lf 1630279) (lf 1630279)) (lf 110016824868412175078228012) (lf 3252619)) (node (node (lf 15772016811) (lf 1108016360619688046) (lf 15772016811) (lf 15772016811)) (lf 8117504253868195217548) (lf 2007157) (lf 136351656640566))) (node (node (node (lf 9463472261) (lf 7896107283534492270646) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 90169885884436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9224371956932425629850) (lf 1139548161054572732)) (node (node (lf 25840603750407) (lf 1130494775330652172) (lf 25840603750407) (lf 25840603750407)) (node (lf 1024061) (lf 127554355527716) (lf 1024061) (lf 1024061)) (lf 7047274567) (lf 3350935)) (node (node (lf 10671546511) (lf 16845684774) (lf 10671546511) (lf 10671546511)) (node (lf 7047028807) (lf 127557308317776) (lf 7047028807) (lf 7047028807)) (lf 139104127393965) (lf 94568603549726)) (node (node (lf 1433647) (lf 8707601867903835865096) (lf 1433647) (lf 1433647)) (lf 132506252353737) (lf 16712114357) (lf 1671244))) (node (node (node (lf 1543626759) (lf 138551351017536) (lf 1543626759) (lf 1543626759)) (node (lf 35737953558581) (lf 8560036930209727168534) (lf 35737953558581) (lf 35737953558581)) (lf 6510338079) (lf 3227907)) (node (node (lf 3556941829) (lf 1044920335231418382) (lf 3556941829) (lf 3556941829)) (node (lf 8523341871) (lf 8707908129171172032550) (lf 8523341871) (lf 8523341871)) (lf 1908841) (lf 3227975)) (node (node (lf 125356406513796) (lf 936856485035114564) (lf 125356406513796) (lf 125356406513796)) (lf 114912455614601) (lf 140203907735727) (lf 112161729380396)) (node (node (lf 16174817453) (lf 7674728314962298044424) (lf 16174817453) (lf 16174817453)) (lf 16443285653) (lf 140204444672215) (lf 136355548954736))) (node (node (node (lf 7305658333200028598407) (lf 131955086458956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16711622837) (lf 9076734915458884042774) (lf 16711622837) (lf 16711622837)) (lf 123709958095056) (lf 3293453)) (node (node (lf 14429642899) (lf 1130504671606538262) (lf 14429642899) (lf 14429642899)) (node (lf 175926223011896) (lf 9002947957855609290808) (lf 175926223011896) (lf 175926223011896)) (lf 1117024664621449416) (lf 3539297)) (node (node (lf 7046750245) (lf 1130531063778312272) (lf 7046750245) (lf 7046750245)) (lf 1679437) (lf 132507192107241) (lf 138550143057966)) (node (node (lf 64324987412501) (lf 127552476479496) (lf 64324987412501) (lf 64324987412501)) (lf 122609976533143) (lf 9372063017957162926262) (lf 136350046027806)))) (node (node (node (node (lf 1138823) (lf 8855337974269622157364) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424759956) (lf 90169483231246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810635) (lf 1040507)) (node (node (lf 3020005381) (lf 936833943771676680) (lf 3020005381) (lf 3020005381)) (node (lf 2056363) (lf 7305793448880598712356) (lf 2056363) (lf 2056363)) (lf 16443580645) (lf 3211559)) (node (node (lf 12416360585) (lf 16845668388) (lf 12416360585) (lf 12416360585)) (node (lf 127008023060679) (lf 135253084520516) (lf 127008023060679) (lf 127008023060679)) (lf 139104127639757) (lf 3219847)) (node (node (lf 11068316684945203691532) (lf 16846340214) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8707854109071898083468) (lf 13724936103172250681444) (lf 112163071557696))) (node (node (node (lf 10000375941) (lf 131953610063926) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669479) (lf 8560181044298291658772) (lf 135802102669479) (lf 135802102669479)) (lf 8389369933) (lf 14093884496544902529086)) (node (node (lf 783713206178758790) (lf 1130517865075179532) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12685058221) (lf 7674674288259443916838) (lf 12685058221) (lf 12685058221)) (lf 6912794663) (lf 3473729)) (node (node (lf 1843393) (lf 936849887965347896) (lf 1843393) (lf 1843393)) (node (lf 44535120437257) (lf 8781713156148537688168) (lf 44535120437257) (lf 44535120437257)) (lf 9298226494919463764140) (lf 105563719991326)) (node (node (lf 11142328850567594819598) (lf 7305658325498614562824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 131956429430984) (lf 9298276040563618513076) (lf 138552156323916))) (node (node (node (lf 4764917767) (lf 8855355999663247949896) (lf 4764917767) (lf 4764917767)) (node (lf 66524816023607) (lf 9076626829067826954262) (lf 66524816023607) (lf 66524816023607)) (lf 15101321431) (lf 3318163)) (node (node (lf 12147925139) (lf 1107970730014720014) (lf 12147925139) (lf 12147925139)) (node (lf 12819292335) (lf 134151559610406) (lf 12819292335) (lf 12819292335)) (lf 108807751488355205487820872) (lf 3211601)) (node (node (lf 56628003266567) (lf 1130533261996294212) (lf 56628003266567) (lf 56628003266567)) (lf 128106595131529) (lf 9372026984762366017710) (lf 131952938975276)) (node (node (lf 16107700398) (lf 107761266884616) (lf 16107700398) (lf 16107700398)) (lf 134154513055892) (lf 136905775308983) (lf 139654620758136))) (node (node (node (lf 13490004103) (lf 136355548954736) (lf 13490004103) (lf 13490004103)) (node (lf 516139) (lf 127553416003606) (lf 516139) (lf 516139)) (lf 1892581) (lf 3277077)) (node (node (lf 12282159239) (lf 1044920335768289302) (lf 12282159239) (lf 12282159239)) (node (lf 1459208065542299652) (lf 9003074058645175894072) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 15906726091) (lf 3309923)) (node (node (lf 3825508361) (lf 1130538760359821392) (lf 3825508361) (lf 3825508361)) (lf 59928820162573) (lf 16175194321) (lf 112162266251316)) (node (node (lf 64324987297813) (lf 82472767504396) (lf 64324987297813) (lf 64324987297813)) (lf 1108007568553951382) (lf 8121147497) (lf 7527082324569524437036)))) (node (node (node (node (lf 1089541) (lf 8855355988668131672116) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 8560181040999756775438) (lf 1499191) (lf 1499191)) (lf 1827019) (lf 2056427)) (node (node (lf 112711552835723) (lf 1130533257969762312) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362575917) (lf 8560181053094384680996) (lf 4362575917) (lf 4362575917)) (lf 15906676933) (lf 3457325)) (node (node (lf 1269907) (lf 1130512369261789222) (lf 1269907) (lf 1269907)) (node (lf 117661167575174) (lf 9076734941847163109446) (lf 117661167575174) (lf 117661167575174)) (lf 132507057823949) (lf 3506557)) (node (node (lf 12684992677) (lf 7305586267904576503816) (lf 12684992677) (lf 12684992677)) (lf 62128917192777) (lf 136905641320629) (lf 138551351017536))) (node (node (node (lf 13221666949) (lf 7896107289032050409536) (lf 13221666949) (lf 13221666949)) (node (lf 135801968320663) (lf 6789140491931134230550) (lf 135801968320663) (lf 135801968320663)) (lf 15101305037) (lf 1148555360443678910)) (node (node (lf 95668115988614) (lf 1107970729880502284) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564735) (lf 8560172046994641551398) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 3178821)) (node (node (lf 3557072901) (lf 1130533261190987832) (lf 3557072901) (lf 3557072901)) (node (lf 7047094345) (lf 135256305746036) (lf 7047094345) (lf 7047094345)) (lf 62129856897071) (lf 131951999451166)) (node (node (lf 11745419407) (lf 9076545756577952743432) (lf 11745419407) (lf 11745419407)) (lf 1990867) (lf 66528440148023) (lf 1966192))) (node (node (node (lf 11208302727) (lf 139651399532616) (lf 11208302727) (lf 11208302727)) (node (lf 8120639541) (lf 8560172038198548529174) (lf 8120639541) (lf 8120639541)) (lf 14967038111) (lf 3514795)) (node (node (lf 12147925125) (lf 828747553519894548) (lf 12147925125) (lf 12147925125)) (node (lf 17114325167) (lf 9002893914660080746552) (lf 17114325167) (lf 17114325167)) (lf 136905372803301) (lf 3293529)) (node (node (lf 127005338427527) (lf 1044943975603830854) (lf 127005338427527) (lf 127005338427527)) (lf 8560226109437932765320) (lf 1144045712696983726) (lf 98967723868206)) (node (node (lf 11289920813158069854226) (lf 108860778528776) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 7986667591) (lf 140204310323415) (lf 7379517371482252951582))) (node (node (node (lf 1006739467) (lf 1130480481410842632) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 134150485868566) (lf 1548467) (lf 1548467)) (lf 1990887) (lf 3391773)) (node (node (lf 118208171532435) (lf 16845553686) (lf 118208171532435) (lf 118208171532435)) (node (lf 13758963909) (lf 7674737355146901635140) (lf 13758963909) (lf 13758963909)) (lf 1941613) (lf 3285391)) (node (node (lf 1333096278577676296) (lf 1130534363923857512) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 130305886871749) (lf 16175145169) (lf 138550545711156)) (node (node (lf 134702591025331) (lf 7305793435686459179020) (lf 134702591025331) (lf 134702591025331)) (lf 6510272585) (lf 8121032761) (lf 9371846803936382615596)))) (node (node (node (node (lf 4630585349) (lf 8855401024664405458996) (lf 4630585349) (lf 4630585349)) (node (lf 65424633258007) (lf 6125057704176870785044) (lf 65424633258007) (lf 65424633258007)) (lf 2056403) (lf 139104664527069)) (node (node (lf 112161729912970) (lf 1130538755527983112) (lf 112161729912970) (lf 112161729912970)) (node (lf 499765) (lf 108862657576996) (lf 499765) (lf 499765)) (lf 15369543845) (lf 3424567)) (node (node (lf 156136825651212) (lf 1130533259983028262) (lf 156136825651212) (lf 156136825651212)) (node (lf 1646665) (lf 127556637229126) (lf 1646665) (lf 1646665)) (lf 132507057627309) (lf 3408255)) (node (node (lf 15906349229) (lf 6125057697579801018376) (lf 15906349229) (lf 15906349229)) (lf 12396716473473078755400) (lf 16980582645) (lf 131954818023496))) (node (node (node (lf 1006706695) (lf 112163071557696) (lf 1006706695) (lf 1006706695)) (node (lf 9076626847213796245654) (lf 9002749780780306956310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353229) (lf 3162371)) (node (node (lf 12013723795) (lf 738675560569667598) (lf 12013723795) (lf 12013723795)) (node (lf 8523358271) (lf 9076689888258703278118) (lf 8523358271) (lf 8523358271)) (lf 16577781959) (lf 3293509)) (node (node (lf 125906229502117) (lf 12349300792) (lf 125906229502117) (lf 125906229502117)) (lf 114912455614661) (lf 140203907735787) (lf 95669054717996)) (node (node (lf 8781505959233624260750) (lf 8707691939896383438856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16443400389) (lf 140204444672243) (lf 131955757547606))) (node (node (node (lf 13355835527) (lf 9371909869724328706120) (lf 13355835527) (lf 13355835527)) (node (lf 12416639157) (lf 8560181045397803286550) (lf 12416639157) (lf 12416639157)) (lf 6510321745) (lf 3293449)) (node (node (lf 47832447049751) (lf 738675561106538518) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702584) (lf 9002902921859335503928) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1117024664621465828) (lf 3375457)) (node (node (lf 126456052375686) (lf 1130538759688732742) (lf 126456052375686) (lf 126456052375686)) (lf 1663051) (lf 62129856913489) (lf 112161863598126)) (node (node (lf 12282388627) (lf 114358336749576) (lf 12282388627) (lf 12282388627)) (lf 135804116164807) (lf 9372063017957968363734) (lf 105563719991326))) (node (node (node (lf 9597722763) (lf 747682759421771784) (lf 9597722763) (lf 9597722763)) (node (lf 1564851) (lf 7305658340891777351716) (lf 1564851) (lf 1564851)) (lf 7315726437) (lf 3522845)) (node (node (lf 7896026205551422750854) (lf 882795697320525860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13490495621) (lf 108864805060676) (lf 13490495621) (lf 13490495621)) (lf 68727060930605) (lf 3178869)) (node (node (lf 11745468587) (lf 16846225512) (lf 11745468587) (lf 11745468587)) (lf 130306155323533) (lf 16577896691) (lf 112162400469046)) (node (node (lf 134702859493557) (lf 8707908114877520871436) (lf 134702859493557) (lf 134702859493557)) (lf 1549304248956272712) (lf 136905641238713) (lf 117659421818926))))))
set_option maxRecDepth 524288 in
private def p19389 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a323c647000d18fe31f80068c9b19340034c6f89760c52615c04b185508d6194823497e318545f84be980a22fa25e6c115179918a630886288183045c06045858c2a161231ac6130c6918e630986388c77184c31d44f58c2e13d2313c6110c4d189630886248c4718443114129822a04a2315c6110c5515561538554846f018411b43e9897e0fa25d6c06117592e9602e8ba497930b4c5e440a18c2602825c2c06517092d8621f8b6098db012c0288a0698d70df41824c69876a0faa633c0e30029319602b81b702b9318e1a1831898c330cc60244cf8ab6133a62fc059063131560118c5498bb12ec18c4c2f892e30ba5c9c057183908de11b8b9298b7190c3624c59845e315e260815a8453057c0ae82290361315624182f298a704840984c5196ba0b725fec1a103a10f161e28bfc82c3018411b8160989f08b44054c1d89823072626c065170d30b61f28c2c87d3018c1f4831a989710ec1e64baf888a2eba624c56d09c1311e0168072988b121c2c846a38e3a1a8c1394c4185d20742384c0bb0046032236bcc4118551ae633086a70d960c222dec4b506920c621e8c5cf047d0f3e1e7840d07a111a601184030da61b5c38786dd0d721c2417984690b79310e2e783f0988302a433586c6987f11c42a84c3d8966137a61dc41d082e0faa61cc3d9061930de23985de986b0d3c6114c2f806630ba619c6b90e1e1b4c203450589d61412618c0bb01c12e960db8ba4985f0e0c1824c2d87be109a615c4ab061530a62df847a846b01146084231846208d414946eb8682138235fc70f0dd611b2327c64f0d7d309e32e806c984b12d41a08c238922138a5efcbdf00d9308603f80b2983f123426f4c1d845e057a60dc4ed0aa130662b384b10aa12e5e2b38b96982f1a543414c15830e0a4a5efcbdf0d71304e00f8c04975b12dc5d64c11895a0f5c1864c0f83722e92606c0370225302e0ce8195052530265bd86c4980f105c1c24c05890e0bca1f9c5e10a9211ea1f8c3f1082a0fca5cac0651729300e1da83ee980315fc24d847a975312b41ee830c8cbf1b7432f4241897e016418d423f847e09fc1204b79891e17fc271466b8e0e19aa339c6f70ce5085602f83188423085413b821096872d0c091480b80ca2de23f8c0ed08ae0fba3f6c7f110160a943f647f185360a5414b87f08a6317245d4452d8a6211c42964bff874210dc1c746978dfa1a5a0a4c49f02912ff61e0842697f701fc04d4bf98afe16ba5fbc57f093616ba5fac2cf0471179e14985838b0607822f1c5e308ee179a0b0c4c102c12fce059818100fe0692390c2270e421a7e385869e97e30edc2c24bef8d8a1c06387870097db01fc0584beb830200525f4c4af06152f9e028830c8e071bdc3814be583b20a4a5f1c4bd08f52f8613d842697bf1c3c32e46cd97aa1b32361c6c30e1a196a5eec47b0c2a16042134bdb8962137a5eccb7302752f5e15d82de97ab1c343614bd3882610941c34bd189060cb41784bcf8b56189a5e6c0ed08ae04a2050c45905b218ea04fc09f001602825e5c43b05ee0e1a5e4c61308aa176c31c46d585761b525e3c5a90b3211ea5e2c2a50a0618725e1c46117830b8c37186e50d612efe2768bb8977b184421e859f0c552eee30982cd0c7518a621f86289773184431386290afe125423d4bb780562ed624e86458406051a321c0070c8a190a5d9c4f106c92e260318b889763184c2df8639082a16125d7c4610c662d0436f4b8987d22e225d6c22d02bd2eae131860897530b4c31b43c3898605721dfc3bf0786109a5d3c45b02612e9625b815c974710ec1c54ba18b4e181a5cfc1d904751b5614d82e28c97192c36a84028c7b184c31e46a18dee1a825cec1c502612e6e1da8426919b0d04328466d8e1e19b2382c2a90261193e32787049197233446584269733127c01c83048d1b0d14328c4b5063106d6328868c8113046404441b1836a06c41494b918dee1b52340cb910d012e5e276854c972b130c18c4b938982057a5c8c71d0dbd2e3e06680d300292e3623c85ae971710ec1e54b89897e0c725bacb7508c12e1e261831c970b130c0b04b83886e0e841c3466f8dee19ba37ac7070de92e0621b838696ff10e41588b7d8c2218a25bdc70f0d712de6261815e96ef1a543704b758e261b825b9c6bf0dba1a2a5b8c4030cef1ae438786d28ca7194c33b811c8c6f184c31b4b6f822a04640584b6d8b160a8430d44e789da14aa272c4e508de139a5b5c47708f215325b4c46f08e2153238dc2e70e2d1be638d871d0df11bee06b830307a1195632a86fa96b30a8c5ac4b6796821c425afc29f16bd2d961218b63850e06fa5b0c6110566149c31545558c1a15525afc60d0866162c30d4b5d8d561a5638a86768c832d4c16f417d8c821a540be4b5b8186161c1e64b59886613fc30e4b5782fe0abc1494b55886604725a9c7130d551556219861a8aa7195c13640b78aa611d42aa40b5816a003c05b4b518e4a1ace16f86598cb21aca374c6410dd211b234cc71d0d312d3e1da83cc8e271c543894b4d80a602c25a5c2bd05c604945a4c6a9168f1c743404b45824a2d0e39186898dca1a225a0c71d0e3519f617186578e361c7435442e78cae19f2172c75101261eb2136c2e704da0b9259fc42d0532047259ec36107092cee437839510d12ce627a828d084d) (ReplayFast.packedGroup 6 0x33f622a863899f7151c67b4cf988a233de16b863a99eb195c3184cf3855a2df2678c53919df0b24226863283e70a7409a825703e533b624c81449973030c65c4ceb885e1872138c5c90c7107c613881f099d3050c24e84990c5516d622285b499cf05ec0c846e3885e1b8a672c5a10c4d054e0a98bf499c71464286847a997f112465f4ce18b0e155266fc2bf0c612f5e1298bd699bb10e4159845105a62df431c863b0a22330a664c2b319910b7e12982de99b714e43194cd983b2083a66bc41707153356320861a99a70b7c668cb530c39333e1e6841d0715333621c8626999703541e646858d3e1a12664c439196d331e24d8304998b12f40ad4cc389722ee2660c3b9018132fe2d98630997b19542b24cbb876a0fb265cc587041d32de28e8b7c91fb12e447e4b4585922d143184cb5897e0c52368c71f0e261b42659c3b5079132c62dd86308b6b16d43184c9996d23262657c4bf18bd32b624e814299570d942134ca987921c3601b870c994f03642d8823c994b124c0a14ca380c60c5a5b8c02316e20bca650c493193f00ac0a2471586921c5264ec2d90c71326e2288638993312c427046eb89221baa64bc4f3031132560db81ca992700d41048c7a99230cfc6354c8f89220d2c635c03318d5320e2488c82991b08040a348cd80ca2332328c0630ca1322e24582f0832f12d40cb4c898aee0d2c2704c8781aa083a642c36109e908ae25a84e08453076411e4197868a08520c9c197045211bc0a3814503ea064c0d88293045605620cbc19703fa0502641c3410609320600c8c7f807e30ac361c6c300d931f631f8663012931ee24e814698f3102c1f74c7781aa2d3a636c0e70181316e24981449873127c0a34c2186a22dae2bb84e0953300b41a68072950f127c0a24a3b833205122dec0590b7928e637783d90c9528de05d80770042316c3774a2180b2194250fc059069201ca50dc02d069e01ca1c7c1bb18410e261c4840f071d1ffe1ec87fe94070b4411e46ef809e30e2234c5f108d119be1ec8a3680fb280c377866f00f9283e0ec820a80fb01f4501c1051405281e260815c94071ecc1ec8a428e1f061c23d407d82221c3c03e8057170e281a387c07d00ae1c3c5c38a968e1f041403e80570e0e2a845018a9915121c3c3dc855f09821edc0ae810b038a1e4412987710b4e0842387ca3b0e1e1eca506c4750a51280e03e8057170d020604081888e131c3c51d439d896212342b384de80fb283c03e86ef063e280c1a4834f073a29fc53e804b020a28d41ec83090d8a1b2433686730222042c53d8a1f0e12092c61846a587b228d21ceca0300fa1bbc18f8a0d17d21b143638b7b0d4a1bbc18f8105021617ac5508a0b073a15643d983d90ffe286c2598a3909bd283633786ee94170fe43d94a03940601f2503ca970bee2a22501c111154e17dc546439b97a21bf41cd407d8dde0c7c03e8349141a281c5058c6d095e041450183d90c960c32506c6ef00fa0d2418f8a0d14fe012c0828a3507b20c24325c64b0d912836377831f144204145f486c9172228345214a3f87b230c2512c48f096617e426f4a218dde01f4337c349153d01f603e866f140d101660883d7080923f65b585e880fb1bbc03e831f11fa2a0453f804b094e0c2c3648b91020a28d4506c3d9080523f608888fc94131a5459f48fd80fa1bbc18f88fd15162a5c5f486c90ce60124082810b147a28941ec8a3e91fb05ac54644058d922e44202407d950a01f4337ca0d02d60444504445d89760c7203ec111154e2a84377831f06862a1c082804902d6042c51b88fd144202ec01186b50d6e1af431f866f172201f403b8709080e100c14f842d023e11741ea84090ce930ce61986b4950f2a440b58a8698eb10d41e54c7381b618fa638c4170111033e06780c08c8f191c0544c55805a31262488304988f12cc2fe84e2947f08646184a398922123c51c8a3f0046301261ac48f079d290601380728fff0f5c52047fb8ffe037c3fd4bcf80ae01ca5e2c7710f7209543c84b6d83be0302323c66b0c8d2a7621d86f7879610741c346ef95421bdc377879c8e1f0f641ed8a9c8dfb1a9435d46ef8dfa0164377870e8def1bdc3ce47e380ee190a3ebc7d704a21f8a511c059062d1c5602c86ee8def311c02c86f7020a2a84085811114461c5425985f918691c5638a8325153a2d961ed87b296b317942ef82d1153711640944a2396b208441928a23153607b43b84b59864a2a2238ac32514751bde550871500b21bda59cc3630111240e4808903084d1c761678b648e2b2a8418b86f685df2dec177470f866e0cac548408381060de45d9470d892e0c12385c41507991c1e0dc84bd02b91bf61958325151d1bee33780068def0cdc1928a968637130c18d46ef896a0c6a1f9c4b907e51bb630b8b388dcb12c462446e38c1a2f1236ec611179d1b6e21d86fa8c5f183c31746318c1e18c236cc60d16b11b463068b6c8c37183430d461d8c1a1872319c60f0c651ad61988c548cff1ad433f46498dca1922353c6e50dc519a635386688cc31a9c330464d8dba1932333c6dd0ccd1a4e37e86928d3b1c2c34e42738e2a09ca204c71d0811075e37b81d68d4b1c1c36846658e1e199231fc70d0c7d11b6377846c8d371bb423644098db21022324c6db081109ce352827283af1a6c0eb40078c92)) (q (ReplayFast.packedGroup 6 0x2bc11a8c3d080a019440585cf0639101618f804d084a106c209842106fe122211ac90d083612dc210823500ca202c18e80f307dd08d64b0848d0ae612dc26f80af017223540b7804d0bd62344022831f022a32041bf88b7046a10141748ba686ff068440c809f00660dfc1aa401d91aa0c7c25b80b9015e15cc24682171016057c0ad8009037233b400e821d094e233c4ae8c81103222da253c48d0ae602bc25b821702b606e40af800919da007410e841b0842202c03083ed09be235418f80b9084a09ec1418413187a17e4313863b0bd211e429581a1091308d40b788bf120632044524235918224ac64088a8843b241c4c3816f187a24e200ec41b042e202c25b815b0372057c0048ced007a235418f80af0ae6123414185b10c7a0874483895b046a0074361421d896e085c0af8061007a202c25385b911ea12a42d8821d12c22ea4362893f096e0a242108d2b0b0a24344c5847b091213a435f44a7883610841f684a712c20f7443644a7883610841f688e907ae21b21cdc03919d904ce026827b051221f4107819b1949006e4c0801b0932066c0998d1519da00e4116c035079d006e00d80af809a228200dc133009a245405788ef003608b40328957065201744888905003a31fc4ba832f8ad623ea116c133009a245405788ef0036241400e80410836108460e897907de08b432d806d063e0ca418d8956845b2f5411a8b8712ad02be08b841b084204540308237045a313c1f580fe803705cc026891502660cbc19e801b001200cc38388a512ea02bc69d8900815f320405788be803701040b9804d122a04cc197839b11a6006c19e84250836104c2108d431206129c36186ee87370cf421281170836104c2108119006e350c00a890300c2129c46f83d90dde1b245c883c7080617cc484432f82e6245447f832f021a234a197c33d02e6109420d841308421ad435b86bd17aa2e44197890b183a3164032805d0372240c4888c2b12e90cbe19e82350bde24042018c4f07b6237a099c04d02660cbc46b8932865f220c47088928267013419d813319da066c01a8031001200e4383832f0aea32541cd8d1b10f2220c43d88991126120c35a85f706622dc435b83d317aa30ac5c3888a873725f40ba893e865f0cec0048707002e02e4197433b91ca224c43f816b11050cbe19d832f125e05d44b2432f865e231c0ba88c0865f00fc1cd88b112960db41978c26873705d4454892906da120c5ef433b802e223c68d887511320db4449855f06760e6a296c19b093215cc4a3852c90fb23e443e887f02c6220a40cc119103128de4908165120d246e48681651249245648d89151125193e3278c449223231c0b988be91f712f40dc8c1a91df23bc0b988de91cb239451b48f991f605bc0b488f891f724440b288fa926724cc0b988fa91af05d446b491b985e246c0b28904985f05b40b988f8946f24cc0b68910922b21fc0b3887c91cb05d40b4891a91c305c40ba887c91af224c0b7890491ab15cc25b8d38815f046408a81b7015d20660d0809a834712640d18144809b04140858d3511ae04446a8804d04f6106c1448421179e01cc029805907da238447288d5122a0f646a7820b11f207a440c48e591c2106c21083ed02220a24141823902c612341468283022a353c37288bf037e1fec48348e191c2058c6a788de809b235c5e7804d1221235e2098421069e0f2a026c8e5009a235c039805300b2230449584af1a6e3484617892f11520c9451b4d51805a34de2098421079534d60888413084234d44998d4f120a058c6a8891a9a6b04446a78d5302e2059c48880571a6a34da6a9c413084223ec0b588f91aa3015c69a83ca8ff706ac3fd87d2987b17f461e4d4f805633b26a6c573091a08aa6a5c4b90aa133b60cd8cec9a9317c43254d4789262daa6a2c1bf0395350e08b811900ca00520ddc1bb016902e60db80b89a67045c08c8d329a5f2eb425b841b0842019469746458c8a051c6a0c20107992f7e1978bdf05e134fe22681248173046408a805d017134f621982a70c390f0e03283c299a710cc6694d3b8836108403284c3189e34be18e8c1d07dd25d6483817312e91bee37d80c897c713b425e828305121234697839d17c6170c11e4d39891a1382690c497005a0d346904d378826108408583ca983313b460c4d35822e046401680149a6700ac00a4d3192a224e46028d151309309e1778c269a5f1234144842109da0e7423d85ff0bfa1612696c8ad116e01143254b8d971a14aa695c5ff09bd34a613d8289194a346401a820e928f09ec14484b709be329468c815f0b4200d4130820e910f007400c88a48677221c19a833b128d221e447832d110d349e049873e9a4b18e42a64d23892e34861bd83049a3f1b0c11a452f88ea14ba68ecbd905e1346e68d8039005a21f268dc887005623fa68cc1170232005268bc2bd05c11b7621e82b10db9192e1eb864b1821345610181429a27024c08f450b8a16145c23d4d11892e12541e44d0f8856334a356c4570b9e03f41f7469f8d3e1ab2686c61701f713c421340f781ee03ec00a4d0b876a0f2a684c5150a1211ea683c35d06aa12d418e45b5858616d25bbcb7708c1341620e841707dd340e197832d13cd339e58389cf06762c2a551c4ef06c92a0e14b8ce6934f269c551816d1505340616b8cff8b8e) (ReplayFast.packedGroup 6 0x1a140914ca785360b7665382dc9a87168c23d4bed882e0e1a472c54911c90d5e5f6805f00a60d5a69fc20f006a083269dc44d0592048a69cc2b10b561892698c10b1a6134de0138bce9a6b0b2469f40d78606035c5c54d31929600ac1054d2f863e21d2696c47709bd242625c8909002934ae0b589b8861f0c3c1ad4d2985720b72692c47908ea1792691c3b51a3f0bdc5c54d1b892a14aa68acb510c65344e22a863c84471a14111494b8416252c0a24d0f80a62fb2675c4990a55305630b8c1481f30ed421d82f7079103d607c80f50029087e161844d0b72087c09149058c2a2412670c2b119c92e6e21d8b9a992f021464b4cdb877a109a66bc29705c52e1e22682c9168e2d045c3427185a609c24a5c20b093a083a463c1d9118d06464a5819081fb03f46404ccb857e0b8a661c457025132e62e4823c996313743054ca796a61552652c43b070926ce22b80fd025126b625f85e083130624149499f935a267c0b889b298ff107c20883ca82a712c463f40ef81de054a64ec4691986028264ac4b709bd19fe64a867f0e32338264ac0c319170a9c5aa4c89846e23a25a1c2c9089a2d0c6774c8183b208e2619c08b18651c6e15384330e352f6e5ed84df18ff12cc31e4c13982626e2633c94112fe05c44874c5982ea228a62ac4df17b612cc31b4c4f88960b2429680df168531164518169124d07e60fc8292987f041411e4c3d956a26e40b78a8498670b9c202423b83b2172411d4c2f80ae281a614c05702bd309e2e4846896af0b545ab4c1b885e0dbc30e415998ae2e140ac806107e1304e4d5816713cd303e14d861a8ca7194c3554be38b562d825f0c5a717bf03541084bd389ba0d6a1bbc0a10a7e0dda5a5c44b16952ebe14081a48c53146c3144ba981e20c441f84b878b72329c0914b75881a10741c6498781aa076c4c34b71820a0bbc098471b8c3a1c6c2024b6f8816335a5a4c61703060a4a5a2c2af027e1694106460789ba181a54dc0e918cd2a1e02980729507251c5aa4a3b8216084251bc6ab05c5280e2d284d70c15262e09f85a50421261e0718cc0930b0fa4089497985ba25d65a4812292cb074c351495d822e076c5ab495788660a9c4ab811c925302b4494495b827a034410849578e3615524a8ca8312971a5c33d494796ba0b8a4a1c2f7071124e610889338df60f3a497c46f187d24ae25e806102b9151e0ec8546925302ac00a492186b60dec1ac491b8c3a232e46587189223076c00a490d88760bdc45e83c88d7f0a9421785030c3a1c5c17386be9217021c03f838691af176446b4909830a06fa483c03118b5017602e815e920b0774149490388e611bc2f24901820a0d6a2c0c58108f523fe1ae835300b20c7247dc05702b123e617b8384831302140c448ef88d2352c05041f583ea0a4a474c45905b218f2472c54b08f5238606188df8b4e224a46bc5d308f5234e0c18c848c830ae432048d188960492467c5491909232e32c82e2918f0b4414948c5830613d2461c0311475230606f88bf8896048a45ec41d070922de27e8cea91530bdc452c0d5079d170e2e1854091330764075823c91270bdc1e7488f834a05fc0e745cd8b86173423d454583b2280a2a0c5410a8a11ea445c60f175d1b1621f86c4910f0a6c68746d780961b5a441c331186512961638cda834712940d1487f889a2d1243dc491191121e615186be8b7311342dc452d858614b2209c2b1082510161538404843b016410e4875804a322a436c49d1a291bae25a86ea90330ccc60946fb80722a1a377c34f18a90c6e032831a829300e40a446c58c220dec1b98be116f91b0e1648b47168211342dc81230b6203641f741f188520e54230418f83e2063a35fc4311a25193e38c86590da916e616486308a8f0a9c21986950e26047465c85548a5b112465844e988a20b4c31c44cf886e0e9423344a9852e0b72253c5a7079912262a380a088ff01dc01086fa88d3116464e442588161054210c5a71995104e2d08624880b10cc08f43818a4e18a21bfc5c518510dde16c8459014218e42a18c2885df0b6454d423586ee0e04213421d868e29020d1c47f099d050e1a78a208267002418c40b98b3e189a057c33f1a4500fe19f803e809b2dd430e403f86f62e6200ec0310345006e4c0801b015e007448d804d007e14cc00e819b19da00242b9828d05062dbc6a2404d803a15cc246804d096630f426f887d0bf233b401a8132807f15cc20d8283007e13b42588d24807f0074057848d124228dc4c3816919da066c1cd8939002e050c4a88d1503c60ccc4c28d310af617b4327401d815e109420988d5003a0bbc05c803f00ca0d041a28d431a5e24e40b7890700620e1c29640b985de00742468573096e137c05785b1187a17e410e8ced03360024694403f803a0bbc4ad804d11aa0dfc21280b90826106c21088cb063e02bc11a8887007d0bbe25b8707037201845f1815a807f00fc68f8986846b12342b984b709be235418f80b9084a106c209842119da066c0048143181e057c13088cb12b6261c49c803f1a91007600e848d0ae612dc26f85eb11aa0c7c05c80af046a33b40cd803500620e6c00480170286057c296826106ce2f4c69483450bf234b417788c1119e231446188bd09520f5c23442ef807e3204036894305de197211ac48d0ae612dc26f88d50172))) (q (q (ReplayFast.packedGroup 6 0x27ca3d4c4d70f9105760ae84d70bf212346e787c90f8217e42fe84db09ae12340ae87a91b9e04bc3e283970f7d1f062fc84db092612340ae87a91b9e1f0409787c48f830fdc3e08be10b9e1ddc12487888f7f0ebc57447a99b9e1e8a12dc371031a1fba0aec15d0922123426b849309b617f42fc81ed04b51d5e1c88ca50656213a1efcdd9139d096e1e7874b01862f8409787c308560f7c40782a1023a1a54370825b08c2111422186c390c2171c42c425b8722329412d43df825e1f0c2158be1079e030c1fb812b0f521d5c3b987bf0e6e0f941ef82a1023a171c33a86c30f951ea64dd874d1356173c1da83c9081610ec1f683b104b6202c3d449bb87d208dc3ab874d13560ed41e4843b0762096c3d4c9b102c626ea3abc33306522b4c0b78a8e8e9b1d344d5816313851d3661e89cf06360c844eb474b883a103c1e44745889e32ea350c43507920bd620a846684b71e7c1c987aa83db12442fc8acc836b026c520415d8bfa124c246815d1bae27a43d48dd5155105762fe8493096617e423e84db09221ea427f874503820d9c16d85eb0e9606d45ec81ed151a270c012887502ca1b040ae8ab483db07b43a6887502de315c35e89eb042e1a840f5825a83db26ac5558819003e05a43608a8502bb19840ae803d00d906d63d485f90bfa11f426d8493092213fc3a2874b03820d9c51d8dd5036a1d345428aab03da0bb417a8dd1002e287a0f6c2db0bd61af4350875703da042c51347578eae052c12d474d804a2dcc3a641b5951a2bd401282f50d8206d409d81ef021628a23a6c13b02c607ac567474b8922124c2fe8a9515b2058c0b78abb1baa273a3a2c4ff025e1d1427f874d07ee374c3a54ddb88760f225eccbd90666376654a816f15b11ea624884d70926136c23e85fd0bf21ea46ec4bd9939e26ac4e1832102c6275c1e189b88f5313fc27e812f07621ea46ed8aa1160e2cac0128bd905e9376e1cb879a96572a8459581eb15d100a60148bce9bb317e42fe8493091a12446eb89e9159b042c1e74aa995e22aa40b18acc9baf2aa40b78af09bab124424684d709b634dc1c4812f075d2dce5b982f4980f10dc60384669ba710ec6594dd1953e0c8454a4dcf855a18926e6c435169d372e1348cb0982f322c60b81229b93076412f8c8699a30a6c27f8cd119ad371e28d8d649ae33594234850f1ae118a615686289b8b0b5c31b4dc3896a0c526e0c29504aa2d4265fc2c9197d35d614a8d749b7f0a7c08e4d9b8cb209b211dc26104751fce14c87f2919f0acc6cd4187830e233a0c7c29d031d0136215804c98a30bfc06780148dc70a64628464f8c9e1b8a6dec2a50c3536ee151811e988703cc621493381aa169c4998be08fe70a8c3f94be184ce2f82628cc51023d0ef606583bc9b731114223873c8137003c004809a8d031a042304db7898611ea6dac23707d536ce0b98165158536c614c8bc29b5f107420783cc96a72d4c3914dad888a337a6d5c445057e2f0a3f9c2a70fe5033e1dc80ce918f04544634da98532047a558c29b19950ef61de8ab09b47123c249820c9a2f0afc3f04c6d8532345a425c83707fa212a24cc499193d2ac60ed8c6c8a5f11bc2974a8b857a0b8a100c2011b452a0613f8bf094f710ac21487ae84131bec1e5820907911f6e108820f055e05123eac7db0fa926f6068803a934b01644d0c02b00e51a06340812283fb00ac54341f583fa07d24cfc9a5137a26840b38173133d26f64d2817502d6267a4d0c9a102da29ea4d2c9a5137a058c0b7899e937b2ac40b289bc934b2a2c54081691349369e0888210819f076c0674da581da0fb26d1cb9904060f3a488c91105252d4e353846091972d4c13647e18536232c60747db84b209343ed47d58fc209443ea4da1852e0a6c3a94d438b2a350a5aec87916ba335a5a8c2bf16a232fa6b2c43d1ac913ce08a84f302512d9e21e8bc70c4d179e5b3861c89cf123427344f3817e0a4a0dec1bd0bcd08ce27981a4817f08cc05f4d61801635826cfc49318a9367622a863a8b0316042134d9b8a4616743124d9986b20eba6cbc2cd055a3154247848d0c4902fe05f8582844f0b041134d9596a214b26c9c5a7190d0b0e06f82c29b2304441ac4d8f82ce27626c6c2ad0171213e1b5884e9b1717041dd83ea9b1312fc5ee4d8782f60a74139469f8e2622da1c0c2b3070108960ea82b91a521a7c1124d578566164c3134b559aae2d526c0c43b071a36041c54d85810e0d92008c013002202ca6c1c5c71805360617b83ae9aff2fdc1e64d15857e34526bbc2951aed35f614c82e29af7167c5b04d5f96aa15540618d5e992f1a5464b4d79854e1c7c39286b38d0a1aca05cc43d017135de15f8d7584aa0b826b9c457180535c61bf8d6b887e35aa6b7c59f0c0913162f184c49adb15fc2f04d6b8a4216743114d69896a11ea6b3c59f0c1535962cf86229ac7009c0894d61801202ca4d9c2d11365357e2c38b4e992f1aac6654685854e1a12254c2bb09511c861dc83b703c106f60de8c9685870b0c2dd87210a592e3624a8b8c806300c40d7c493028d06b60d7826f0359250e1d189429abb347c20e8bca9ab7161c3024d5996aa2a346abc1ef0aa935562d1860a9aa715b405048c1858223026a8c4b30bd135160b98aec987300e461c46858d2a1c4c5aa81ed0aa9089e06f844b044e) (ReplayFast.packedGroup 6 0x35340f280b100b7058c4d5401980320c94194887b13bd00661908329139d000e02e84b3000600646108025860e0c9405e401980060174259801915fe0cac61080bc803312cc18f8c5e80070c7c00c8025000501061b0838a8007017418284b309c2000450f8bcf1582000c65081630081000e000843b0966147c0b18041035e21ec0014025863e006401280008083050c54f4025943e2f3c560816301622a7a00cc31f000200946478325003202c45504019991e0062012c31f00ba0c1425984e10bf2308421d85730216333a00cc163179e2b12001c38b083a1082000c05d0bfa12cc01280010006270c0a18ae3064a0572001c4b3067201d2000c5fd0002270c0a685fd004a00044e1814315c601741a784b30bd6138400c8057000500662f58a39095e12ac55a8af31852170c5034003956a12bc51c40018bfa016c5288041000227d400c800300d901d643d8ae8800717f402d8a5100ea2b8c1ec80410d7100062fe805b14a201d457183d9008200940cb8a1106121b1c36486cb0cd619cc330806d0002000c05480e1015e069c10b8c571569065e2fe8025015e2e9455a40af82ca02c454640758bfa0094034805b14a20d046068c8306ce010402e84b300ea2ba464880af032e27d45788a11003201dc036865d0cca02540c68d47151901d625985f90bfa009402d834100d23034641839100ea24fc4a0821d06f207bc1e2421d804a0d042fc85fd00d2016c60684b3190601d41e0843b127e25040f2823503df0f9418a41e580ba12cc1c58cb506c204de2e0847a80eb10ec5a7831480b700942fe805b15c60d041f4405b8bfa08dc55a80250bfa12cc02d86cb17d1016e334805b142221ec574807513ea05940f740b183321bea03ac01900ee059454686fb0736062c578836f0129016e02d8669024e0594546887b0df60e6c574818b03322bc44fa836f0032025403a80b0804b17f456c85f915ea00944e188190d82198400f813703ca2944020806c83df2a340f6c199120d07962fe81e515b217e457a80251386206435b8bd5026e07b45c4835483db0fa4571823717d22ad20f2c05d096615dc27085fd15b217e457a8025026e0d1457189c3008a206436086611386007c0364025826e17e42fe8ad915ea017425985eb004a05766108ae8804b057420184870da62dec1768c0506d60db40128af113ea0074546419d895e2f9a0aec3d30e2a2b8c1ec814d820a294209bc5fd15b212cc18f87c2817b2c1c1908b1880bb0174248849309b617f425980bd03da0f7c19983210e9a26ac2e78163187a275c032815e817b0ffc02e407b804a04ea02ec15d091a136c02e807b1aca20f203dc5fd09b6124c246805d00f6094c54685eb0bf217f423e84db0926135c2468491043a017403d80bd04a604dc24885fd0bf217ac57a8c6115b102f6129845b15ea2b645788a8d004a04d417986bb0d7a1bd4381858f08d6141c1b3839507622caa03dcbe11aca204202ec21d02ba1244246849309b611f42fe8be1106a01ec02e87bf049a201202ec5f90bfa136c249848d0922057410e8835053611f42d8825300ba2b6457a8af1151a0afc2c484fd09f20b7c43a86a90d6e2d0437485350c5d017603d821d096617e42fe84db09261234248815d106a11f41298ad915ea2bc4546858909fa13e443a86b717aa1ba402e8ab5029a02f41e986c280bb01744058c5714222b8c0dc8c2b15e502f60b284af13861c54571407b843a17e42fe84db0926135c246849102ba2f8441a85b10b9e172403d82d103ca1ea41298af515e2250454684fd09fe07bc42987f714521d2c21d838d079200bc0ca819d039e105405e892909e51ea62d885f90bfa11f426d8493091a124410e815d17c220d42e785c903ca0a6c15f825305be2b6457a8af1151a1aa42c484fd09f22d0443a862f0d6e14d4374407b8b92173c26d849302ba2f8441a85b100f607964098619101901ee26d85c9042e17e42fe8493091a12440ae821d106a0a6c30687a90d861f9412982bd089609b456c8af515e22a3435486ab09fa04dc0f28b4710ea09cc09181250d6e01ec06e8c728f530f3c06182bf0f511efe56c8af1151a13f427f80251a391ea614d8a828eaf251c59f46c38d86173c2e4885e8d87209c2e3882a8c330afc2248cf515610ffe2fe84db09221fba10ec49317c217e426b848d092205746b287a907fe202410e83cf018616c412688070b9e172440f88210892337c38f8695191508762fc84910e96135c26d83ff101e17f42468ad906560c841998af115d22b8c3e089c3043a205c21d838c87ff17e42fe84db0926135c246849102ba35943d487bf1072094c57a874b04a621043e286190eae2a3409b8c050d7a2e4441285b10bd61b0c1ff884f888a2d4c66f4825879e030c412844316ee2cfa412c5eb18c11f161298af08f7f17e42fe84db0926135c246849102ba213c3df85fd0926124426d884109661f0c26b815d049207ac41285cf0f89210656c81eb15291efe1e787bf049220942e7884102160f7a420c3cf0666042c3a647bf8e961efc56b884106420ccc21d8ca515be270410e838c909f17f426d849104a61fbe25987c315b11f162488493152a3744199871513551f0e19083331386317c57147c186e2270c5748ae3043a27d23dfcaef15ae0cac190833306e22b9c56f89c1043a)) (q (ReplayFast.packedGroup 6 0x35244b74005851201140818c9311b207f40f68c3903c600f4058839b115e25a401081a30de21bcc336865f0192001405d806d11da04144484103808a0a240fe81ed03de30e40f1803d12da120410e896b0206068c14841038512011401e81ed03de30e40f181fd12da120413e85710516083c26384a30de21c042c8857b12de12fc4aa8a3911da040c1ad8242843b12ec25e84b912aa085c253896e83fb0a2402281ed03de30e410e8931040625b42f985ed03f908762f885f703fb25bc2598966808b07b461c849f05be324c101804503fa2e64635862f05da0fd20fec1ed05be30e4101894103da0d2c2c7804583fa087462c804483fb087402281ed18720b7c1018039007a106414284110516107c1a681fd03ca2694039842100aa32ec11c84030252216c41480df0fad08760f68c39007200f420c8411083e08741a6848700e6108402a8cbb10b6258c1ec88f6843b01140f681ef12fe12dc622404583da30e416f820303de00f41f28885008a24d41ff84b3096e13ac49e821d0c950f960f68c3905be080c0f784a3007200f41a689a500e624b402a8a3911cd01160f68c3905be080c24f8885008a24b41f2846a808b0b7c0f68c390406221401e80450a0a192c49e450585be07b461c82030a0a07ba317c9410b1f17dc4bf42df83da0b7c24f82f30a6b104420f83cc8a0b1304235c16d12250b7e0f68c3904fa0a2c643428988d60b7c0f681ef0ae20a24260839b0a690a2628281ed187211ac263857117420a2416f83910832107c121839b06862cd41f585ef10d5153e1538cd28a6b247c0b589368a0b0f4c282828903da0d0c5114505851214141ec83d7020a23ca282c95f07b6041447544a78af630445f7859088d70a2416f81ed094e0d3c23544a78722163a1fac3f509c9121e0f68343134911ae1cd897285130b7c0f681ef0736225c2b88937051205a44b984b7123d0b7e29a839103da07bc24f803d0c2e185412180b1090e0b7c1a784b110ee226c1b7855d094d0b7e0f68391090e02c416f854f0a090b7e0f686fb038611ac1c8824303de0a14145857106b60b7c2608c3f11f50b7e1c881ed048611ac1ad8571187209f414582df1b26106414286130516107c08282390b870fb42f142df83da0e442438571016230e45d082df10d20dbc2e142df85be25fa235c1ed0722090c29a849f07ca0d0c440857108d6225229ac39103da07bc24f80690a6a090c058848709a60d6c2b883e50b860dbc3d345c39166229c0b588aa8a6b01a41c881ed03de090c2b885c30aba18bc1ad84bb0a6918be25884b7127605a449145c383da0e4424380b10a09163e12181ec8ae307b424f80390822107c322454f8ac225fa29ac5610aba25da282c8bb06de219a060c105018113ae49684b702d2245a253c867109a134c23d440391c605ac47342f3806a3232144c93702ea225a0f6c1ed083e10441e441ed992631fa01fc8570a72215201ec31f007e00f40f68b9905e507b60f68289006a03540d741ed85120c7c20184e503da0bb6211841105da1bec1c385710719100e01e803f07ea30e417943f58822107c25342ed8846104428f857707150a26144803d007e22541948958851300f401f833d064e223201ec03f005600f40d78c3905da0a244ac42ed807e00f461c802b035e0c84144894c807b00fc18f803d0806090e2438b98807b00fc01e82430a6a2562121c505007e015c48b816b048500f6193803c848700fc208841f05da2edc6a0403d8a0a014c02a8057007a00fc29a891d11e2090c0d384eb095e08640a886910ce6042c51f88da848723c448e82850832185c309828b083e163c2b7854f039e12e4132824312f60fd449a83dd04361e0a2c7c8f1123a2324142841902520a2c20f8977022208e41f687fa8a6b141402b8053063e0a3c14284930dca15dc0df83af0a0f04bc0e7450580560c7c039440388060cac1908954880725141928948807f0c7c20189a5007d13ae0888934890f108c208839b01620e2a201c33d07fe25fa184c6e90dfd0a461cd8968807f0ffc44a84c90806222424f83e5110207bc25d889b0832104430b84230522362444f84a3063e00e41ff8895066e224401f8309112e1bd4275869b0af622745da846b82d62212184c1ef0976226c5cc83670df6062c1ff8895007e225c184850488070cc41ff8333112a0c7c4d243ff89260db21f4c6170c2612ec2b7854c87cb185c30a8db687bf185430984c10bbd0ec630a861313590db630b86151ad10c2630b86110ab2156c44b819b19d50bce179888906522512179c32106662232176c32712590b7e2f785f712790a2619383311289087649680511225085e48c805112a907be30b8615093e11ea0f2c0571341065e24d8dcc82bb0e5427e804c829b05343e485030f55053628084ff0f5d050e2fc8bf8817b14e444540af854a13fc02640a9856210e4672407585120a0c11c401987ca32d2001c003003200dc01685fd096621ec18f898500b7016c19483391631016e4ef832513ad009661e816900b50066001800909660c7c00c8319004a2c641958afe80330174259831f16d5000e02e84b3063e138400180190aee01d44e7832b13bd01d619c8333160d006618f84b30006006403a83390966000443d8b19119a05a4562407580ba0c1421d84b30002275c46689b910f6) (q (ReplayFast.packedGroup 6 0x4d40c74839889e0c7241bc9a7106e2b1c0b289e0906f05cc0b389b4905710a4121462f8126254443c433599ce18bc593833513bd00960128ab5151a05944e1482982c62b2a413caed156a059c546465f8cbe304c542816d154d209622784ce904310d41d38466845b1bec116481f901636d2315c43f0c55205e05d80470c7d191e02380770c8d0bce24f82f280a7014c50d470b88ce04343854813887a167c6b285150a12189c300827709a22fc423d481180ba3552001c6050006182a384c43d091e123431145c38a62098c2e4853f0a86350c30242818502167c2e14225852a0892372c43b0e110e762b5839c8acf04545ab428986520a22176c43505d9139e2b384e68ccb10f4372448b85961992158c4351965040e158810280f7122c03d4143891e050a1c6c4930719203e28988d2901b13044844225848e0892404c29f16a9064e002819283eb00140fa480784ce364a402c4550bae18e231bc455055a0b3431b8bba8fff0b3467f47fd83be03945fa47fb857e153a161c1d505851fde21886e28aa7154c678475785321d5a3fac10d07951fbe21586c28fcb26bc0b389d28faf0a64218811c8f8b0a9c3e1c24d05c10f4613183d081fb0b4407e474d8b0e1d320d2c57503491f063558ab08f7f114426747a988a233ea320c2470536190430d47838e321964558474f8856303a3a6c0c31b991d1e21587e08e371aa466b4709874623e2381c6330aba1182380c24915191bfe2278435076a2d3c2fd83ee84db091c13646f58e261a5415086851ab11bce1d084668de31ffc38443d181e60f42372c59f169d1b5e22a8d82847309d411c42818b8a16fc6848d6484f31424140863b0816105c5be827909e90a0613a828116fa103c27a46d38b5631da365c79d072e1eda0a6c14d0e8e1d3c27e87528d930a244e2409d801e002404e46c788062e645f0420f83b2097c10746378c6e18e22ebc5d70ba211ea361c29b1235194e14c865304391b0634a87131abd1aee22a86348a9b1a543898c8b16b6186a294c451087218e431b863a873b0114258848d18420e72276c07100de00521cec4ed0962153460c82d7073a123429486bb0a56164c472452b8c4e102c1bf86388a5314a429581a106fe18e42058bec8d77067c15681d08d730acc6ab88cf16fa19ce288847a8c6f12e45df8b7c89d31724274462d80be0c5a2efc4ed097611ea2e1c0b91aca09dc13a8bb10c6e150c68445918b922eaa29ac29b151512f638f87230d2a1a24092847f991611fc20244ad889e31a2211c31908ea0d9220fc57317f9104622a85c70c690c26184859087630164631438d8056051a186c5871a2d096e32c82471a51046e20c8613083e0ec42e1410f8c2a1044308841f0b5e126c1e54109896e30a2028cd870d55013e21986e2807f00fc3fe4029805231fc12d8963023625fc0878491188e263c256802911ba001448786170c2a0f5c186804f0d9211ec33984b7124e059402888a3021223dc1108c30861b046c4bf802904b6258c0878411083e0ca419288a312e20f342ff81ec833b12cc2ef404f833a0c34493804f175a23da08dc4c70846096c4b1898f07ae0c9c20f841907d617bc42d86010b0e0e344c4861310be18b4308885d021e0014487802902ce05cc46e8927114634dc45d811b0fc20ba441b4423821e0014487816702e6249c5c988a2871b043c002890f071a249c2118b9302e6228a211c61704b6258c1c68927097a0c9c2638419083e263c1f583d70bde216c6a18600871b00140b3890e84b70014487838d12fe059c12d438d8052043c25a8b790a69096e5ca8926821f00144878941021e05bc451410f821e2504002890f051e108c13e8411051600a4633816311ba082c49381e91a6e015c46a88bb1532260c0d2838d04b6254a0c6c46f0bbd043e0028c67021e2504002890f031a058c493418d9a6e23540c6410f92e2043c1958952821f25c4087802d064a287c4b1410f866e25fa014c005121e043c4a0816f02c6228c0148926821f001448786170c2a104420f810f114605cc0b2897f124e12dc23d8b7909220f220c6c98312e20014487828f084609f4208838b117606941b7818d0fe91ade4a3811e8d3f0b346894287850e09e4105469b89ca12cc348c05d09c11a0612c826c8cdb0afc66b422985a203ac12f82288cd72824370466988a218d210ec29904390b4e169863a8cc30b2c330466584ba2e7a05ec2c70179198612e82288cbf304c0b28173159519760ba81711355192e26e86088c8b10b423045e78bce33ba317cd0319cd189615e8d7c8be30a6c45b45b78d3e1aaa125c2630495163e16c8cfe8ae30b4444c45058566147431244eb856632da253c25504d9092e0ec82d31971089e0ea824b0b6e089a243c29b19a9120621e83ca88d7094c136423b85a608ea201c5a711490ffe21c83f588a2119a1f2c44f07d50bb6227846685bf0ca419e833315f10a4622a842685130c8419389c8850b0cc44e94243888e0b04340421d857e0b8210bc2a70d2a1c4c60d840483fb115c6d241ef81161c6a0f6c3510aee13920d1c0770dad040e2d58dc881930f2c66383cc808b0d3c24886e4807b12fc6004005808a0a242b8893103da07bc01e800512ce0ffc25984b70191001602282890ae224c40f681ef007a00144b584bb097a12e4064c955042e) (ReplayFast.packedGroup 6 0x10f45be46c18786056407988848523184c1484481876a1202348c05500b232ea0b0c16107d903de5ca8caf047d004e009800d002203da2b3c5670b97172c348466b904e19ac0b5817115091ac643088fb138605b455a46ad95421ab40b8816315851ab65728167155d19ae4148aa68c8319441f5403f80b600fa2edc46f141911de239847709c108ae11583f08acf28841f8450d84f2175c23d85430d7503c66a180f0807b00f43c843b1872a02f210ac45701da0fba109c43d0da5080620688bc83fb0354691413f85720aec3ac40fd816e203a01ec45b03fa00f422d813101da07f41de8457076a035460183ed097e03f416a83ef179a002c004821509da314408983cf18fe07dc2b340fd88b604c40768457076a0fb460181fd07620354157813f0bb60f0c100850d04be03f2100c0ed08ae300c1da83ed097e250c65789b3179a044c6b6827f0402084a2edc13f08b604c40768457180616c4216893d0bb504fe22d813103fa04fc0e745db909e1ef22e8c9350f79155e2eb86ba8a470ed41f58063180500f621d83b5007a04c2286c4bf055e17846b6847903ba084c1e78557027a320c19f819b0af104fe1da87f101da21dc25f83bd055e228c28685d11ac2017c5f98beb114e04fc49b847a807b045422b892d076a035407687f11716312c01e887681e3171c30084dd01e10ec61da80d50806099c07687f110ee0ec408942dd857e0ae43ee41fd8f22116c0988523178a1ee43b883b5085a045422b82dd03fa1eea16ec2950b16190416e87f10f020afc2ed87bc8a471dc4291893b0e6a1ab435883810cca14743d380c30f6e19ac0f846b18f7a0af414a87bb1af218c42d8874f01b224c43608a368d5b0af414a8bc90dae1e0406c824712f1148e3b88949076a10b409085230d5a1ac43dd87810cfe0ae412387a70fee0dbc44341fd8c220acc21e842703fa1fc425f88bb177119fe07c867f1a45148e15980ed0a4525263c88951129a1dc4216894904da0f443c04949852a1aac34a8da912921c4c3dd86c1183610ec3d3494d88b6314c4a689518f720ff43ce494d8ee210b4358c735076a1ab43c0826d0d621a9c2c78461088a1ef24a4c3b5087a0acc2cf8665177a2d8465440f1876a11542e386d70d760fac0788c5c928f04dc6b94945887a13aa09bc5cb026d250e07684570fe222341f649418f2a0ff43c6451d8a3a3592112c14b044924fe17f8358822f045c66d4927924e025c00a493d8f6e0e543d3485d852a217249dc4470e691dae129824d0ed514662788d848a1b0b642868519100924de29f84f4926b1edc29c876087a3310c5ca83d08e9f0afc222829b1a7625e434182450e26356c3a74931881a31e2292c5250a2611ea493c927002923ee47d8860807f02dc01f8b2883f300140fc486b89aa136c23d43ef85aa21aa1ddc3bb07dd0f2661c8c7b0791148e6b98523177924b6686880e826f0ed46a181370602376a493cbeb1671148e2918511026d248e1b2847908ea178234fccc518ae1a7a210c3b50876108248fc2b301712476467837e9237250c372883d013621ea35bc2990d6d1ae6407847a8b8b233c35c8d5711ca17146e249198b7e2392339c5230ce5245e14a88b684b70a5412d4913853e047a487c05501fd242627b8b7484af0c0c1e7418f84ae063a483c301079d23ee0ba8d2a81eb060407a48f9886e0e841fa48f386a612fc47f46858dc21b9c3428d9a89e7022c6c041e1969213cc00881e091db0e440f748eb85420572444c8890c35020604082928e0304d43804529856614a2473c267131522de15f867d09491f8e1538daa8e07011c052c0a5045b1a5438982a70866322c08f88b70176008463e421f8592183c5a38b41043e1a8a0a0c141195a08b2338c703156103862c5804716be255c38b80bb018e0b9c07084050fc619c2330c6830e3e16e469d85b101b21982471c2fb1a0d237617f8d0691a712fc46948db8cea1b7c38884051836118246cc45504ea09ec31d8d0d100903ee22a83b5087a18443118b7d0b5209d413d880501f618ea46ac43d178e188a469c31d1712017c17748cb84ce100c5f085a7093e1814658837f0d8e14fc40786fa9193204c28a8509026f172c09b48bb89de2df213cc53f04f122ce1da845907dd22be2248d1482530f6c57e40f788ae03dc09448ab8306060465546f985ee1be22a8c5d7100a1aec16b84bb0aa1229e177887700be021c49480b2914b150c20848a385b22f323a6c36108f51556389869519161d342aa489f81360c5a44ec44f1805226e5c7801506060f2a44cc3db0b71224618a831708de0024182470d860a0ac2350c43508ce10542cf8d650d421c341e6488d897e0852445c28304f614a23a5cb5f04aa232a37bc2ff1a1507be17b86f70b0e24343a584f703de2f2a444c5870c3a13dc48646f3886e1bca442c5db07e12206355862490f70d8c5c7487788ae32ea1d8c4bf076121d64d98b5890d724a4094486195da279c0b48aca8def10ec4ab855501861c5c61986f690bf143c23d46f989ba0e8c1ae45658aca1be467746d188561b442da485d85762f0a42dc2971b5521661ed83d7149506be01a81ae90ab05fc0df485384fe2d8a381c6b10d4e1aa45a082bf088a10ac38187ee909b292c1eb8a4e83db12cc610805d03d9210601c8bb4907b1b9420e8d1e831f))))) (q (q (q (ReplayFast.packedGroup 6 0x2822a6ca6907b22c620d1ca1115c627d40d18af28a571ac462d80248a170a8c216811c89ff1a5421684051b761d4a031c0630c0d035e1da80d688ff11cc23785e885831ecc07ec2c10dba00f407e442186ce053434a871310f234f43a942c185821e9a209c04702450b0621081fd12a10a96268850a82c32e140b0423b807a1e5c35f874284271d2466887ba83c313fc152854c83971fe40d6c1e101ea06b40e587290ed2104c49982a909e2084c11d86608427313c3ac420d83b2201a0e5c1ad03c203d40e581c709e2083422182130fa60a9c3b1875902ba0b0406f83f70ebe305c470875c842707840e582670426200a0e5c1cb03c1104e6c687668397232c0e542138b4233842958413119e102c13f85110b0a0dfc30184b10c690786400821303c21cfc35f83f907fa1ecc3af81fd0eb9011e023847f0239078636e8802835b03d45d3414f829e06b20c1c613022a23bc0c181e08c0f234c22e88e88b770fe442245a7880a34f404589088af7212c1fc83f7107503d609580f50f2115c609380ce8ab30e8c0f74309853210b403686c306de2f0a0c0c181167103d63b080f50ee1084e1fc84f081eb0c2407a82128a7b00f43d9853b87f21ee2109c7b90426282a118c7cd0ea208c43d6430981ea1eec15d853b061213c229dc7bb0f720fe43d982bb0e8e1fbc2c3875701860ed462580b48613110c14d842d05c61d1c5e186ab0b0e0fe41fb87a1042e22a43d640f581ea1b743b840f581ea156418440f581ea1d8227dc2af057112161578267022a0b440ec8571168a2d242e640f58ee203d4184c2db039d0ae613385a7100e3724305860503ba354207ac30904ce10b431c848501ea0a6c15784f108860aec2d38dc90f160ae43558bc3042e0fdc1c887b103de1e9207ac42d0576099c27887e10c320fdc2c385b10b7603d4303877c890b13c415d87d10532121433e8dac890b16c42dd85710f110c263b887b704ce187c2168da1057617ac17186a9168213ec3a987550fc21fbc22286331b5a121429e853b061113ee3dd82bb0fde13ec21687e1090a368417185eb0f7a1aa45a082bb088a18cc6d6853d061315ec184463984ce187e50183768ba725945c342238bb2174c285856a83ab10ec44d414b83aa052c46080df0445164e15e86d50d521aac5a381250e06048a2bec2bd0b2515ae1c48ba306021d32286c00d001203fa282c1b91911140e15a8292899315ac0504169899205a40b58175136905a6563816913c1132657589bf02da2aca245c9d9064e2742236c037060910c60868d7f0fe909ce2f18d6d097e21da11cc2770471077e0ef80cd1981097613c8469014212e446a421f84ba07646d184df192a12cc245417782ee11a20f9c38907160c0c1b1801483af15242a58b6682f317b40f941778a1e148446b4139802a2e3c281409184f20ecc28688050bae1664540408d857e3652036c4310d6d001e14c844d057e183c1718c970d521aac35785050fae2d1c5a08693011a024469d812519de16e405d8047102e14f429d81a903561934003865b04e6087c2be846d03ae04e4129817902ee132403645e7889a0a6421882bf043a1b8c20886530d52024405d8b470c8e0492065c0cb01a200522e2c2d70b8a102c67b86390a9224721d9c3b50765164e2198cd08b0b103428886730c3e24742c2413d827a00522c5c25916a1153629c85e68a8f10d41e6454585761f0a254c2a70a9904d609a89f0848f34245be40518576091c0ea8051095114162188da889d70b7c36443c39a760f0c69a447f817611fa12ac58b04aa329a130c5c70cd1092e06c889c847709842a3422784f213ac28288cf123a102c2a2420d8a6208ec495824a83f3089c3c040f5855e0454168826103b2336469f820d16922d140fc85cd01e915162c986350a8611ea295c2af0b42104c46785110a5514260c2869081eb03d42a2450190f21d0a204cd651026145428485cc81c32d7c3888b471a76038469a43b3887a344407d41918a02064214bc3b3081109be14b82950e81064614b8b5d04de0642348c2cf17c903f607e87ba8b970a9c21488da87d7115467d4117822e00520c8c879012606421c9c3930f3905860b083ea8acf21e43a4453f81261d52281c43d0ded08162e584e483f308140fc42dd857a0b72278c03d0f65104615e897885730ae43e240f18822229429f80f0878702ec32342318576140c3f741958576335a0acc8c91ac9047e3d587b10a721d7a07ec6bf0e9102d63d385030e91022614f87ec807f1fcc08f403d807a070401e81c7007a0aac22d8089007e20a405a8159078603cc65d83f1082e106420d84c10baa08c429281951b0102d601e82e9016a348c07c810b1926009205ac45b09ca1b2c1d78b27158a05ac574403f811200f413480fd104e04dc30286090b2a168c435803f020a159a044c03d02560aac30987ff08aa0b34360863b016a1b5c238818309e23154174869f0cd61a4401581991a66051c044891090c30a9c0ae403f88b61b2c1d784e1096a00fa1d8c4290761213e1cb80bc905324f442740fd81fa209e414893d104d213e41384290f4d20a66c68a7a904f1d843de80bd0f6d1fde3e4873b19e21f421cac7cb072a1ec23eec53f0fb91a7e5e4869f0d62367c01247f18cba279a3eec2cd10091d3e174866a8daf02dc6a58cfc8da7) (ReplayFast.packedGroup 6 0x56420e8581040e054c49f880c81a702d46b8842d088611843738659038a034c0ebc0f50f22074e25381fc81a702d447482ef015a02ac5c780d2838b02d44748d71085a110c075810101a616ec0bdc03b04de04fc5e141598876109c1b181d481a7152c2a481d7178e09dc1e78bf10602239205ac12b038a05ec3d980d3085a00ec044845701da300c2d887bd0f761e446d6871f0e2602d430e40d382f61ecc0ac80d2838b04ac0e2413983a604e41da845701da0fb44a1805f016607ec07c836300fe2e346c041c582f61ecc0e980f508ae03b460185b1038a1ef422281cd03f6330c4d982b704e618c407c87251282096c3c041fb83a60ed422b80ed07da10ec4a1805f01660bdc1d1890a83a70ed422b80ed07da0b545e6894300be02ac1014139876a115c07683ed180612fc08a861117360d845e380f91bb6250c11a8cc304ea18aa069c45701da300c1da83ed022a184421e8c2d01a626cc0ef894300be021c09c40d388ae03b460183b5087a09cc1e680d3019a0fbc0e4415981da115c0ac866501a603341f781cc838b1ecc21d811508ae03b41da83ed1806251c30b8361185905ee3a487bd02f607143d3853b0d7e21e433a8b410a5a1eec204878082f71d240e2812b0f7a086c10481fb02f608243dc8dc10f2105ee07581df05a208241c8812b085a10ec131821f042a07bc11d8791053a183c15f8d791b5a1c6c2d8823d03a61a8c0bd83f70eb908ee1f7841509521aac235823a843f034c1818d63153908566e387ba83f707ec10a87871b821dea0fdc3911b8e087c0f7878103f608ee1fb878c843f1e5c0fd878884371ef4095842d10b61e42109c53f0f61071629d844302561ef43db8791085a0afc3ab82131b62030c2cf81c4842b0fe43e781fb0f29082601d8770840f0fe41fb87a084072e3c68f41ff94ce0f6458b41fd8eca065615d81951aea1d420fdc52d0cae09b20fbc7770ee61b643a041b18e1e13d201dc9330362078c01d82c101ea07d20d8c42d03c600ec16083f707f21b740d680d503ee06c416041f7858a110c15187cd0f42076c30e86bf0db213dc3d6883d0f8d07d61fc873883b71c4438b8b4705ce048c023cb47008e04920e2c93d11261b2a01dc933007506c61fc8750834f24f432241a391821eca0b7c7ff0261018616e82e28077018401d80d51a7216ac24c8da681ff34ec3238d3480771eec06a80ff03461ecc0d882651272161c0b7803b0e92069c223842d1b7a1c4438b8b410d4e11843dc83910d7e076c0f781c50d95076e3bf893d0b6a0fac3de41b1928208ec691878e834f1cec39c86bf07fa1ccc0fe873083471d2421680ff00760fdc1fc87cd0e721e543d086bf02de1eb43c381ef01be0e44121416f84ca0aa403081d91a6103fe16d81a680c3018413281a680c3035422d81a3036200ec382811300c20ed449c85ad01fe0094358820909be289420584b518d103fe1da881f192a102c104816e80c314344a5852b03b6018407f416f82de1fc44e1416f82de3514546416f82de197455341b188b600ec38281a70346035410f81d9141e044c00280f30f661ac411b81b1189a26341eb89608197076407780cb0367046428441a788b600ec09841a38076116c5ce415f8b2e16120abc39301af0fe43d640d18912074201dc12b03a2122401d80d11266076412f810b01d62fd40aa822901ae08440158c9f042a30da06bc1d904be03ac5fa8155045215fc632887481a300ec12f80eb01aa044a01dc93301ae03440838111021a055c01d8987079e057c1f7841508160f320afc45b00120bfc1d4831700b7016c3ce403b813e0b545e6821502be00ec1da82ff1285057e16a8115036607d20abc0d1021a0444083824501ae0b5408a81f7040607fc60a815f130e16b42cd857107de11ec20a840b08321fd41498305030a00540ab831300cd057e2c3812b0dba027c22d842d001200ec0af87b30bc60bfc1d483170b42016c3de87910726214415f848682bf115c1398c0281a3034406a893881a3035406b80d1042a1b743d984eb05aa068c1fc83f70b5a166c2b881450a820a1c0df815f18520424297857882bf202c08987a106b603a4269815e8347035c068821508b61ecc27585e3013e0b540d383a9063e261c2d6859b0ae205142a08287037e202c2bb81a3020a13b463883ee8347068c32e8b3307ae2c7a068c5870dba04ac06b82d501a2086c3d985e309d607ec1fc83f7040e0414038845f0b41081e00488dd0f4107ee068845b013e04541d4807105fe31fc4de820703f615dc0d886b0843703b45e685a5076a250a06bc93301ad08561de821481af035c4c380d50db6312c1e784150df60fbc0838bde81af161c36e812b04360e444c380d501ae180c22fc7b307f20fdc22f857b10ca345c431460385ee347c6ae84150136341c082807107dd086e095811501ae1ecc2f1821b020e04440fb820303fe16840e883a3005206c42bb865e843704ac36e80d70f6603540e8821b07f20fdc301421b8bc60e8c41e821b0b4215cc40589008c0710b42bd88630fc6219206bc98701ae08522d2c07102251406280878e89d7178c22d893d075a2cb410d8c4d07ae2c6210dc5e3165a2b14574821b09d5168653483db165913ae1fc883085bf0e5c3d14289872e1182142c4eb05be0a2414245718ae224a22c2c5a511ca)) (q (ReplayFast.packedGroup 6 0x1e3a0a4c3f9023105060088ba6827300f404041358d0a1182092c44308560492093c53d0101049623088ed040d0476040803d0b761eca008c08103820042076c44307f22cec230401180223634076411989e20202076c0ed023a004408c845b127a0eb46cb8b2709961ee208ec1190f6d03b60088381010103a622c8182802304ac04080110f7500c61c8893d03de1b2a008c03d0f6604643db8735054e110c0ae842b055604643d383f707f21e743dc82f704d2004420184610ee21b8407486f501da00c42c84119838e020207fc3db132228f40b68a3480df1be4372883d00de21ea07cc2630b9a1822076c5c904e214c42c88605183212c407682331a8503b62058415187206bc1e540e98ec203a43c040d186ee135c3c680d105fa3642074c249058a052a072c2fd11fd038e469846881c303945b640d7968e2d042e98125035233ba069c2af100d033614f86e10d661b9a065c29517ad018e03181d4816b097c06540b39b8e1a82057c4350e15000e0c58002811f025c0c0408b83c606b2044c1ef05ee0e4423086e10d2a1c4c04440818e92000e05980d3088e022c05780b50102000c01d80cd01ae1ecc1da808f059a0fac5e484551b3a05843ee84d902821d3a047c7bd011e1afc3dd408f8ede023c3d740d787f203363e686bf0f5902d6151842d127a11840a686e10e26108430e87ae815f034c04580af0166020421e8cf30f720fe400182ad0c4e166468484d3013e1ecc31b87bd0f4e159c049867514022d042f785b8815f022c069842d088e24f423086e10d2a21e43d3408b854610b401d8003010202cc05786291236145c05a80c3023a19e434e867b0d2e03341d181ef10e20fe43d983b501f2161c5fc8ba903aa0d8c5e5808b031e207205ac8931a3e0edc2d740af816a020400180af10de1f2433f8a0a815f02d400180d3088e1eec00880ae816b034c151842d000602cc01d80b501ae1ef41fc87710f66348c061811d0cea19e45a0869d02f216e206bc43b0c6e282a05ac7b90103000c0698447016609a421680811b96192c2c385b1016a1afc6de87110e2e2d1c5a082e70d4e16e46dd8461072207bc10985c30ffe068c3bf40b5816636343dd40898b4e12a2040c0d3000602cc6c687bb088e004405787b680230e440f7893c80071e7400183fd0f71000e059801101a610b4134803b0006161c6de83f70f661ffc22382a302820f4404082c9016a076a040c7790e021e2a008c7bb01020044059803b055a18a421e8ce9013e0ff43ba82e50269020601d80b31b1a1ddc13481410e021e241fb83d10f650046008808107fa1f32040c0b3087a020431b82070f65020606983fd085a1f1c3e7884f088e10b43e380890f9d00460598d8d01ae034c21684470f920b7c23086df168200443e887f70101035e3ff83f70f65034e0088734816b1c043c040ab87b621fa042c39101560212059c011174d02b614b84a8815707bc423408f8da20382044c081051102161cb883481031b7c5a38d3b0dc21a54216850b1b76023c05d8b4701fd018e08c815880bf2d1c5a088991a7500fe15f87ea8027022c48940118256022405a82d908b2184c08a803b0022228c0768bc9076a0fb40098d611166017c453858301660a44042843d0a0500460448081016a00ec3d980ab056a00fc49e879100c6004406b83f904621d92031c081007e24f41c880b50f66116c5b882ef020e018c06881571aa60d6a01fc081016a1ecc055803b056a022407a80ad01a6004401f80d782ee11a2069c0b50f6602b404080ab011203d4177810701a200fe221842d08c21b9c32c86e10d2a035c28081951a4e00fa068c14908d102b604481cc8157022404080b508b2184c08a843d015624f413c825d014211a464e86210a2a150c2c085191b5e040417740ab813e0734140825d014215a44fe83f905c9022606880b4810304ac05a803b08b602042c781391145020605a82d90c26045401d80d3056a02241c88127015a038c04082ef002235840bb80aa810300ec05a82d908b2184c0758107029234942648080815702ac5fd822281c700ec05a80d30112049c24480ad87221b2c17b88f30142050c273890c810310ec08a80eb01d2038c0ac81f30e420202044c42d0f66110c0938089015905ee5ba8b8a82ef0b6430981150b8606f4050414990220dda056c0f5016a118437386590f2205ec2e481d2815734942c18188811302d409388d301a61ecc244803b056a02242168443016a0b6422c861308b605dc17780ab015a2e3c23086e10dce1a5438984ff0cb2022c08e8149075e0bdc4498d1f16ea050c1dc84ed1241052601d81f7016a0bbc05680ab171e116454e814906062a841f7880903d2077c3cb8d290f1105de21d811501d2038c05f8159182a0a4c20e8185171e2a6c18183cf0286346c6c08385004e3662093c4690169034e05a82d908b2116c6b8818701a60e4436582f708d2234c479835516e201c45fd8bdb0a420e22069c0b51ae210b43d984430076034c09384610dce19640bb81d6830f146c12e417785de116405680ab171e07140ef81770bb20fbc0c38bc704ad0716221842d08c21b9c32c87910ee209b43c04127816a1ecc06988d31ae210b422180eb1a4a240c09380f508c21b9c32c83f903fa1e52093c0e301d235c421d82d908b2184c08a8127020a) (q (ReplayFast.packedGroup 6 0x17cc2f68b32828311341648b47168234ec3188cbf01b216c444e87b2827b0b3c014813992ba02d2023c29b057e0b84354844d08221aac34a843304aa011a059c40d05e902be00980af016615d46b240af80260e9c26e8d670b3e02ba09ac9b707b6264a098c57d01bb112c15e829b16960b8c35486ab168e1a54091840501ba01dc116412b832e0c12093c49b18020efc1b08304824b11cc0c6411f8e1a00de15880371b990476290885e8233154c2f3410382062af40b28a96820705cc0b68a7e81fb2a846d98d8f136103ee07d8339066e0c944e9406780ce249a071c29b01c503ee245833d06522c4207acd0d0aa103be42c8ae081db0f5c1ec8a6c81d709d45d740e98c0a1a6c30540e38b6e14d206dc28d1155035e2aa86aa81a70c5465a84bb0cd102b6219860d0d5202b435540d18896104a019c0331891033e1f18923084d03361d0808481972b0452483dd15a1031e1458005041503162fb800281870cc435a8677014d02f61da84390c22113c44580fb0766109c27788d90bae2d9c33484bb18d1000e00188828157000c1cc40a780061002052c003073d0286001840681170b2422685550e3e1a0c2dc81230b62092a044c0890116059c52683d915b9023e47883d912b1022e55683d9148902263378a88809f0afc02740858872119a040c6150c2e11ea03cc4db09ba00f4283406f8ace1e9a01ec03d009b0b5c64d403d923233e201dc4330536183463686e3194e153c35486ab0b12163427c84fd0d321a5464580c5018e079c3518079012a198c31f817d0dd2029c29b814e8027000c3da4011918a11ea001c0110532028415f8119000619f42964003802600ec001817f007a013416a806f0f010046009803b000600f408c81c1055e00441fc82b90f2901be1578485118e03ac12f822907be3202026c0130076000c0e08ba680271dc4009804d00de04641fb80810006070404080030f76022433881c3010a1e7a044c0850f1901be04080030382020400181c3002601343dd8119088601bc15f80cd034d01be0a68792809b01bc026811907ee004442b8085887610b408c8443011101be009806e809b004c08c844300de020402680ca80df00443e84013802601bc48f808080df04641fc80810142000c08e838103860afc2168445167636c2026c1c30005004e00181c10101000e3b080130f22000c07a80a1058e111404084f1085a013403780cd07ee11841c881ef0f3901be00180f50142013404084f11b82111414a88b7010a147c1fb87b91b8e01bc3d1404d885a02041638445009a118449e808b0a3a1eec18487a6811702042788dc10f7102163e48d7b0f8d013614a82c71781004e09580038006020422d81c70261000e00180110e7a36e439b87290762129439987230d4e004c395803b05822f8c39d812507ee100c17b8730802704640088db900061cdc394873d094a1c7c38983b10e66004c39d842b054202f41c8839711121cc2009c00300221cdc394873d07621ccc0408d7b03e9000e0098003058200ec00887cb189e1e140ec80d30109004e001808b058a078c07e82c10076111c06a8013189e0ec425285390e462d0c34486a701b2037406d8d35019e028c05280ab011e10b405e83f9072e0134132811309da12f43d1404d8076062c1578011057201343ca40ab807602941578a7b0efe083407640a582062f8c3bf401381aa0b04223801100261f4405283f907ee1f3c46f87a4814b004443087b0802700ec008810317c61e2c3d8839501be20aa001c7610ee20464050800300261eec3db842b088e129429c81e10149004e3db842d088e1294391853916861c7c34a860f017a0e441ea864906be020421f852700260e2a050c0110f79000e22380c30006072c3b188eb0ebd000e22380c3019604e43d98011000602843d5811f094a02965a1871f0156037405240a182721ecc06182c507f203440508269088e032c627860d07621dcc3c282a10596035c2e540cb80221ec43bc88eb0f95028609c87b30856111c05080e301961dc2061c1390f66111c00880c30ed21d8c3af81f100be1b7a061c149018603440748d8d014103a6223801101d21ec43b789170f5503a609c87b3088e10a407183b10ee6032e02f86a90195038e0088779072a2172068c0110f9e1f1c1d887ac818700443e887c907621eba050c0110f321e4c3c783b10eb500c615986d28023184c018801100760b5c4ae80b5007a05fc1578141022a116448280a104ce057c4ad892907de040447388e50a0a06fa050c4690142240c1f940b5855e097c0d980b503b2283c077813c802300443b8408587f21f1a026c4470b260fe43e64031802203d40a040118282049c040803d00620ddc613848908d2038c14f8011009a0204278842b09ae110c0f1813f0ed6033437182e1194e221c23083f706de1aac2c383910c161a540888dbf17a6030c483879a809b16c40408127044e1d9c11287888023004404084f1024e00f407183f701a100c60a0804d085a02042788443010a00c409a408583c6049c04080e90f75013600880810282049c0f180e902b20a7c2168843010213c4221845b029610ec042804d02ae11820a5c08109e2110c0a541598022078c0938081108e03a616c8c270566171423485bf01d1055e37084f70d2a12a4489841d09e505363cb814b91d6) (ReplayFast.packedGroup 6 0x1394088812d00aa076c3d98ae1047e298c0e882190316247c41788230fb2037441942d589662c5c0cb818913ba2c1450d826b0f6601540fd414d896615dc059814d0f661344168c1a30f710b3612c824d10610b2e08280ee858f00f427241ab958e28640d58b2e836311ec2a081b0858b09bc082822b053907ae0f5881a845700b402c834300e508162728205015608aa0a8c6430d1e0542160c247055b103c118426f821609ba155c2ad02ee0aaa156c2ad031e060457c42ad855a2c0215ac2b5031206b458f400f8016003c03942bf857e06240d68a2e857f28b40ca8a2a85770ad40c48a3100062c7a15acaff032a2c2a158c9f50bee2802156c18916210aae0ca81ad15ed0aa616b81cc804300841e1426f876a0a5a086c10d04dd0a9e10182308547076c0e842a1848e0efa0fac2a1031e07d2150cad503122b6a14fc29f02ee065458a429f9636063c592407f86e2219a009c07f002504860908012809b0134009429d8e8a004a0a5c14b00250326064801283a7074c0094127824e004a14bcc75002507860f0801282bf057c00940f581ea004a0a0c14100250a56412801285272e0400942918a8e004a147cccd00250a363798012816702cc009412b8256004a08fc11f0025034e0698012817b02f400940cd819a004a03cc079002502160428012807b00f4009408b8116004a145c52900250a2647c8012850f222c00942858cd2004a140c3f5002509e644e801284ef2084009427599f2004a139c7a9002509c63df801284df1bfc009426d89d2004a135c4ad00250996158801284c30ffc009425d9b9a004a12dcc070025095e267801284ab3374009424f97fe004a125cb830025091e2278012848710d4009423d88a2004a11dc453002504b60968012846b0e9400942338742004a118c467002508b623280128453118c00942138872004a101c437002507d60c08ad2829f004c21a83c8829b0f9400940f780b21172079c359029d035e044817102c6291a055c05d091e1812043c0ab037901fe043807f170500de009812f01ae0f44079889d0e8a00dc15885dd172a053418c8075001e03dc1b9802903c103de1588dcd006e113c01480f6836707d40c381b3161504be1768012823b069c0c78181138903de18282030789035e00983d101e6113c07b843505da300c65d812f0baa17744468b950632003c004814d0226035411c80d70b5e11c403a8029023a30b41d28364823b2f245b4811d17ea073a08ec853039d035e5be80d7023a0eaa0a6c3b5089e03cc601843504be10c4086814d019103de079811101ee1d120e3ca6507b62c8a090c1c71aed037e02887a902422e7206bc439048d01460ed87910026114402885330c7609d41d287a701be33243dd876100261144028853305a61e0414d801308a218ec15b80d681bf076c3c8876101be1d2432787ba81bf004c21c8b7d09ee18bc3a4405180261144028856f05a5014600983a503b61e9c06f809f045215bc45a87610f221e043a4864f00a218bc3dd82130ee1037e3b0801319920b143dd87910f020a9c06bc0d70f66112c06f40d781e21ee412780d68453024c3a4422795da2b640c68ae2844b112415f867d19bd07660ec8181031e2bea026c4b109ca138464c805d009907de0fb819703662bfa111c223138e065c57b4223836606244e8421f985a32d2026c669009a24ba10dc46d078a11bc101800f0631085634d80e681cb11bc26d80e483af148418081d70b521c24250421389ee2dfa106ccb518de328c38e4209947a26640b28a46840f31bc65a863c840711c4180836483ff07fc58381a7139d07fe0c081b313bd07be0f7819713ae061c58f41fd874e004a008cce3002107ee0ff83db07ae2972093c60b169e049c15841f7939e06244eb41f593ce06b44e741f38bf609aa0f8c1f1142606b450b41f18312065450a41ef93ce06544eb41e783ce27ec0c489f883cf06540d689f683c7275c1eb89ec83c3113c5cd41df805a0c142378c5e8143206433b80a081571b3405541c782821aa2077c84d07b203ba0bcc1c702f1076e097801282730b3c09c41d99626062458140df81be25d42a241d78a42127431141d585a6240a0e9c02d019310d406441cb952e062454840f5889e03d465d41c787b20f5c53a41c59646062458740ab863e02aa053c31f014d029618f80a483830c7c17840a1863e02820dec31f061506ce199879c835f13343ce41ad86621e72035c06b0f3906a6196879c834f0ce43ce41a387f61e720cbc3290f390656193879c831f0c943ce418d86461e720c4c3210f39061e19e879c82ef0cdc3ce40ed81da05da06dc28f01b5034e07880d2818f09f406340a98152004a0c2c4330951060e00488e282df288c6e18158824f124423640f5886a113c44e83b51b9a12fc1e583190012049a078c16f19fe0a0c680826108aa171c0788435095a0ed449780f483030cac3ce416f8b1e05ba073cc03076a1902031c3b50a46300c073806282fb17041dd4179964229841f88b6482ef297c1ed8b1c82c30f841f3823482bf130c032883882bb0ed461d842682b30cd41ae879c82af00145cc8373173503ee1ad80fb0f39053e142879c829b113c1da82ed0d8a12020a5c51f074a301a068c2e30d5210cc3a586ab0d2a2d1c0688b4a81af035c636414982922cc42f78b368293)))) (q (q (ReplayFast.packedGroup 6 0xb45cc830509360494082810b02220524378817904220242063c12d018e00cc008856f047a0b4c0ed80df03de04443ea8226818f004411e81ef006608d401b802d060a15bc0ea8284806700dc01980c70c1232d40f740c78066031c0d940c982a2061c10440c784c6099c1348033006e00443d98235173222440638601019e0c14237847f04e6056c06440cf8c022e640048c1d0193032408181aa819306541ec8197020e2662063c89103e6126c182812d0a1a03b40ca80ed05ba061c1ed89968067044400882350c1600cc0168cc6806700dc51185eb02160aea008c0370066031c01d811100220aac1208608802300cc063803b006e1c5408e84d7020a076c3d9856d002211e413581b10a9900462b984d709a2004420b8250818f00dc0638dc300b5031e01980370f6603ec0ac831b196a31bc4488ca30c0218242bc851f10da03f404ec1a705b205dc1ed8998806700dc0198111013a0c6c6e1815918de22442bc851f0df6197a04ec0330222016a019c1db0065024e07d810501da05dc0fd4033806e031c0b780c701ba042c1558033096e024a019c0c701ba041404e80370f6600cc0c081288067027401980c7055606fc06e810b020a07d401b87b30966138c246817f041d031e064809d018e05dc0c78b1e818f031c064c03706363094115899f187203546518112813b02740648c25045600dc18d83171946002408980d50782053c35640c9813a031c01b87b301f604142a640c7829a308a04ec0370f6605bc15580dd020a042c0fd84b3012730d4271403380661ee401b81a30f6502460f580ee80a308540ce403380a200cc04881b500b500ce04e8a4101ba00cc07d409180a2052c01d805a80a300dc028889f0a3e31bc6e1857880a3027418b4037848e095c0ed80c9025e04b43d38749006e09cc04880510e521cec327872e806f085c01480c90e921e9c04982170192027c1da80c70286043401b82470392088460180e7020e0ac2063c10d025a04bc0648739013e0b942b780df0392031c08740c9848604bc1da8143042e2e640868037048e036c0648291023e040423783ed1806046c18c82e1013a09ec0d240c9848e0ed412180db025e2e641e3849b019231ac00581a504f609f446c82a102ba033c07a40c78286085c1e383b5021a00dc12381ff0442046c08380c683ff0ed410b8143078e0324004800b048e300c63481070846031c45c83be821f050c10b83c7076a043401b8247021e07fc1108c6911720a82110c3c70192002c6b68475097e12cc1b283bf115a065445841ff828604340488bf70d7507260ed83b5042e043401b82470522047c080847308de300c2f082730391050e10b8143058a06ca0a1c577042e0b140ff41278ed61dec124876c821b085c08682c503b6049c32882471b16135c1108250824f041c3048b8903dd0436162810d0226091c0578295042e090c3638c03024e0f1c0a181b284a313442bb82ad002108862ba812e843f0b343ca82510ef5085e0fe812e83631ef40d88213825a1cd20d8c1db0f4e017c3c880470f7202bc3dd82171101011e3c881b10f76096402341b18f4e1e44164894516ba1d2202fc391036204b413087bd0e6a0e440d881db0f22084c05d87b30c4a017c35441b183b606c210dc1db0f2106c63c8812d01c71e9c3db873501c61eea01dc1db0222042c0d8803b04ae105c05983010522165410d860909a20a94008421b852a1ecc10182810b621e443de80af0c321eea01dc1b1058a1ecc3db8203025a0a043de87350f2211241648299189e22dc3c0876103a2062c1c0813d0f761dc4129803a842b0edc2bf8290836300b462483050b46044430541ab8fca268a0d4ca69035229ba0b4c4b1172d05464ca81ad133104ce0ac8233036504ae12382148177091c118406b83a221540e740118ada06c400881c88087087c0998b95043604ac563804300d620dc0b4884105e602c412e8a3313fe0c54651862d18de32d42518a6b143206ac59a8221017601dc0a8412b843604ac10f82e705bd086e10f8b09096a04cc5ca8ab90256086c11a84e109260594549405d848e05f41b08d0500ba11ea10dc21b026504ae10f82e7130204ac586421b834e2c0a095c891048e086c095800b00120c64211846f077e047a173c973129e12441b64133843e272c4f08491096a0b9c099830485cf225c16fc9811b8607841b9812e843f061c10f89ca8543126c182800b0012224421182a0843f05dc4ed889713020b7c59a80198032087c170c4bf196a086c18c80090255087e1018373043d0b7e0bb89db098e26045ca82df048e055c41b42df8f66328c1ed899a85bb0b744ea819513c90b760cb818716390b660bb81a713c90b5602e84e484d70dfc142424d8c220efc311412982520f5c1ec8a58825304a452941d9858a288a0bfc1d906d60dbc0bf89f6841f20fc126825904a620b44348815047e08e42fc820e801f003c0968b4c8447096c0ed841e837f080c1c38417046105fe0c783d914a9047612b814b082e06d414940dd823a088a02ac0550a1a01ca029c2d9029a0b5406e8c8f096212cc272828503b6074413584fb123e30e4029837b0bb5014e0e881cf02fe12c425984b701d606fc02989ec85b312cc0e242d58966065c59140dd829a0b5425b84b30302063c0d38abf15fa2754016807304d6) (ReplayFast.packedGroup 6 0x8cc038801303a21494493820101c1004e0098b4c801f00540068011003608cc00780070466013402781db039e0b143d98111025a01ac16780550de203bc0b180ca8037001c012801b0966009c1a7803b09c9009e09681db000e07440e782c50f66042c08880270342067c1498363169a0414429806f01de082c093402784460e2200dc1db000e074400d847b0a4a124412d4025873a011412d401b88e211d41b0880f0a2630840228ca4802b00340ed80070022080c00a812d01a2124400d82fb051a02ec20c841b047a00ac26a886b004a17f42f48027039e074416787fd101e010405a8c0b037602fc0334025801a006c0088015005621ac0138011002a080c05d80250f6500ae10180bb0f660344248800709be3254259802583c6009408386f102ca032a013c1db000e073c0e881b9101d006e008805b002b00340088015004e1ecc00382330035009e0068233002200541e98036802b001c119869b002a0fc43d9849109c2014c00bc3d7038d00560838233000e124427084b706f60dcc1be84e503b621f40e88229111e03a413e83be801b0044006801501f60df40794015820a0b143d98111001a009c008812d1a1e005402b807304660d4c03e82f90706005c07784c1185e1c3c23d87071909005e02b81db000e0b143d9801102e203b40e8870709821ae200ac08900b2005a006c011002a0b1408887b3001a00ac082808900b305c40b586a514fd00ae00a8111058a1ecc057801502220b143d98105002f005c06b816307b22af200bca9707b228f2006c00d002208cc1a982f9002a076c00382c50f6604440e781d1036e010403e84c1002e05c41654017858a1ecc08280ec801b004400a810b0222001c16281db06ce1edc0d7802b00ae01cc0068017005a079c11382bf039607a40e781d1025a1c1c0db818b101e07c403b80950cc6199c40b868b027601ec23e8a5708f60554487402b800e076c0148011002a0b143d98111039e074401581050112016401d8bc50272087a02cc011002a0444015802d020a2a1c00387b7035e08a402c402b844e00ac0b8816b14fe063453e405983b6001c0e88011002a0b143d9808f01da0444044802b1a420dcc44780eb04f608e403583bf0972182c2f2402b8396058c55e8189156d005607d823303dd0046046802b0986020c1158011002a001c02c865e811b076c008808305f20054003823300820742041c011002a092c040c4170519016625a83410496093c1b0886b183d005600382a3002208cc0408015096a149412d40158102025c04c80110466020c02c8015000e076c08582c5025a313407b835700d6068413f82010181020e04080cf00210206115802b00220d0410182330132025c17c83790102313432f4081848e0c3c1888081022d0106101847b0a4a0102015c011005608cc10184b50682124c23d8361167a0074149402b8022020c02c834300560b1418e846f00860512041c01104660bdc0ac404383360664127403388f6203c0a24011802226940414011802200cc02182c50107004401981b280872e545118cb519461ecc064809107b606b40c389cc806700446e18007003713940038032802300446e1824701b5004600884bb01ba006c021808304060e2c1608c6e810708ac0148083172a24546378247040602cc2134043893e230c2b5401b98ba0024637824704562e5400d815706762ed4179825c80370fa41b98c6f04562e5448a81e0802308ac5ca801b0022010c65a8ca30f6602440c3813502ce03fc4d44043972a08ac48a899f06fa0dec1b9800718820ba4447827d03c1004600d8373000a127c01c8c39028a203c23d84bf0022091c0f085231a3100460ed862d000e2e540e7806b041a3714429828304521ecc1b983c5077e1f6c12284fb029221cc0088299011a20c200dc2030036010c24f88c3013b2dbc1184043803608ac5ca80fd02ee069c4f1822b05d6010c5ca80fd0aba037a00dc22b172a0e6c07e84f7003605dc0d3889501ca04bc65a809c81cb0584651409d813a1eca06fc0070f6d037624b85de81b7095c37540d186aa0372067c23302b1031e06a8215046e1304089847b04ce097c69240ad800e017a048c20907b627945648165154901be088823e809f0d4434d404788e634b201bc1b31b8607da019c2c504ca06cc2ff82050ca207da008c1db1089001e00380370f65001e01987bb04360a6c04880470f4e013c00887c10d2a01bc2c5800703861d92008c21b0122011c3d3842f00221e0c26e829b03fa186c30e858709ee32c42bc82450a6622ba027c21b0122112414d80470f4e10bc096858b0e72031c3958253009e08743fd824306d202b2048c0cf043602443de88c101b60af414d80d10f71036e1368780812304b400880910e79033e00881fd01661a0c1218184812308f413b4047808e0242063c01104ce0c34658409181220044138803303b61f443cb82990b161f3426e82670c1216c411240af820a0222048c011025a09c4019803703fa076c17b80470e761f443cb877704a6370416187cd0f12137407280f908ea23fa023c559002100ce00889450066146c48d40338022076c0fe812d04c200cc3de80470e6900ce05787b8802300442bb8037002208d40198a23112206ca019c0370f6607bc019810b03460aea019c0c703de00cc01b8011046a)) (q (ReplayFast.packedGroup 6 0x155c3d9877103f21cd2004c6dd000b1eec00380010f4e1edc2f887190cb21a02000c021025a086c000800b0e920b6c00f800304060a1c130800506f60dcc12640058406002405e80048013005c004800d0036003a006c007000603cc0e682d7040d002600380f109ca04ca002c003000e288c15a8111000a13940a9828101563082002c0070551000600280210002002c00c8284800b00040108009000a1822004c00b0042000400482d10f650026001861300c5000600380210016008c1c8800d0012131c272801504da03c41bf803d0f66203c299821b027e000406c8213000e1edc45f8cbd0d0d00360108cb517120032004c021001207ba011c003054d0086144800b825a086c3de87350046002c3dc814102421aa43b8866d0041008e00387b70e6a1eec04581310f6500865f187488003000c14680008017000c10180b91aca167c0668d6b010a09ec287800b000a0dd46b784b317b9007e00387b70f7615f439a400d801a000200eccf10041006e13982c68033001c02640178486075a00ac00705a9004e00982c9002d004e01f872e8007076c11d823d00061fac00a80130006091c3d9823b0b661f9a00ac015053208f411d8003048e1ecc11287ea802b08ec00187de8027000c11d87df0006091c3d9823b0532004c13180151996089435585b1003235bc3f44019881610540c24015847a08ec00187ea80270a64001823b047a01843548b410fd6000c12387b3047614b43ec4003802a08f400180070ba233bc39286590025005e15e88488007000c00ac23d0f79000e00186a9002718943c84003848e1ecc62782c908822d1c5a088d1024633bc2dc80a301b21e0429985b10e3a313400183d9038d004600383ab00f2004401e859d1882182a008c1db001f001c0e6400b800a182a004c1050001001608380018002001400481d90569002600085bd0012001c002800104de1ecc0278005002e0712004c0050002042c0598296800b00040018005021600ec05982c503a61ecc1018231144608f41ec800900a2071a004cb1902ee2c7a002c001005a001c08581111532015c004866b0dde11dc00240099732127c61c800503ba166c3ed40018002016c0088009164e069c4f34009830e05dc4ef4001800200240f7800b036600a400c400b9142061c4be40098002000c00483db04f21eca004c9ed030e2cca000c001060e000c1ec829d0f650006003800f0002002434640018016001c272800700060004007c29d0f661a6c0e340019892090c1bd8373098e001c1c88029119a370c069824701ce0ed40f081370002173c08a89250dda08643db85330f161594396400b800e0eac00381f709ca370c123817d0009000e47b88f5001629a400380030466004c537800f14ca12d42728dc3048e01745cd400f801629a40018233001e065c4ce400f860e004c537800b14d207b40074013801629a40018233035a06540c38a5b14ca08ac4ce400380362874001899d002629bc0058a69002a0d3452d80c50222294200dc00302162672001c01314de002c5348069000603cc007801b1486127c01c829d02da051c0638a488037004c0b98a6e802b004c53781ad032a061c52d8a6503be2672009c00b14d2001c00983510755004e4ce800b14d2001c1d5800b14d20d2c52d8345000e003c2598a2514ee206405086bd0bd617d45c8804709be2944053849307a6290c2f28165045e2922007ca6514f20fc41eb87b28017001c02f800b001e063c532400f801e002c1c88011825e370a007c00b02ee29ba005c00b05ee296a005c18100162674056800d05d60e4414680d104b6060c0af8a4902ca33b4521400b815a080c1b3800b05d60e441a4828d04b6299420b823d04760e1c0b48013003a29cc5028a430956012c6978c090379002e0568011001e002a008c39103520bac0408292801f29bc2af8a730ac229c41c881a90342027c1b3800d01360cbc22e838f1492299450284af0092021a005c0ad001e29bc241839103520d9c05286cf16f60704011800a801f0e440d48a6f133a02b400f836717a21bf4052400b82162872001c99d030e08b419f8a5b00220f4c00189ef0036030c50e4003802223dc47a800314f230b44ce833f14b608cc007800b002900464ce8c4d0021006e4ce802f002b23d40b9817502da290c5288a4900ca064a001c347067e296c1a28a6f0bde000c4ce88f5002a05cc0ba816d148629445248035032500565378065002305b4524400380062872007c00717662a8c5398a710ab601fa006c24705190016008800d000a08cc007835301a2010c650400f800a08cc101800d001e0e6c04e400f81620032002c00d000e0044007800501a20aac272840307190016007800d002230e437d8203000a001c118812f047a10943d984e5004a0a7c04985e302721742007c00d000a0044007849f007230e437d837301aa0abc114801b004a00cc00a811103ca04140138075077e336200ac01503dd009e00382c503ca0ae427284c4804b04b4003804d016e07bc09e82c50222079402a87b311fa03bc065816b01d9006e0ed8007039e239413a4015800e0134272812b101e09ac27d400f801a00440fb81db000e042c6a781d1033205ea006c007001a0054088800f096e006c27280ab09c1006e00a800d001e04240968057143612dc08581db000e) (q (ReplayFast.packedGroup 2 0x21400080110f79002e004800501521dc2002c0050f71002609680070002038a002c12d05320b6c002801300021e9c03682e30d521aac34a87d70e6a1ef40038b41168e00743db4005800e1edc00087a703220a643a48005056609541458261056e0a3c0188391092a13dc288800905c61abc32a85630a66) (ReplayFast.packedGroup 1 0x3b61e440038009000a04b400087a70f6e247c005800303221c9c12981188007000c0048005123e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19389 : (runProg 6 (evenMask 217) (s19389,get4 s19389 0) p19389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h44 h64 h72 h76 h80 h84 h88 h103 h106 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have u20 := (R (R (R (R (R Z4791 u8 8) u39 39) u72 72) u84 84) u103 103)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s19389 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5563 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1347,(R (R Z7026 u64 64) u128 128),Z1347,Z1347⟩,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u65 Z226 65),Z5980,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1490 93),Z7495,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2524 49),Z3460⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z6366,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u106 Z1755 106),Z7742,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2750,Z3843⟩,⟨⟨(R u93 Z1076 93),(R (R Z6686 u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1967,(R u113 Z2933 113),(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1380,Z7204,Z1380,Z1380⟩,(R u109 Z2324 109),Z3202⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z6026 u64 64) u128 128),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1507 29),(R (R Z7545 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2574,Z3585⟩,⟨⟨Z724,Z6434,Z724,Z724⟩,⟨(R u44 Z1820 44),Z7794,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2777,Z3883⟩,⟨⟨(R u88 Z1137 88),Z6795,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2067,Z2985,(R (R Z4865 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5721,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1411,Z7318,Z1411,Z1411⟩,Z2382,Z3318⟩,⟨⟨Z455,Z6126,Z455,Z455⟩,⟨(R u29 Z1565 29),(R (R Z7604 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2616 113),Z3641⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z6532 u64 64) u128 128),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1847,Z2817,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u88 Z1229 88),Z6836,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u106 Z2171 106),Z3028,(R (R Z4892 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5785,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1443,Z7367,Z1443,Z1443⟩,(R (R Z2459 u16 16) u64 64),Z3359⟩,⟨⟨(R Z536 u12 12),Z6242,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7703,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2677 u84 84),Z3759⟩,⟨⟨(R Z988 u81 81),(R (R Z6598 u64 64) u128 128),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u109 Z1905 109),Z2852,(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨(R Z1304 u81 81),Z6869,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2230,Z3047,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5604,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1353,Z7084,Z1353,Z1353⟩,(R u45 (R Z2312 u13 13) 45),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z244,Z5992,Z244,Z244⟩,⟨(R u93 Z1494 93),Z7513,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2531 49),Z3465⟩,⟨⟨(R u76 Z599 76),Z6390,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1787 u33 33) u39 39),Z7754,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2762,Z3856⟩,⟨⟨(R Z1091 u81 81),(R (R Z6700 u64 64) u128 128),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1973,Z2953,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5669,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1388,(R (R Z7247 u64 64) u128 128),Z1388,Z1388⟩,(R u45 Z2331 45),(R Z3208 u128 128)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z6058,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1527 93),(R (R Z7560 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2586 49),Z3614⟩,⟨⟨Z776,Z6494,Z776,Z776⟩,⟨(R u44 Z1827 44),(R (R Z7814 u64 64) u128 128),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2781,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z1164,Z6804,Z1164,Z1164⟩,(R (R Z2078 u72 72) u103 103),(R u106 Z2989 106),(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5731 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1415 20),(R (R Z7331 u64 64) u128 128),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u45 Z2394 45),Z3323⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z6148,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u29 Z1569 29),Z7621,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u20 Z2644 20),Z3647⟩,⟨⟨(R Z934 u81 81),Z6540,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1854,Z2828,(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z6842,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,(R (R u106 Z2183 106) u108 108),Z3032,(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5793 u39 39) u103 103),Z141,Z141⟩,⟨(R u76 Z1458 76),(R (R Z7376 u64 64) u128 128),(R u76 Z1458 76),(R u76 Z1458 76)⟩,(R u49 Z2492 49),Z3380⟩,⟨⟨(R u76 Z543 76),Z6258,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z7711 u64 64) u128 128),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,Z2681,Z3765⟩,⟨⟨(R u20 Z997 20),Z6612,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1934,Z2869,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z1321,(R (R Z6877 u64 64) u128 128),Z1321,Z1321⟩,Z2235,Z3051,(R (R Z5290 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1357,(R (R Z7127 u64 64) u128 128),Z1357,Z1357⟩,(R u109 Z2316 109),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u14 Z265 14),Z6000,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1498 93),Z7525,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2551 113),Z3503⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z6406,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1800,Z7770,Z1800,Z1800⟩,Z2769,Z3873⟩,⟨⟨(R Z1119 u24 24),Z6765,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2030,(R Z2970 u42 42),(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5684 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1401,(R (R Z7264 u64 64) u128 128),Z1401,Z1401⟩,(R u45 (R u14 Z2338 14) 45),(R Z3234 u64 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6078,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1533 93),Z7582,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2602 113),Z3618⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z6504,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u44 Z1832 44),(R (R Z7841 u64 64) u128 128),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2786,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u88 Z1175 88),Z6810,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R Z2082 u72 72),Z2999,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1422 20),(R (R Z7352 u64 64) u128 128),(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u109 Z2411 109),Z3328⟩,⟨⟨(R u76 Z499 76),(R (R Z6166 u64 64) u128 128),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1591 93),(R (R Z7632 u64 64) u128 128),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2659,Z3691⟩,⟨⟨(R Z962 u17 17),Z6554,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1863,(R Z2836 u103 103),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z6848,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,(R (R u106 Z2188 106) u108 108),Z3037,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5835 u39 39) u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1477 29),(R (R Z7391 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2507 113),Z3424⟩,⟨⟨(R u76 Z547 76),Z6272,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1735 u33 33),(R (R Z7726 u64 64) u128 128),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2719 113),Z3794⟩,⟨⟨(R u20 Z1004 20),(R (R Z6628 u64 64) u128 128),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1943,Z2878,(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨Z1329,(R (R Z6958 u64 64) u128 128),Z1329,Z1329⟩,(R Z2239 u108 108),(R u44 Z3062 44),Z5441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5626 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1368,Z7158,Z1368,Z1368⟩,(R u109 Z2320 109),Z3175⟩,⟨⟨Z292,Z6014,Z292,Z292⟩,⟨(R u29 (R u14 Z1503 14) 29),Z7535,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2555 113),Z3536⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6420,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7775 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2773,Z3879⟩,⟨⟨(R u88 Z1133 88),Z6773,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R (R Z2052 u8 8) u39 39),(R u106 Z2978 106),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1407,Z7310,Z1407,Z1407⟩,(R u109 Z2358 109),(R Z3260 u128 128)⟩,⟨⟨(R Z352 u103 103),(R (R Z6098 u64 64) u128 128),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1554 29),Z7592,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2612 113),Z3633⟩,⟨⟨(R u20 Z898 20),Z6518,(R u20 Z898 20),(R u20 Z898 20)⟩,(R u44 Z1836 44),Z2796,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u88 Z1181 88),(R (R Z6817 u64 64) u128 128),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u109 (R u106 Z2116 106) 109),Z3012,(R (R (R (R Z4880 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5775,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1431 20),Z7360,(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u109 Z2424 109),Z3339⟩,⟨⟨Z512,Z6204,Z512,Z512⟩,⟨(R u93 Z1595 93),(R (R Z7696 u64 64) u128 128),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2666,Z3733⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6580,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R Z1868 u108 108),Z2840,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u93 Z1281 93),Z6857,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u44 Z2198 44),Z3043,(R (R Z5250 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5958,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1486 93),(R (R Z7397 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2515 113),Z3454⟩,⟨⟨Z555,Z6350,Z555,Z555⟩,⟨Z1750,Z7735,Z1750,Z1750⟩,Z2736,Z3826⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z6666,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,Z1957,(R Z2887 u128 128),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z1341,Z6995,Z1341,Z1341⟩,(R u44 Z2248 44),Z3080,(R (R Z5513 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5564 u39 39) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1348,Z7054,Z1348,Z1348⟩,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R Z3100 u128 128)⟩,⟨⟨(R u65 Z227 65),Z5986,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1491 93),Z7496,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2525 49),Z3462⟩,⟨⟨(R u76 Z593 76),Z6368,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u106 Z1756 106),Z7743,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2754,Z3847⟩,⟨⟨(R u93 Z1077 93),(R (R Z6688 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1969,(R u113 Z2934 113),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5655 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1381,Z7206,Z1381,Z1381⟩,(R u109 Z2325 109),(R Z3205 u128 128)⟩,⟨⟨Z300,(R (R Z6028 u64 64) u128 128),Z300,Z300⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7552,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2575,Z3589⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z6436,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1821,(R (R Z7796 u64 64) u128 128),Z1821,Z1821⟩,Z2778,Z3885⟩,⟨⟨Z1140,Z6797,Z1140,Z1140⟩,Z2068,(R u106 Z2986 106),(R (R Z4866 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5728 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,(R (R Z7319 u64 64) u128 128),Z1412,Z1412⟩,(R u45 Z2383 45),Z3319⟩,⟨⟨Z459,Z6130,Z459,Z459⟩,⟨(R u29 Z1566 29),Z7606,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2617 113),Z3642⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6534,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1848,Z2818,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u88 Z1231 88),(R (R Z6838 u64 64) u128 128),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u106 Z2179 106),Z3029,(R (R Z4894 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5786,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1449 76),Z7368,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u80 Z2470 80),Z3372⟩,⟨⟨(R u76 Z539 76),Z6244,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7704 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2678 u84 84),Z3762⟩,⟨⟨(R u20 Z991 20),(R (R Z6600 u64 64) u128 128),(R u20 Z991 20),(R u20 Z991 20)⟩,(R u109 Z1906 109),(R (R Z2864 u24 24) u64 64),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z1307,Z6870,Z1307,Z1307⟩,Z2231,Z3048,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5606,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1354,Z7086,Z1354,Z1354⟩,(R u109 Z2313 109),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z247,Z5994,Z247,Z247⟩,⟨(R u93 Z1495 93),Z7516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2532 49),Z3495⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6394,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7758 u64 64) u128 128),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2763,Z3861⟩,⟨⟨Z1095,(R (R Z6706 u64 64) u128 128),Z1095,Z1095⟩,Z1974,Z2959,(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1391,Z7248,Z1391,Z1391⟩,(R u45 Z2332 45),Z3209⟩,⟨⟨Z340,Z6060,Z340,Z340⟩,⟨(R u93 Z1528 93),(R (R Z7565 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2587 49),Z3615⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z6498,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u44 Z1829 44),(R (R Z7816 u64 64) u128 128),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2782,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z1167,(R (R Z6805 u64 64) u128 128),Z1167,Z1167⟩,(R (R Z2079 u72 72) u103 103),(R u106 Z2991 106),(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5740,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1417,Z7344,Z1417,Z1417⟩,(R u45 Z2395 45),Z3324⟩,⟨⟨(R u76 Z488 76),Z6154,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1580 93),(R (R Z7622 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u20 Z2646 20),Z3651⟩,⟨⟨(R u20 Z941 20),Z6546,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1856,Z2831,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z6843,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,(R (R u106 Z2184 106) u108 108),Z3033,(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5825 u39 39) u103 103),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1461 u84 84),Z7383,(R Z1461 u84 84),(R Z1461 u84 84)⟩,(R u49 Z2499 49),Z3385⟩,⟨⟨(R u76 Z544 76),Z6260,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1712,Z7718,Z1712,Z1712⟩,(R u49 Z2682 49),Z3767⟩,⟨⟨(R u20 Z998 20),Z6616,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1936,(R u88 Z2870 88),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z1322,(R (R Z6882 u64 64) u128 128),Z1322,Z1322⟩,(R Z2236 u108 108),Z3052,(R (R Z5291 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1358,Z7128,Z1358,Z1358⟩,(R u109 Z2317 109),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u14 Z267 14),Z6006,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1499 93),Z7526,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2552 113),Z3512⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z6408,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1801,Z7771,Z1801,Z1801⟩,Z2770,Z3874⟩,⟨⟨(R u88 Z1122 88),Z6766,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2041,Z2973,(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5685 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1402,Z7278,Z1402,Z1402⟩,(R u45 (R u14 Z2339 14) 45),(R Z3235 u64 64)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6080,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1535 93),Z7583,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2603 113),Z3619⟩,⟨⟨Z883,Z6510,Z883,Z883⟩,⟨(R u44 Z1833 44),(R (R Z7842 u64 64) u128 128),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2787,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u88 Z1177 88),Z6812,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2083,Z3005,(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1424 20),Z7353,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2412 109),Z3331⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z6178,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u93 Z1592 93),Z7688,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2660,Z3726⟩,⟨⟨Z979,(R (R Z6568 u64 64) u128 128),Z979,Z979⟩,(R Z1865 u108 108),(R Z2837 u103 103),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1254,Z6850,Z1254,Z1254⟩,Z2189,Z3038,(R (R Z5227 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5836 u39 39) u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z7394 u64 64) u128 128),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2508 113),Z3427⟩,⟨⟨(R u76 Z548 76),Z6288,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1736 u33 33) u42 42),(R (R Z7729 u64 64) u128 128),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u113 Z2720 113),Z3799⟩,⟨⟨(R u20 Z1005 20),Z6656,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1951,(R u88 Z2879 88),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z1333,Z6989,Z1333,Z1333⟩,(R Z2240 u108 108),(R u44 Z3066 44),Z5462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5629 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,Z7174,Z1369,Z1369⟩,(R u109 Z2321 109),(R Z3181 u64 64)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z6016,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1504 29),Z7536,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2556 113),Z3559⟩,⟨⟨(R u14 Z689 14),Z6426,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1815 u97 97),Z7783,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2774,Z3880⟩,⟨⟨(R u88 Z1134 88),Z6774,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R (R Z2053 u8 8) u39 39),(R u106 Z2982 106),(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,Z5714,Z87,Z87⟩,⟨Z1408,Z7311,Z1408,Z1408⟩,(R u109 (R u106 Z2360 106) 109),(R Z3261 u128 128)⟩,⟨⟨(R u1 Z408 1),(R (R Z6100 u64 64) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1555 29),(R (R Z7596 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2613 113),Z3635⟩,⟨⟨(R Z908 u17 17),Z6520,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1837,Z2802,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u88 Z1184 88),Z6831,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u109 Z2121 109),Z3018,(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5776,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1436 u12 12),(R (R Z7361 u64 64) u128 128),(R Z1436 u12 12),(R Z1436 u12 12)⟩,Z2435,Z3351⟩,⟨⟨Z525,Z6212,Z525,Z525⟩,⟨Z1606,Z7697,Z1606,Z1606⟩,Z2668,Z3739⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6586,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R Z1869 u108 108),Z2841,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u93 Z1286 93),Z6858,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u44 Z2199 44),Z3044,Z5255⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5962,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1487 93),Z7490,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3455⟩,⟨⟨Z556,Z6358,Z556,Z556⟩,⟨Z1751,Z7736,Z1751,Z1751⟩,Z2743,Z3829⟩,⟨⟨(R u29 Z1044 29),Z6668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1962,(R u49 Z2895 49),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z1342,Z7003,Z1342,Z1342⟩,(R u44 Z2250 44),Z3082,(R (R Z5524 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5588,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1350,(R (R Z7067 u64 64) u128 128),Z1350,Z1350⟩,(R u44 (R Z2267 u12 12) 44),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u65 Z232 65),Z5988,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1492 93),(R (R Z7500 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2527 49),Z3463⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6378,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1761 u97 97),Z7746,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2757,Z3848⟩,⟨⟨(R u93 Z1082 93),Z6690,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1971,Z2942,(R (R Z4845 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5659,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1382,Z7209,Z1382,Z1382⟩,(R u109 Z2326 109),(R Z3206 u128 128)⟩,⟨⟨Z314,Z6046,Z314,Z314⟩,⟨(R u29 Z1509 29),Z7555,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2576 49),Z3591⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6446 u64 64) u128 128),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u44 Z1823 44),Z7804,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2779,Z3886⟩,⟨⟨Z1146,Z6800,Z1146,Z1146⟩,Z2070,Z2987,(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5729 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,Z7321,Z1413,Z1413⟩,(R u45 Z2385 45),Z3320⟩,⟨⟨(R u14 Z465 14),Z6134,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1567 29),(R (R Z7611 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2626,Z3644⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6536,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1850,Z2820,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u88 Z1236 88),Z6839,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u106 Z2180 106),Z3030,(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1451 76),(R (R Z7369 u64 64) u128 128),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u80 Z2476 80),Z3373⟩,⟨⟨(R u76 Z541 76),Z6250,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7706,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R Z2679 u84 84),Z3763⟩,⟨⟨(R u20 Z992 20),Z6606,(R u20 Z992 20),(R u20 Z992 20)⟩,(R (R Z1920 u97 97) u103 103),(R (R Z2865 u24 24) u64 64),(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z1316,Z6872,Z1316,Z1316⟩,Z2232,Z3049,Z5276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1355,Z7089,Z1355,Z1355⟩,(R u109 Z2314 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u14 Z256 14),Z5996,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1496 93),(R (R Z7521 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2549 113),Z3496⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z6398 u64 64) u128 128),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1789 u33 33),(R (R Z7762 u64 64) u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2764,Z3866⟩,⟨⟨Z1114,(R (R Z6710 u64 64) u128 128),Z1114,Z1114⟩,Z1975,Z2964,(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5672 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,Z7251,Z1394,Z1394⟩,(R u45 (R u14 Z2333 14) 45),Z3229⟩,⟨⟨Z343,Z6066,Z343,Z343⟩,⟨(R u93 Z1530 93),Z7579,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2589 49),Z3616⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z6500,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1830,(R (R Z7817 u64 64) u128 128),Z1830,Z1830⟩,Z2784,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R Z1171 u24 24),Z6807,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z2080 u72 72) u103 103),(R u106 Z2992 106),(R (R Z4873 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5753 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1418 20),Z7347,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u45 Z2398 45),Z3325⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z6156,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u93 Z1583 93),(R (R Z7626 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u20 Z2647 20),Z3689⟩,⟨⟨(R u20 Z945 20),Z6548,(R u20 Z945 20),(R u20 Z945 20)⟩,Z1857,(R Z2834 u103 103),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),Z6846,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,(R (R u106 Z2185 106) u108 108),Z3034,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z5827 u39 39) u103 103),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1468 29),Z7386,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3413⟩,⟨⟨(R u76 Z545 76),Z6264,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z7722 u64 64) u128 128),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u113 Z2708 113),Z3769⟩,⟨⟨(R u20 Z999 20),Z6620,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1937,(R u88 Z2873 88),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1323,(R (R Z6883 u64 64) u128 128),Z1323,Z1323⟩,(R Z2237 u108 108),(R u44 Z3055 44),Z5432⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5617 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1359,Z7131,Z1359,Z1359⟩,(R u109 Z2318 109),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z270 u8 8),Z6008,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1501 29),(R (R Z7530 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2553 113),Z3517⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6414,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7772,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2771,Z3875⟩,⟨⟨(R u88 Z1124 88),Z6769,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2044,(R u106 Z2975 106),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5709 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1404,Z7307,Z1404,Z1404⟩,(R u109 (R u106 Z2356 106) 109),(R Z3258 u128 128)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6087,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1552 u78 78),(R (R Z7587 u64 64) u128 128),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2604 113),Z3620⟩,⟨⟨(R u20 Z894 20),Z6512,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1834,(R (R Z7848 u64 64) u128 128),Z1834,Z1834⟩,Z2792,(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103)⟩,⟨⟨(R u88 Z1179 88),Z6813,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u109 (R u106 Z2110 106) 109),Z3006,(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5764 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1426,Z7354,Z1426,Z1426⟩,(R u109 Z2420 109),Z3335⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z6182,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u93 Z1593 93),Z7689,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2662,Z3729⟩,⟨⟨Z980,Z6572,Z980,Z980⟩,(R Z1866 u108 108),(R Z2838 u103 103),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u29 Z1255 29),Z6854,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u44 Z2193 44),Z3041,Z5247⟩⟩,⟨⟨⟨Z194,Z5954,Z194,Z194⟩,⟨(R u93 Z1484 93),Z7395,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2511 113),Z3451⟩,⟨⟨Z550,(R (R Z6290 u64 64) u128 128),Z550,Z550⟩,⟨(R (R Z1737 u33 33) u42 42),(R (R Z7731 u64 64) u128 128),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,Z2731,Z3813⟩,⟨⟨(R u20 Z1009 20),Z6658,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1953,(R u88 Z2882 88),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨Z1335,(R (R Z6991 u64 64) u128 128),Z1335,Z1335⟩,Z2241,(R u44 Z3068 44),Z5464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5630 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1370,(R (R Z7187 u64 64) u128 128),Z1370,Z1370⟩,(R u109 Z2322 109),(R Z3182 u64 64)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6020,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1505 29),Z7537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2557 113),Z3566⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z6428,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7785,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2775,Z3881⟩,⟨⟨(R u88 Z1135 88),(R (R Z6778 u64 64) u128 128),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R (R Z2055 u8 8) u39 39),Z2983,(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z88,Z5715,Z88,Z88⟩,⟨Z1409,Z7314,Z1409,Z1409⟩,(R u109 (R u106 Z2361 106) 109),Z3263⟩,⟨⟨(R u65 Z441 65),Z6102,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1556 29),Z7599,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2614 113),Z3637⟩,⟨⟨Z926,Z6528,Z926,Z926⟩,(R u44 Z1838 44),Z2805,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z1190,Z6833,Z1190,Z1190⟩,(R u109 Z2122 109),Z3023,(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5777,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1440,Z7362,Z1440,Z1440⟩,(R u44 Z2440 44),Z3352⟩,⟨⟨Z530,(R (R Z6232 u64 64) u128 128),Z530,Z530⟩,⟨(R (R Z1627 u16 16) u24 24),Z7699,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2671,Z3756⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6594,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R Z1870 u108 108),Z2843,(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R u93 Z1287 93),Z6861,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2209,Z3045,Z5257⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5974,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1488 93),Z7491,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2522,Z3456⟩,⟨⟨Z557,Z6359,Z557,Z557⟩,⟨(R u106 Z1752 106),Z7739,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2748,Z3830⟩,⟨⟨(R Z1065 u17 17),(R (R Z6670 u64 64) u128 128),(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1963,(R u49 Z2908 49),(R (R Z4839 u8 8) u72 72)⟩,⟨⟨Z1344,(R (R Z7015 u64 64) u128 128),Z1344,Z1344⟩,(R u44 Z2259 44),Z3087,(R (R Z5543 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5594,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1351,Z7082,Z1351,Z1351⟩,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R Z3102 u108 108)⟩,⟨⟨(R u65 Z233 65),Z5990,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1493 93),Z7512,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2530 49),Z3464⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z6386,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1765,(R (R Z7747 u64 64) u128 128),Z1765,Z1765⟩,Z2759,Z3854⟩,⟨⟨(R u93 Z1083 93),Z6694,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1972,Z2946,(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1383,(R (R Z7214 u64 64) u128 128),Z1383,Z1383⟩,(R u109 Z2328 109),(R Z3207 u128 128)⟩,⟨⟨Z317,Z6052,Z317,Z317⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7556 u64 64) u128 128),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2578 49),Z3613⟩,⟨⟨(R u80 Z755 80),(R (R Z6448 u64 64) u128 128),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u44 Z1826 44),(R (R Z7807 u64 64) u128 128),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2780,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z1148,Z6801,Z1148,Z1148⟩,Z2073,(R u106 Z2988 106),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5730 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1414,Z7326,Z1414,Z1414⟩,(R u45 Z2386 45),Z3321⟩,⟨⟨(R u14 Z476 14),Z6146,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1568 29),Z7618,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2628,Z3645⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6538,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1851,Z2822,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u88 Z1242 88),Z6840,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u106 Z2182 106),Z3031,(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z5792 u39 39) u103 103),Z139,Z139⟩,⟨(R u76 Z1455 76),Z7375,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R (R Z2482 u108 108) u128 128),Z3378⟩,⟨⟨(R u76 Z542 76),Z6252,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7709,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R Z2680 u84 84),Z3764⟩,⟨⟨(R u20 Z993 20),Z6608,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1924,Z2867,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z1317,(R (R Z6873 u64 64) u128 128),Z1317,Z1317⟩,Z2233,Z3050,(R (R Z5289 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1356,(R (R Z7094 u64 64) u128 128),Z1356,Z1356⟩,(R u109 Z2315 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u14 Z264 14),Z5998,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1497 93),Z7522,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2550 113),Z3500⟩,⟨⟨(R u76 Z605 76),(R (R Z6400 u64 64) u128 128),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1799,(R (R Z7768 u64 64) u128 128),Z1799,Z1799⟩,Z2768,Z3868⟩,⟨⟨(R Z1116 u24 24),(R (R Z6712 u64 64) u128 128),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1976,(R Z2967 u42 42),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5683 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1395,Z7259,Z1395,Z1395⟩,(R u45 Z2337 45),(R Z3233 u64 64)⟩,⟨⟨(R Z347 u72 72),Z6072,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1531 93),Z7580,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2591 49),Z3617⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6502,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1831,Z7833,Z1831,Z1831⟩,Z2785,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R Z1173 u24 24),Z6809,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z2081 u72 72) u103 103),Z2994,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5757,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1420,Z7351,Z1420,Z1420⟩,(R u109 Z2409 109),Z3326⟩,⟨⟨(R u106 Z495 106),Z6162,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1590 93),(R (R Z7631 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2649,Z3690⟩,⟨⟨Z955,Z6552,Z955,Z955⟩,Z1860,Z2835,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z6847 u64 64) u128 128),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,(R (R u106 Z2186 106) u108 108),Z3035,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5832 u39 39) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1474 29),(R (R Z7387 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2506 113),Z3417⟩,⟨⟨(R u76 Z546 76),Z6270,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R Z1734 u33 33) u42 42),Z7724,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u113 Z2713 113),Z3773⟩,⟨⟨(R u20 Z1003 20),Z6624,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1940,(R u88 Z2876 88),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨Z1327,(R (R Z6931 u64 64) u128 128),Z1327,Z1327⟩,(R Z2238 u108 108),(R u44 Z3060 44),Z5434⟩⟩⟩,⟨⟨⟨⟨Z35,Z5621,Z35,Z35⟩,⟨Z1360,Z7139,Z1360,Z1360⟩,(R u109 Z2319 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z283,Z6012,Z283,Z283⟩,⟨(R u29 Z1502 29),Z7533,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2554 113),Z3531⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6416,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7774,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2772,Z3878⟩,⟨⟨(R u88 Z1132 88),Z6770,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2047,Z2976,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5711,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1406,Z7309,Z1406,Z1406⟩,(R u109 Z2357 109),(R Z3259 u128 128)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6094,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1553,Z7591,Z1553,Z1553⟩,(R u113 Z2605 113),Z3632⟩,⟨⟨(R u20 Z897 20),Z6516,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u44 Z1835 44),(R (R Z7852 u64 64) u128 128),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2794,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u88 Z1180 88),Z6816,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u109 (R u106 Z2115 106) 109),Z3009,(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5767 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1428 20),Z7356,(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R u109 Z2421 109),Z3337⟩,⟨⟨(R u106 Z505 106),Z6190,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1594 93),Z7694,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2665,Z3730⟩,⟨⟨Z981,Z6578,Z981,Z981⟩,Z1867,(R Z2839 u103 103),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R Z1278 u17 17),(R (R Z6855 u64 64) u128 128),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u44 Z2197 44),Z3042,Z5248⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5956,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),(R (R Z7396 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2512 113),Z3452⟩,⟨⟨Z551,(R (R Z6292 u64 64) u128 128),Z551,Z551⟩,⟨(R u106 Z1749 106),Z7733,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2734,Z3823⟩,⟨⟨(R (R u20 Z1010 20) u24 24),Z6660,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,Z1956,(R u88 Z2885 88),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z1337,Z6992,Z1337,Z1337⟩,(R u44 Z2247 44),(R u44 Z3072 44),Z5472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1376,Z7202,Z1376,Z1376⟩,(R u109 Z2323 109),Z3201⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6024,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7538 u64 64) u128 128),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2558 113),Z3575⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z6432,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1818,(R (R Z7786 u64 64) u128 128),Z1818,Z1818⟩,Z2776,Z3882⟩,⟨⟨(R u88 Z1136 88),Z6793,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R Z2056 u8 8),(R u106 Z2984 106),(R (R Z4864 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5717 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1410,Z7317,Z1410,Z1410⟩,(R u109 Z2363 109),Z3317⟩,⟨⟨(R u65 Z446 65),Z6114,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1557 29),Z7603,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2615 113),Z3639⟩,⟨⟨Z927,(R (R Z6530 u64 64) u128 128),Z927,Z927⟩,Z1845,Z2815,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1200,Z6834,Z1200,Z1200⟩,(R u106 Z2170 106),Z3026,(R (R Z4890 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5778,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1442 76),Z7364,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u44 Z2446 44),Z3357⟩,⟨⟨Z531,Z6238,Z531,Z531⟩,⟨(R (R Z1628 u24 24) u64 64),Z7702,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R Z2676 u84 84),Z3758⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6596,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1871,Z2846,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R u93 Z1292 93),(R (R Z6862 u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2229,Z3046,(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5978,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1489 93),Z7492,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2523 49),Z3458⟩,⟨⟨Z564,Z6362,Z564,Z564⟩,⟨(R u106 Z1753 106),(R (R Z7740 u64 64) u128 128),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2749,Z3842⟩,⟨⟨(R u93 Z1070 93),(R (R Z6672 u64 64) u128 128),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1966,(R u113 Z2921 113),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z1346,Z7022,Z1346,Z1346⟩,(R u44 (R Z2263 u42 42) 44),Z3093,(R (R Z5560 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19389 ok19389)
