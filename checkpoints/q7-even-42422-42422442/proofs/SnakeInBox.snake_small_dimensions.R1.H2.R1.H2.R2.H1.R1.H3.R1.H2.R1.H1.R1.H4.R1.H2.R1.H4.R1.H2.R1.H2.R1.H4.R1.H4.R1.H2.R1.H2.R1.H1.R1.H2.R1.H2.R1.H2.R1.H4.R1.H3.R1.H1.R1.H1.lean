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
private def s40250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 972891878788300822) (lf 57349)) (node (lf 6509813785) (lf 112155421147203) (lf 8781713137456840015942) (lf 6509813785)) (node (lf 141300197744825) (lf 783720901484331052) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890961617) (lf 8707691939896383438856) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 40133852209159) (lf 3318163) (lf 9076689887159191650340) (lf 40133852209159)) (node (lf 8633859947400709554314) (lf 819750799357165614) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 118756651433996) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593105864873598982) (lf 123156242235488) (lf 1062950674377408560) (lf 9961593105864873598982)) (node (lf 31339638464533) (lf 711652312329994264) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 7674728318260832927758) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 864785690951942188) (lf 9076734934150581715000) (lf 100615985504407)) (node (lf 4362543129) (lf 6420241643651337650206) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 1062963868517138459) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 8560226080294565445652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3506497) (lf 9003074039953478221846) (lf 1597579)) (node (lf 10773132750418740527108) (lf 123151745450051) (lf 9076843033735778336848) (lf 10773132750418740527108)) (node (lf 1613893) (lf 7527136367765052981292) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9002902895471056437256) (lf 1990885) (lf 1990885))) (node (node (lf 10268778629) (lf 3424627) (lf 9003056033251550101540) (lf 10268778629)) (node (lf 130303739125901) (lf 1008905282241953844) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 963865983540953134) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 8707800028486463782924) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 864774695634100248) (lf 1062958370958917680) (lf 114908697059465)) (node (lf 134702591025301) (lf 7527055291976643887128) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 105558754050112) (lf 6510223437) (lf 6510223437)) (node (lf 7986896983) (lf 1108004265119367182) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900678) (lf 107214061289518) (lf 972886384317087812) (lf 7896026205551489900678)) (node (lf 499739) (lf 8264925058224903012382) (lf 499739) (lf 499739)) (node (lf 119311374549144) (lf 6051198663690790535176) (lf 119311374549144) (lf 119311374549144)) (node (lf 3244303) (lf 9076861015148939018260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 828752495148138532) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 864774701003046936) (lf 1071986468182671468) (lf 88859811120685952352403462)) (node (lf 47834057990151) (lf 918828890305691692) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 8707908112678497615880) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3416479) (lf 8707691956389057855526) (lf 13624500363)) (node (lf 61026049777679) (lf 105562780958784) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 864790092823658548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833036972) (lf 6124994650483552600078) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 945853788350218387) (lf 89620399226904) (lf 17181638704) (lf 945853788350218387)) (node (lf 65424633159703) (lf 7379517368183718068248) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1008916274136907848) (lf 16309215443) (lf 16309215443)) (node (lf 1693418338862825528) (lf 7674584206371291693076) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119307280507029) (lf 107214464319540) (lf 1098997069488488516) (lf 119307280507029)) (node (lf 4362575917) (lf 7527136360068471586846) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 8781325793804024987656) (lf 1827019) (lf 1827019)) (node (lf 3195173) (lf 7231871356900223533078) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 8707691955289546227748) (lf 4764852231)) (node (lf 15637717129) (lf 86871082958878) (lf 9003083094431732973676) (lf 15637717129)) (node (lf 44535120453641) (lf 7896017207143898185774) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 972859992279531532) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 100066498052150) (lf 1153035864956862502) (lf 112709673787525)) (node (lf 4362477615) (lf 123154966773844) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629957) (lf 1008905279020630068) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315726417) (lf 9002749776382260445198) (lf 7315726417) (lf 7315726417))) (node (node (lf 30238650343447) (lf 86866653634590) (lf 972885284000137272) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 900803496679899160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 123153624596558) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753462083774) (lf 972878684514353172) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 12684796045) (lf 963875879145463872) (lf 8560226107782356140102) (lf 12684796045)) (node (lf 4228309023) (lf 918821193724297246) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 1153012773199069192) (lf 6510338079) (lf 6510338079)) (node (lf 3522861) (lf 8781478923887937257494) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 9002947939163911618582) (lf 77978150488493595035746308)) (node (lf 158336117096472) (lf 1008918477656555596) (lf 1153052359779008582) (lf 158336117096472)) (node (lf 1153027620231151800) (lf 810742496161595436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191888) (lf 7674728314962298044424) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9740205143286557491204) (lf 3473761) (lf 8707800041680603316260) (lf 9740205143286557491204)) (node (lf 59926403964965) (lf 95667175931950) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 7896107279136445759534) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 8707691942095406694412) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 9664692291) (lf 140749836845104) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 7084324427007554584600) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465358) (lf 1008906380411404342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 64329148440629) (lf 8707754993589701623822) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118209782161559) (lf 918841537910636588) (lf 1071975470918910008) (lf 118209782161559)) (node (lf 101717107974297) (lf 7527046288075924013086) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571270) (lf 1108015258624950299) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 9076734914359372414996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1153055655092715542) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 13087244372) (lf 9076861048134287851600) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3277175) (lf 9003074047650059616292) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 918834389206007862) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 963865986091106350) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1062968268711362572) (lf 1941613) (lf 1941613))) (node (node (lf 936828446616682632) (lf 900803493189935128) (lf 118761215098928) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 8264925054926368129048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912724066449) (lf 963875879145603136) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880279) (lf 9076861011850404134926) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 95665833664558) (lf 9076689904751377694788) (lf 13745439023113)) (node (lf 417835) (lf 7527082316872943042590) (lf 417835) (lf 417835)) (node (lf 761939) (lf 7305577260705321746440) (lf 761939) (lf 761939)) (node (lf 3162391) (lf 6125057705276382412822) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 118758262046756) (lf 11074117765)) (node (lf 12282290311) (lf 83572548075544) (lf 1099009165458571374) (lf 12282290311)) (node (lf 127008023060679) (lf 963864884029325356) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 9003074032256896827400) (lf 7315693605) (lf 7315693605))) (node (node (lf 1207006482449645572) (lf 3539325) (lf 8707745999584586399782) (lf 1207006482449645572)) (node (lf 131403384971431) (lf 963880281084444744) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 7896107282434980642868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 8707538820807587446798) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 774706001822973982) (lf 1108013059601662000) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 819738703387082776) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 1008916276016054344) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020088513050675347548) (lf 7674593213570546450452) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094446217) (lf 100066497888310) (lf 9003056050843736145988) (lf 101715094446217)) (node (lf 8389107757) (lf 8265006123018195828766) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 7305649318299359805448) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 1153012774138593302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 972885282657959972) (lf 9597689991)) (node (lf 127554490237064) (lf 783720902826508332) (lf 1153055660864077932) (lf 127554490237064)) (node (lf 57729259970569) (lf 7379517380278345973806) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 7231862344203410636812) (lf 7986815079) (lf 7986815079))) (node (node (lf 11610988677) (lf 107215269789760) (lf 1098997067475222566) (lf 11610988677)) (node (lf 3691421747) (lf 123154967003232) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 7527136373262611120182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657385143260479568) (lf 7674593210272011567118) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47832446984211) (lf 963877533244899358) (lf 9002893914660080746552) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 8265060162915189489688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 74775045472264) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371))) (node (node (lf 14765490324) (lf 105564056027200) (lf 9076734941847163109446) (lf 14765490324)) (node (lf 12953575583) (lf 963857187447930910) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 936823494652854280) (lf 15101321431) (lf 15101321431)) (node (lf 3506479) (lf 7674728322658879438870) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1071975468637208598) (lf 1335429)) (node (lf 319523) (lf 112158508154947) (lf 1062968273274765392) (lf 319523)) (node (lf 565315) (lf 810742499248603180) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 8781532959386884407304) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9731907719) (lf 3195235) (lf 1153035864822644772) (lf 9731907719)) (node (lf 59926672416781) (lf 95667176308782) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013001) (lf 918829987132964910) (lf 119311039013001) (lf 119311039013001)) (node (lf 860261) (lf 8707745985290935238668) (lf 860261) (lf 860261))) (node (node (lf 6420178585566483398790) (lf 878288798956634136) (lf 1044942872669356080) (lf 6420178585566483398790)) (node (lf 93091568025196665124454420) (lf 774702704428941336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523156041) (lf 7896107289032050409536) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329169461) (lf 8707800029585975410702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 1008900885470511148) (lf 1153049060304551992) (lf 100615985488007)) (node (lf 12953526453) (lf 8264916051025648255006) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061472918) (lf 8707493781512778776584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522827) (lf 1071975468502990868) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 7231871364596804927524) (lf 4630585349)) (node (lf 12148056197) (lf 123156242071648) (lf 1153052360450097232) (lf 12148056197)) (node (lf 918844288368394372) (lf 900814489111822380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925315) (lf 9076734907762302648328) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3449251) (lf 1153055656032239652) (lf 1138699)) (node (lf 1062952877763625100) (lf 1008906381753581622) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 8264961099116549947444) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 8781713105571002810380) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 83568118751256) (lf 1098992666072973360) (lf 1204243)) (node (lf 9002857884217955877012) (lf 7379508360984463310872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912656949392) (lf 963875881695756352) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577650871) (lf 7674521155976508391444) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301641) (lf 900818886352986164) (lf 8707800059272789360708) (lf 31337759301641)) (node (lf 1548467) (lf 810734802667208734) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 8781316786604770230280) (lf 778315) (lf 778315)) (node (lf 3440927) (lf 7305649325995941199894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 1098968476816900132) (lf 13221798021)) (node (lf 12416508069) (lf 774706006990356510) (lf 140753998905462) (lf 12416508069)) (node (lf 1035937878814244998) (lf 963864886579478572) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 1153052355618258952) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731940491) (lf 89620802043934) (lf 8707755006783841157158) (lf 9731940491)) (node (lf 855780147877691534) (lf 112159850397772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 918833285667848244) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 738668407435853838) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 864777994370547742) (lf 1108015258624950320) (lf 99516071190675)) (node (lf 101717107859607) (lf 864774696976515096) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 1008918473160163404) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852565098911132447113276) (lf 891794094777827348) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 828746454143238280) (lf 900827140743299136) (lf 9003074065242245660740) (lf 828746454143238280)) (node (lf 12685058221) (lf 900806792530427934) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 8781388844198808289288) (lf 8389369941) (lf 8389369941)) (node (lf 3260711) (lf 118757322522646) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 9076680879959936892964) (lf 10134610055)) (node (lf 1400875) (lf 900814493138354220) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 7896026214343152943150) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927719) (lf 8560027917512914272268) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 112163273441356) (lf 8781713119864653971494) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 6715326495137909162008) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 8265042165009354391606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657384043480219696) (lf 118756785651726) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 84023517438318590189256710) (lf 86869740642334) (lf 8560181064089500958776) (lf 84023517438318590189256710)) (node (lf 31339772813337) (lf 1008889885857792024) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415315) (lf 1098955282677194764) (lf 135804250415315) (lf 135804250415315)) (node (lf 3285391) (lf 9002893894868871446548) (lf 3285391) (lf 3285391))) (node (node (lf 2080563215) (lf 918844288233209928) (lf 1071975471858434118) (lf 2080563215)) (node (lf 1564855) (lf 963857189998084126) (lf 1564855) (lf 1564855)) (node (lf 14967038111) (lf 1071931485487235080) (lf 14967038111) (lf 14967038111)) (node (lf 3309873) (lf 9002893895968383074326) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 8707908120375079010326) (lf 1335431)) (node (lf 1466531) (lf 123151745400899) (lf 140751985573968) (lf 1466531)) (node (lf 1614019) (lf 7896026213243641315372) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 7674737322161552801800) (lf 843843) (lf 843843))) (node (node (lf 13490004103) (lf 3408241) (lf 1108004266595762212) (lf 13490004103)) (node (lf 90673421238059478307651596) (lf 918833289694380084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7969930299079227113608) (lf 95663149400110) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542600) (lf 9002902897670079692812) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783713206245908614) (lf 783709901133471768) (lf 140750642249776) (lf 783713206245908614)) (node (lf 99517816152213) (lf 6641611576436974796824) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 918839882737614912) (lf 5436465225) (lf 5436465225)) (node (lf 134706416615604) (lf 1044953870336065550) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 6715326495144419672198) (lf 94566322036780) (lf 1153051259327840312) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 7379481342685233922078) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441666201) (lf 972855593964519432) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260685) (lf 9076843000750429503508) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 1368103) (lf 774702708455473176) (lf 1071984269159415912) (lf 1368103)) (node (lf 1630279) (lf 918828887218683948) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 1071975467697684488) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3187075) (lf 1062940778772693030) (lf 11476770955)) (node (lf 61026184060967) (lf 105562780581952) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 864790089736650804) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1153052355886694412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 1008895936929988632) (lf 129756868476976) (lf 14161191059)) (node (lf 65424767508519) (lf 7896017195049270280216) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 918844283468480584) (lf 1728595) (lf 1728595)) (node (lf 7986815033) (lf 6125057704176870785044) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825410057) (lf 1008905279020490804) (lf 1153035866970128452) (lf 3825410057)) (node (lf 1466539) (lf 819741999237611550) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 7305586267904576503816) (lf 1827037) (lf 1827037)) (node (lf 3178785) (lf 8707601875600417259542) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 7305739405685070168100) (lf 2617319431)) (node (lf 15637880999) (lf 864777999537930270) (lf 1153051262549065832) (lf 15637880999)) (node (lf 44535120453701) (lf 7379508373079091216430) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 972855594232954892) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758472331) (lf 94567664214060) (lf 8707800042780114944038) (lf 13758472331)) (node (lf 1071961176664227982) (lf 9664364622) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 963869282075787316) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976881) (lf 7674584203072756809742) (lf 7449976881) (lf 7449976881))) (node (node (lf 99516071190661) (lf 900827138461597726) (lf 1108019656671526960) (lf 99516071190661)) (node (lf 135801968418983) (lf 7527172385566955733016) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308434414017740820) (lf 1008918475039309900) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577847519) (lf 1062930883168043028) (lf 16577847519) (lf 16577847519))) (node (node (lf 972878684850651272) (lf 105558351306816) (lf 1153052359644790852) (lf 972878684850651272)) (node (lf 4362592311) (lf 918821190637289502) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 7674593206973476683784) (lf 1810637) (lf 1810637)) (node (lf 3391789) (lf 1107967979624464406) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 8560181053094384680996) (lf 13355901063)) (node (lf 11611234443) (lf 963864887921655852) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 7527136368864564609070) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 9002758782482003574796) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 13087408212) (lf 882806686598234160) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 711652309242986520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556295) (lf 7896125297933001785398) (lf 61028197556295) (lf 61028197556295)) (node (lf 111830139851395719213236274) (lf 972878684111699982) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 87421443301523) (lf 810742495423397932) (lf 8560226100085774745656) (lf 87421443301523)) (node (lf 3825655833) (lf 83571205898264) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 140747555692566) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 8560181044298291658772) (lf 3482023) (lf 3482023))) (node (node (lf 122056462221454) (lf 109964249645128) (lf 8707908146763358076998) (lf 122056462221454)) (node (lf 1581121) (lf 7527055302971760164908) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 7305739390291907379208) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506485) (lf 972886381230080022) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 8560226081394077073430) (lf 90117)) (node (lf 6510092319) (lf 112163272900684) (lf 9003074066341757288518) (lf 6510092319)) (node (lf 141300197728441) (lf 7084360466799689891884) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474265) (lf 8781478916191355863048) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1188963496369373188) (lf 3375457) (lf 1153030367264423972) (lf 1188963496369373188)) (node (lf 1417261) (lf 864786795630952494) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 864786794288775214) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 1062926485121531916) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 123154966773827) (lf 1071957873766367280) (lf 87420906365067)) (node (lf 64325255864357) (lf 6420241640352802766872) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 100063880265782) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16309182643) (lf 972885281181564942) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 878307491996762156) (lf 1153035866164822072) (lf 118208171548823)) (node (lf 11511056563710617616408) (lf 6641602572536254922782) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116164759) (lf 1062963869524000848) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227913) (lf 8707800032884510294036) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3522881) (lf 9076861016248450646038) (lf 1335443)) (node (lf 10773348927599370608674) (lf 123158389325908) (lf 1153049061915164752) (lf 10773348927599370608674)) (node (lf 46734412161093) (lf 864785691690139692) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 9076689871766028861448) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370117) (lf 3162487) (lf 9076843009546522525732) (lf 110511187370117)) (node (lf 130304812884133) (lf 98965711192116) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1008901980485746734) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8781587004781436207116) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 864780748853870616) (lf 1071965570347876400) (lf 114908697043081)) (node (lf 103915996881045) (lf 783709903281045528) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223433) (lf 963875879145553984) (lf 6510223433) (lf 6510223433)) (node (lf 7986667575) (lf 8707908115977032499214) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 95663149309998) (lf 8560181070686570725444) (lf 7896026205551422750854)) (node (lf 1007677) (lf 783713204902936606) (lf 1007677) (lf 1007677)) (node (lf 1008925627905540248) (lf 6124985639985762959368) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260687) (lf 1153051256911921172) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3539273) (lf 882795691481890852) (lf 11074084997)) (node (lf 12282355879) (lf 900803498022076440) (lf 1099008065946943596) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 963864884029276204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 9076842994153359736840) (lf 7047258149) (lf 7047258149))) (node (node (lf 909820592747806859) (lf 3441021) (lf 1153022670817132582) (lf 909820592747806859)) (node (lf 91277957943850287122169894) (lf 918844284810657864) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 7527172400960118521908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 7231799294908138962958) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 83571205759000) (lf 1062977062656868400) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 7527091320773662916632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 109959484964936) (lf 14430134419) (lf 14430134419)) (node (lf 206716105719864) (lf 972867689397911572) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 101715094462601) (lf 918834384642531382) (lf 1108004268743245892) (lf 101715094462601)) (node (lf 8389140541) (lf 864777995108745246) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1153003977105915912) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 7674593214670058078230) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 1153022670682914852) (lf 2617434119)) (node (lf 15637880969) (lf 963857191340261406) (lf 9076870070726705397868) (lf 15637880969)) (node (lf 57729259986953) (lf 8264952088618760306734) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1153003977374351372) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 105562780467235) (lf 1044953871946678310) (lf 11611021453)) (node (lf 4362477613) (lf 9664692308) (lf 4362477613) (lf 4362477613)) (node (lf 121509793800333) (lf 963869284625989684) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726385) (lf 9076536752677232869390) (lf 7315726385) (lf 7315726385))) (node (node (lf 47830836387863) (lf 107212987547678) (lf 8560172056890246201400) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 918817892102406168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 123153624596564) (lf 65426781003799) (lf 65426781003799)) (node (lf 135255903944894) (lf 8707691946493453205524) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14832279693) (lf 1008911880586788928) (lf 8707800060372300988486) (lf 14832279693)) (node (lf 4228243487) (lf 86867056377886) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 828737101985349640) (lf 6376054863) (lf 6376054863)) (node (lf 3359023) (lf 9002839852772854530070) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 1153035863883120662) (lf 1106053)) (node (lf 1297089473536049176) (lf 1008918473160097859) (lf 1153055658313941062) (lf 1297089473536049176)) (node (lf 140750441922748) (lf 810742496564248620) (lf 140750441922748) (lf 140750441922748)) (node (lf 1013431976714764496) (lf 972885280778911752) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1188989885655097350) (lf 3490145) (lf 8781587017975575740452) (lf 1188989885655097350)) (node (lf 33538393350181) (lf 95667175981102) (lf 33538393350181) (lf 33538393350181)) (node (lf 119310502109321) (lf 8265042160611307880494) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 9002839847275296391180) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 13087408252) (lf 891820483057057840) (lf 96217938927759)) (node (lf 93091568025198314593337380) (lf 7379472332187444281368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929432590) (lf 7527172407557188288576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566549) (lf 1153030365788028942) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 94563235029036) (lf 1098997068683182136) (lf 100615985488019)) (node (lf 12953526455) (lf 774706002561171486) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 1108015258960576620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3358987) (lf 1153035863748902932) (lf 3358987) (lf 3358987)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1153056754604359702) (lf 872488965)) (node (lf 12148121765) (lf 1008923970718318659) (lf 1153051260938453072) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 864785694777147436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547))) (node (node (lf 13490069641) (lf 3375481) (lf 9076861023945032040484) (lf 13490069641)) (node (lf 1062944631225090188) (lf 100065222443062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1008901982364893230) (lf 13758980235) (lf 13758980235)) (node (lf 7315742765) (lf 140751985016844) (lf 7315742765) (lf 7315742765))) (node (node (lf 114358941237388) (lf 900827138058944536) (lf 1044949469739221040) (lf 114358941237388)) (node (lf 9002857885867424759972) (lf 783709906368053272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 1008911876090396736) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880247) (lf 1153051256509267982) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301653) (lf 864790095440904244) (lf 1153030369411907652) (lf 31337759301653)) (node (lf 1007667) (lf 810734799580200990) (lf 1007667) (lf 1007667)) (node (lf 761931) (lf 7674512142180183867400) (lf 761931) (lf 761931)) (node (lf 3277079) (lf 738672805482364950) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 1044925280483147812) (lf 13221601413)) (node (lf 100617059360903) (lf 963853892805378072) (lf 140753462034542) (lf 100617059360903)) (node (lf 118210990497927) (lf 1008900880974118956) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 9076861008551869251592) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 1153029267886997542) (lf 9887797121270128132100)) (node (lf 131403384971407) (lf 1008916277358231624) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 8265042163909842763828) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076637231) (lf 8781325797102559870990) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 83418980840614172431630340) (lf 878296495940796446) (lf 140753058463792) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 7379562404179991855128) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 1008918473160114252) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347516) (lf 8707610881700160389140) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119307280490633) (lf 100063880175670) (lf 9076843027138708570180) (lf 119307280490633)) (node (lf 12953559221) (lf 864777998195752990) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 7674584199774221926408) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 828744798566744086) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 8560172045895129923620) (lf 10134560903)) (node (lf 1044936279761125512) (lf 810742500590780460) (lf 1153056760375722092) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 7527091332868290822190) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 7305649320498383061004) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472325) (lf 109962102702152) (lf 140751985229862) (lf 13758472325)) (node (lf 7717953587) (lf 6346391613663047041048) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 8265006136212335362102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479536) (lf 972868788506902542) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 30238650327047) (lf 1008895937332641822) (lf 1153029269094957112) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 918817895189413912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 936823494652682248) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 972885281584218132) (lf 3195139) (lf 3195139))) (node (node (lf 14765490316) (lf 105561438314560) (lf 1153035867104346182) (lf 14765490316)) (node (lf 1581247) (lf 1008893184392724510) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 118756382998536) (lf 1843423) (lf 1843423)) (node (lf 3522863) (lf 972885281718435862) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1098997066401480726) (lf 1597573)) (node (lf 1351843) (lf 112163273277516) (lf 1071975472529522768) (lf 1351843)) (node (lf 581699) (lf 7379517379178834346028) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 9002893888271801679880) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 110510650499207) (lf 3342691) (lf 1044953871812460580) (lf 110510650499207)) (node (lf 59926403915789) (lf 819754097892048948) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 7896125293534955274286) (lf 128107132035209) (lf 128107132035209)) (node (lf 860233) (lf 7674737324360576057356) (lf 860233) (lf 860233))) (node (node (lf 711647915559436422) (lf 774708756306296856) (lf 1062957271447273520) (lf 711647915559436422)) (node (lf 93091568025198314593222676) (lf 7895981166252251250712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412365) (lf 8265042170506912530496) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443654372) (lf 8781587005880947834894) (lf 16443654372) (lf 16443654372))) (node (node (lf 118208171532423) (lf 1008900880973979692) (lf 8781713129760258621496) (lf 118208171532423)) (node (lf 106115288703129) (lf 774706005648179230) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 5460875831733246869512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 1098997066267262996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 15369412773) (lf 123153624596547) (lf 1153055658985029712) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 7896107278036934131756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1153035862943596552) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3473785) (lf 828753594659766310) (lf 1006739467)) (node (lf 1433647) (lf 100065222819894) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 819754096549871668) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 9003074034455920082956) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 83568521404440) (lf 1107999865461932080) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7527082313574408159256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734800) (lf 1008911877969543232) (lf 123159329734800) (lf 123159329734800)) (node (lf 1112522164304265398) (lf 972859992816402452) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677893641) (lf 918833285130903604) (lf 8781587035567761784900) (lf 1677893641)) (node (lf 1548459) (lf 7379517371482252951582) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1153002877594271752) (lf 680011) (lf 680011)) (node (lf 3473695) (lf 7674584207470803320854) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3408207) (lf 1107975676205858852) (lf 1105927)) (node (lf 11208532105) (lf 783713206245113886) (lf 8781713156148537688168) (lf 11208532105)) (node (lf 8486466154191170060422) (lf 1008900882853265452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1153055654153191432) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743115) (lf 86871082819614) (lf 1153030367398641702) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 963882480107700300) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 6789140487533087719438) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147925139) (lf 878307491057238046) (lf 140753326932016) (lf 12147925139)) (node (lf 135802102669479) (lf 7896071238244798824472) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879364) (lf 112158508220492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17249001711) (lf 936830091722620948) (lf 17249001711) (lf 17249001711))) (node (node (lf 972861642219094152) (lf 918839888039215168) (lf 9076861041537218084932) (lf 972861642219094152)) (node (lf 1548469) (lf 7896107270340352737310) (lf 1548469) (lf 1548469)) (node (lf 8389369933) (lf 9002749773083725561864) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 1044917583901753366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 1153029267752779812) (lf 11208351879)) (node (lf 3154485291) (lf 918828891647868972) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 8264961095818015064110) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 9002749775282748817420) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 9664315459) (lf 9003074048749571244070) (lf 1171471)) (node (lf 12282388627) (lf 7084261376612771282968) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806791) (lf 900819989354315830) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 1098956382188994574) (lf 1990771) (lf 1990771))) (node (node (lf 84023517546404981246148614) (lf 107212987924510) (lf 8707755016679445807160) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 83571205849112) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1098959681194197012) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 1153029266679037972) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572064459407374) (lf 109956397858851) (lf 1098997069622706246) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 1008893186271871006) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 1098953083654111240) (lf 1826975) (lf 1826975)) (node (lf 3375413) (lf 9076680872263355498518) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 9076843001849941131286) (lf 1597575)) (node (lf 1351717) (lf 123158389325902) (lf 8707908152260916215888) (lf 1351717)) (node (lf 1630403) (lf 8264961094718503436332) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 972886380290555912) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3441009) (lf 140751985213476) (lf 84122371432581)) (node (lf 90673421238059478307602444) (lf 98965710815284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560226109437932765320) (lf 963865983540903982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 1153030365653811212) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 810737553325326360) (lf 936857579513495600) (lf 783713206178758790)) (node (lf 134702322573461) (lf 6715398552731947221016) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223439) (lf 7896125303430559924288) (lf 6510223439) (lf 6510223439)) (node (lf 134706416615604) (lf 1062968268845580302) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7895918115861830975622) (lf 107213927448620) (lf 1153052358839484472) (lf 7895918115861830975622)) (node (lf 516157) (lf 7527055295275178770462) (lf 516157) (lf 516157)) (node (lf 123709622395033) (lf 8707502788712033533960) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293453) (lf 1153049057888632852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3375433) (lf 8707610890496253411364) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 783709907710230552) (lf 1099005866923688040) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 918828887621337132) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 1098997065461956616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3219847) (lf 1098969576328527910) (lf 13624254603)) (node (lf 61026184060943) (lf 105562780631104) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 864790090139303988) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 6051198666989325418510) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12013723795) (lf 1008889885857701912) (lf 130856380121136) (lf 12013723795)) (node (lf 65424767508503) (lf 8264952076524132401176) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 963880277192065096) (lf 5839167571) (lf 5839167571)) (node (lf 7852597305) (lf 738671705970737172) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330428896601853558792) (lf 1008913530995081268) (lf 1044953873959944260) (lf 10330428896601853558792)) (node (lf 104466222563498) (lf 8264961087021922041886) (lf 104466222563498) (lf 104466222563498)) (node (lf 1810643) (lf 7674521149379438624776) (lf 1810643) (lf 1810643)) (node (lf 3244321) (lf 9002749780780306956310) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 7674674287159932289060) (lf 4764803079)) (node (lf 15637733513) (lf 900806796556959774) (lf 1153052362060709992) (lf 15637733513)) (node (lf 57729259987013) (lf 7527082325669036064814) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 9002650696090946486284) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 107213927612460) (lf 8781587019075087368230) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 123154966773838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 1008905279020580916) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944145) (lf 972867688995258382) (lf 7449944145) (lf 7449944145))) (node (node (lf 12147925125) (lf 918821190502735902) (lf 140753863868464) (lf 12147925125)) (node (lf 135801968418967) (lf 900803493592891416) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726246480931749908) (lf 117653516222542) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753999085790) (lf 1071938082557001748) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 253979) (lf 107215269249088) (lf 1153055658179723332) (lf 253979)) (node (lf 4362592303) (lf 918821191039942686) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 972868788104249352) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 140747555078166) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 8707755005684329529380) (lf 13356032135)) (node (lf 15772000427) (lf 1008900884195442732) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 864786791201767470) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 1153012773467504652) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448981879698046982) (lf 117657408553027) (lf 936849882931986480) (lf 9961448981879698046982)) (node (lf 1482805) (lf 711652309645639704) (lf 1482805) (lf 1482805)) (node (lf 43435743043599) (lf 8265060179407863906358) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 8707691943194918322190) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 819749701120606252) (lf 8707800052675719594040) (lf 100615582834835)) (node (lf 35737953542169) (lf 8265105198911463276568) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 129749620228123) (lf 119311441649815) (lf 119311441649815)) (node (lf 3547567) (lf 8707754996888236507156) (lf 3547567) (lf 3547567))) (node (node (lf 122058542669974) (lf 1008916280780783688) (lf 9003056051943247773766) (lf 122058542669974)) (node (lf 4362575929) (lf 783720898799976492) (lf 4362575929) (lf 4362575929)) (node (lf 123710025179345) (lf 7674674271766769500168) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 8560181045397803286550) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 8707800033984021921814) (lf 90119)) (node (lf 6510092313) (lf 112155823800387) (lf 9076861042636729712710) (lf 6510092313)) (node (lf 106115624304824) (lf 7379508371979579588652) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474257) (lf 1153022668803866632) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740205143286557491204) (lf 3408225) (lf 972891879727824932) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 900815592649981998) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 7527172397661583638574) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1098955282677366796) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 123158389719136) (lf 1098979471933243440) (lf 96216999387275)) (node (lf 64325255864341) (lf 6641602569237720039448) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 1008906378532257846) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1108019665060905138) (lf 8707745986390446866446) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100615582834823) (lf 900814488306475052) (lf 1044953873154637880) (lf 100615582834823)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 1099008059235991579) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 8781587009179482718228) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1153051257046138902) (lf 1597587)) (node (lf 10773348923200854310916) (lf 10939760724) (lf 8781713142954398154832) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 864785692092792876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 1153030365385375752) (lf 1876131) (lf 1876131))) (node (node (lf 13490004101) (lf 3211639) (lf 1153049058962374692) (lf 13490004101)) (node (lf 130303739076749) (lf 864791193677463606) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 95665833803822) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 9002947933666353479692) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 864774695835664408) (lf 1098987168514752560) (lf 79724123619464)) (node (lf 134702859460757) (lf 783709903683698712) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396644407632502292552) (lf 1008911876090347584) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 65428660084791) (lf 1153049057485979662) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1253401) (lf 1008901980485607470) (lf 8707755023276515573828) (lf 1253401)) (node (lf 516147) (lf 7084360459103108497438) (lf 516147) (lf 516147)) (node (lf 123159866572952) (lf 666607514862911496) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195157) (lf 1153052356423565332) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 891802890870849572) (lf 13221568645)) (node (lf 11745419399) (lf 918817896531591192) (lf 1108015265201700972) (lf 11745419399)) (node (lf 98531217821732469624815622) (lf 1008900880974069804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1153049057083326472) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3473789) (lf 7674728331454972461094) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 109960827093064) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 900818886755680308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307430383788) (lf 7674521152677973508110) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 46732801155093) (lf 107212585271320) (lf 1071984262045827120) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 819738700702728216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309182611) (lf 8265105225299742343240) (lf 16309182611) (lf 16309182611)) (node (lf 206715971502136) (lf 8560027921910960783380) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 119307280507017) (lf 100061195821110) (lf 140751985475652) (lf 119307280507017)) (node (lf 4094074925) (lf 864777995511398430) (lf 4094074925) (lf 4094074925)) (node (lf 122060556353738) (lf 6125057697579801018376) (lf 122060556353738) (lf 122060556353738)) (node (lf 3260709) (lf 972868789043773462) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3473749) (lf 7305793448880598712356) (lf 4764917767)) (node (lf 101166211170440) (lf 1008893187614048286) (lf 1153052362329145452) (lf 101166211170440)) (node (lf 57729796874309) (lf 810743598760230958) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 738667307924226060) (lf 1892455) (lf 1892455))) (node (node (lf 13758505101) (lf 105564056191040) (lf 1062968270456193062) (lf 13758505101)) (node (lf 1369129474381430828) (lf 1008923973939626070) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130305886822541) (lf 1008905280899776564) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315529777) (lf 1153011674090078222) (lf 7315529777) (lf 7315529777))) (node (node (lf 47832447000599) (lf 86867056287774) (lf 8707746009480191049784) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 918817892505059352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1008923972597448790) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 1153022669609173012) (lf 17248821441) (lf 17248821441))) (node (node (lf 12617678988) (lf 1008911876090257472) (lf 8781587036667273412678) (lf 12617678988)) (node (lf 12953575607) (lf 963857187447881758) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 882780298319101960) (lf 6376054815) (lf 6376054815)) (node (lf 3408175) (lf 1153022669743390742) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1044953870872936470) (lf 1138821)) (node (lf 158336117375000) (lf 1008918479804039244) (lf 1153056757825585222) (lf 158336117375000)) (node (lf 140750441922744) (lf 7896017206044386557996) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 8560172030501967134728) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1188989885655097348) (lf 3514795) (lf 9002947946860493013028) (lf 1188989885655097348)) (node (lf 26941055082509) (lf 963865987433283630) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 900815591307804718) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1153022669072302092) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 734173610880778264) (lf 936856480001851440) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7527046284777389129752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 900825483825446976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 972891878251429902) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 94563637682220) (lf 8707908139066776682552) (lf 118208171532435)) (node (lf 106115288719513) (lf 774706002963824670) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061571222) (lf 7674476113383164837896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3440907) (lf 1044953870738718740) (lf 3440907) (lf 3440907)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 747687701318516772) (lf 1409359877)) (node (lf 11611185285) (lf 1008923977362178134) (lf 9003083079038570184784) (lf 11611185285)) (node (lf 112713432342661) (lf 7527172396562072010796) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 8781587002582412951560) (lf 1892515) (lf 1892515))) (node (node (lf 13490135177) (lf 3408249) (lf 1153051257985663012) (lf 13490135177)) (node (lf 1062952877763674252) (lf 100065222492214) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 7084369478396991160372) (lf 15772246155) (lf 15772246155)) (node (lf 8389501029) (lf 8707908114877520871436) (lf 8389501029) (lf 8389501029))) (node (node (lf 114358941237384) (lf 918823944382414872) (lf 1062963868517138480) (lf 114358941237384)) (node (lf 9002857885867424759956) (lf 6715425574329711493144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085524113) (lf 105561438453824) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 9076870019049658892302) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910025) (lf 864790088998453300) (lf 972891881875308612) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 810734799982854174) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 972858892499451912) (lf 761883) (lf 761883)) (node (lf 3490073) (lf 6789140491931134230550) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 1062939679261065252) (lf 11074183301)) (node (lf 127005875364007) (lf 1008889889079164952) (lf 1108019663248212084) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 94566322176044) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 1153051256106614792) (lf 7852564517) (lf 7852564517))) (node (node (lf 1207006484530044938) (lf 89620399390744) (lf 7674737338654227218470) (lf 1207006484530044938)) (node (lf 131404458746023) (lf 109960827469896) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 900818889842688052) (lf 130306155323595) (lf 130306155323595)) (node (lf 61029808201775) (lf 1153003977508569102) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10182981059645083369476) (lf 810734798842003486) (lf 1071986461069115440) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 7527136356769936703512) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327672045637) (lf 112158508171340) (lf 64327672045637) (lf 64327672045637)) (node (lf 14020088513050675216444) (lf 828743699055116308) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 119309428007061) (lf 900825489529700416) (lf 1153049061109858372) (lf 119309428007061)) (node (lf 12953559213) (lf 7527172388865490616350) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 972867688592605192) (lf 8389402717) (lf 8389402717)) (node (lf 3211559) (lf 891795194289455126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 8707745998485074772004) (lf 11208302727)) (node (lf 127555698213000) (lf 819749699845537836) (lf 1153055660998295662) (lf 127555698213000)) (node (lf 12101532530700077023300) (lf 819750794927980590) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274535) (lf 7674584201973245181964) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 109964250185800) (lf 8707908129171172032550) (lf 112711552835717)) (node (lf 12282405043) (lf 6420178589958019465240) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 864791192335286326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260282928) (lf 8707610878401625505806) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 47832447049751) (lf 1008893184392585246) (lf 7674737348549831868472) (lf 47832447049751)) (node (lf 1515577) (lf 83568521494552) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 936823497538797576) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3219847) (lf 8560172037099036901396) (lf 3219847) (lf 3219847))) (node (node (lf 120958896734348) (lf 107215269625920) (lf 1044953874094161990) (lf 120958896734348)) (node (lf 12819292335) (lf 86869740781598) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 1044909887320358920) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 8560172038198548529174) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1108004265656238102) (lf 1138823)) (node (lf 1368227) (lf 5637783619) (lf 1098997070293794896) (lf 1368227)) (node (lf 614467) (lf 7527091331768779194412) (lf 614467) (lf 614467)) (node (lf 843877) (lf 9076680864566774104072) (lf 843877) (lf 843877))) (node (node (lf 10268778631) (lf 3285391) (lf 1062968270321975332) (lf 10268778631)) (node (lf 90673421238059478307651620) (lf 864790094165835828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906121) (lf 8265060175009817395246) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257865) (lf 972886380558991372) (lf 15638257865) (lf 15638257865))) (node (node (lf 783705509597364358) (lf 774702703288090648) (lf 1071964470836232240) (lf 783705509597364358)) (node (lf 101716973740197) (lf 8264916047727113371672) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 900825486912454720) (lf 5436465229) (lf 5436465229)) (node (lf 134706416615604) (lf 9002947934765865107470) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782210711) (lf 1008913530458210348) (lf 9003074058645175894072) (lf 118209782210711)) (node (lf 12416622745) (lf 6641611579735509680158) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 6051171642093026263048) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 1108004265522020372) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 7674593222366639472676) (lf 2483134469)) (node (lf 99517413499013) (lf 123158389555296) (lf 1153056758496673872) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 8265042159511796252716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990851) (lf 1044953869933412360) (lf 1990851) (lf 1990851))) (node (node (lf 80396297311661228071944203) (lf 3506553) (lf 936839987327270950) (lf 80396297311661228071944203)) (node (lf 26941189349415) (lf 900825488254632000) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 7379562419573154644020) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 9076861010750892507148) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10134659219) (lf 107212584943640) (lf 140751447654448) (lf 10134659219)) (node (lf 1499191) (lf 810731501045317656) (lf 1499191) (lf 1499191)) (node (lf 123159329702032) (lf 918844280381472840) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986913385) (lf 8707538824106122330132) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825410069) (lf 98966985932852) (lf 9002947964452679057476) (lf 3825410069)) (node (lf 1564851) (lf 7527091324072197799966) (lf 1564851) (lf 1564851)) (node (lf 679963) (lf 6051207670890045292552) (lf 679963) (lf 679963)) (node (lf 3490079) (lf 972867689532129302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3440975) (lf 140748494602276) (lf 1006706695)) (node (lf 15637733541) (lf 810734804009386014) (lf 9003074085033454960744) (lf 15637733541)) (node (lf 1035945575395639430) (lf 6715425586424339398702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1153056753664835592) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787531) (lf 107212988088350) (lf 972891879862042662) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 1008918476381487180) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 8265060178308352278580) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976937) (lf 7231862345302922264590) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268876933) (lf 900809546275553310) (lf 1108016358136594480) (lf 10268876933)) (node (lf 135802102669463) (lf 8265006119719660945432) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544200348022960848916) (lf 8265105227498765598796) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17248936159) (lf 118757188304916) (lf 17248936159) (lf 17248936159))) (node (node (lf 972878684850667668) (lf 918839882200670272) (lf 1153051260133146692) (lf 972878684850667668)) (node (lf 1548461) (lf 8265042151815214858270) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 1153011673687425032) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 1062931982679670806) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 7674737337554715590692) (lf 13355835527)) (node (lf 3154468875) (lf 94567664304172) (lf 3154468875) (lf 3154468875)) (node (lf 110514274869385) (lf 819750798014988334) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 1153011673955860492) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 13087408206) (lf 9076861025044543668262) (lf 25840603750411)) (node (lf 16308953267) (lf 7379409281792660979736) (lf 16308953267) (lf 16308953267)) (node (lf 44535523106831) (lf 918834384776822838) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986913395) (lf 140747018207246) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546408279848181766) (lf 783720904101576748) (lf 1153030368606601272) (lf 84023517546408279848181766)) (node (lf 35737953558553) (lf 963853888913047576) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610110881991) (lf 1098960780705824790) (lf 122610110881991) (lf 122610110881991)) (node (lf 3416479) (lf 7674737328758622568468) (lf 3416479) (lf 3416479))) (node (node (lf 105014031999119) (lf 109962102161480) (lf 1108004268877463622) (lf 105014031999119)) (node (lf 1564847) (lf 6641611587432091074604) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 140746615554056) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1153029266813255702) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1153049058022850582) (lf 1204363)) (node (lf 29140078338053) (lf 8322138179) (lf 8781695128555888640080) (lf 29140078338053)) (node (lf 1663171) (lf 819749698503360556) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8560181037701221892104) (lf 1892581) (lf 1892581))) (node (node (lf 9731907717) (lf 3457393) (lf 8707908128071660404772) (lf 9731907717)) (node (lf 95119232770189) (lf 98965710864436) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 1008901980485697582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 972891878117212172) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 810731500307120152) (lf 118760543928368) (lf 79724190736521)) (node (lf 103916265447573) (lf 7084333434206809341976) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 8265060184905422045248) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443539636) (lf 1071975468100337678) (lf 16443539636) (lf 16443539636))) (node (node (lf 7896026205551489900690) (lf 864786796906020910) (lf 1153055657374416952) (lf 7896026205551489900690)) (node (lf 499763) (lf 783713201815928862) (lf 499763) (lf 499763)) (node (lf 123159866687688) (lf 9002650693891923230728) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162383) (lf 8781713109969049321492) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 9002758795676143108132) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 810731505474502680) (lf 1108013066178445416) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 7896125292435443646508) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 1108004264716713992) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3375485) (lf 1107976775717486630) (lf 11476787339)) (node (lf 25841409253391) (lf 963875883037933632) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 7896071253637961613364) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233580) (lf 8707529813608332689422) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14161207443) (lf 1008913529116033048) (lf 134154915053616) (lf 14161207443)) (node (lf 30239992635415) (lf 810731504132325400) (lf 30239992635415) (lf 30239992635415)) (node (lf 7718215763) (lf 1008916274136858696) (lf 7718215763) (lf 7718215763)) (node (lf 1693418338862825528) (lf 7231862348601457147924) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84122774184073) (lf 98966986260532) (lf 1062968272469459012) (lf 84122774184073)) (node (lf 1548349) (lf 819742001921966110) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 972859992011096072) (lf 1810635) (lf 1810635)) (node (lf 3277089) (lf 1153011674626949142) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1543626759) (lf 3178833) (lf 972878685588095012) (lf 1543626759)) (node (lf 12416491657) (lf 918821195066474526) (lf 1153055660595642472) (lf 12416491657)) (node (lf 40136939708425) (lf 810743595673223214) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1152999579327774732) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940485) (lf 98966986424372) (lf 9002947947960004640806) (lf 9731940485)) (node (lf 35737416622125) (lf 9664692302) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960662733) (lf 98964368638004) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449944113) (lf 8560027918612425900046) (lf 7449944113) (lf 7449944113))) (node (node (lf 810731505810817156) (lf 918821190502998046) (lf 7305793459875714990136) (lf 810731505810817156)) (node (lf 105015642742935) (lf 900803493995544600) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509764628) (lf 8322187342) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140753999085758) (lf 140747420860436) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 221203) (lf 105558753960000) (lf 1153056757691367492) (lf 221203)) (node (lf 4362592287) (lf 7896125284738862252062) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 8707610875103090622472) (lf 6510338135) (lf 6510338135)) (node (lf 3457325) (lf 7674674279463350894614) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 8781541981979301953572) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 94567664681004) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 864786791604420654) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 891789696731316236) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593097067773902854) (lf 117660831580246) (lf 118759604289584) (lf 9961593097067773902854)) (node (lf 31339638579237) (lf 7895918115857467949080) (lf 31339638579237) (lf 31339638579237)) (node (lf 61029271330887) (lf 918834387863830582) (lf 61029271330887) (lf 61029271330887)) (node (lf 16443662515) (lf 9002839848374808018958) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 819749694678155308) (lf 8781587028970692018232) (lf 118207768879251)) (node (lf 4362543157) (lf 963853891463200792) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 129750627352624) (lf 135804250415255) (lf 135804250415255)) (node (lf 3383707) (lf 1153030366190682132) (lf 3383707) (lf 3383707))) (node (node (lf 122058542669966) (lf 109959484866627) (lf 9076843028238220197958) (lf 122058542669966)) (node (lf 4362543153) (lf 7895990184446622285868) (lf 4362543153) (lf 4362543153)) (node (lf 141302345490649) (lf 972878683709046792) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359031) (lf 8707754997987748134934) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155659) (lf 3178809) (lf 8781587010278994346006) (lf 155659)) (node (lf 158333969612824) (lf 963882476215304259) (lf 1153051260267364422) (lf 158333969612824)) (node (lf 1153027620231151800) (lf 7527082324569524437036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 7305793433487435923464) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1188989884648439812) (lf 3440993) (lf 8560226089090658467876) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 918829991159496750) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 900815588623450158) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 140746883989516) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365063) (lf 10939924604) (lf 1107986671322202160) (lf 87420906365063)) (node (lf 64324987297813) (lf 6715389545532692463640) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364581849158054887438) (lf 8265105215404137693238) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007157) (lf 972886380693209102) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 918828892922937388) (lf 1062968271664152632) (lf 118207768879239)) (node (lf 12416639157) (lf 7379472335485979164702) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1099008059705819244) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 9002947938064399990804) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1153052356557783062) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 8322187331) (lf 9003074071839315427408) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 7896071249239915102252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 972891877848776712) (lf 1925351) (lf 1925351))) (node (node (lf 10268844169) (lf 3252619) (lf 8781713118765142343716) (lf 10268844169)) (node (lf 846771849111306380) (lf 900819990696493110) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214667) (lf 8265105211006091182126) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 1044953870201847820) (lf 15772246187) (lf 15772246187))) (node (node (lf 936828446616682632) (lf 878307490654584856) (lf 140750776483888) (lf 936828446616682632)) (node (lf 134702322458773) (lf 7895990173451506008088) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 105561438404672) (lf 123709085556937) (lf 123709085556937)) (node (lf 13798700558169410289718) (lf 8781713106670514438158) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1677910037) (lf 1008913530592428078) (lf 9002902928456405270596) (lf 1677910037)) (node (lf 516139) (lf 7379508364282998194206) (lf 516139) (lf 516139)) (node (lf 778333) (lf 7231790284410349322248) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 1153055654958497812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 936838887815643172) (lf 10000375941)) (node (lf 15503581351) (lf 83572548026392) (lf 140753327816812) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 94566322126892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 8781713103371979554824) (lf 7315693637) (lf 7315693637))) (node (node (lf 1206988890263601156) (lf 3506557) (lf 972885282792177702) (lf 1206988890263601156)) (node (lf 96218744414351) (lf 109960827142216) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 900818887158333492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 972859992413749262) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122309) (lf 774708756708950046) (lf 1099005860212703280) (lf 46732801122309)) (node (lf 93696104730989123407855638) (lf 8264961083723387158552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771729391762) (lf 963880279742267464) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1024123) (lf 8707601874500905631764) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007063) (lf 1008913531129298998) (lf 8707908145663846449220) (lf 119309428007063)) (node (lf 8389107765) (lf 7896071241543333707806) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 738665108900970504) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 8707610882799672016918) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 7674728330355460833316) (lf 4765048839)) (node (lf 127555698213028) (lf 86871083286558) (lf 9076897092324469669996) (lf 127555698213028)) (node (lf 44535120437257) (lf 7084369475098456277038) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 6789140486433576091660) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552868493) (lf 105562780491840) (lf 1071975469710950438) (lf 112711552868493)) (node (lf 1466419) (lf 117657408864342) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 7379562420672666271798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047094321) (lf 7231871352502177021966) (lf 7047094321) (lf 7047094321))) (node (node (lf 47830836371475) (lf 107212987596830) (lf 8781532985775163473976) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 7896125281440327368728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 74770012135432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248813248) (lf 7305793440084505690132) (lf 17248813248) (lf 17248813248))) (node (node (lf 14765162636) (lf 1008913531800387648) (lf 9002947965552190685254) (lf 14765162636)) (node (lf 12953575599) (lf 86869740732446) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 891787497708060680) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 7305793441184017317910) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1062968269382451222) (lf 1204357)) (node (lf 303139) (lf 112161125793868) (lf 1044953874765250640) (lf 303139)) (node (lf 140750441906360) (lf 8264952087519248678956) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942032) (lf 8707745983091911983112) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 84122371432583) (lf 3539297) (lf 9076734923155465437220) (lf 84122371432583)) (node (lf 59926672416805) (lf 1008901983707070510) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 918829986730311726) (lf 128107668971721) (lf 128107668971721)) (node (lf 860263) (lf 972885281047347212) (lf 860263) (lf 860263))) (node (node (lf 96217938911367) (lf 711652308504789016) (lf 118760409694256) (lf 96217938911367)) (node (lf 93091568007182266614972436) (lf 774702704026288152) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1712209) (lf 900825484228100160) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 8560226076996030562318) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 963864889196724268) (lf 8781695115361749106744) (lf 118209782145171)) (node (lf 12416639129) (lf 7895981169550786134046) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 972854494452875272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457291) (lf 1062968269248233492) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 6789149506826970382372) (lf 2483101701)) (node (lf 15369347237) (lf 117656066375747) (lf 9076870055333542608976) (lf 15369347237)) (node (lf 1026932878649893058) (lf 900814488709169196) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 1153052357497307172) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 963870385479794742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 7379517383576880857140) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389501005) (lf 1153049057351761932) (lf 8389501005) (lf 8389501005))) (node (node (lf 114358941221000) (lf 918841536568459288) (lf 1071971067906097200) (lf 114358941221000)) (node (lf 9002839869819446395028) (lf 7084360455804573614104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 8265105220901695832128) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577781943) (lf 6051207677487115059220) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410071) (lf 878307492533633076) (lf 8560226106682844512324) (lf 3825410071)) (node (lf 1564861) (lf 7896017198347805163550) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 8707529810309797806088) (lf 778323) (lf 778323)) (node (lf 3359007) (lf 7231862349700968775702) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 1071946878650023972) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 83572548403224) (lf 140753864687732) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 8265105209906579554348) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 9003083039456151584776) (lf 6778560549) (lf 6778560549))) (node (node (lf 1207006484530044932) (lf 107212585435160) (lf 972886382303821862) (lf 1207006484530044932)) (node (lf 131403384938639) (lf 112159850348620) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 918833285265195060) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943791) (lf 6125057700878335901710) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268876947) (lf 864780749256523806) (lf 1099008059235991600) (lf 10268876947)) (node (lf 105015777091735) (lf 864774696573861912) (lf 105015777091735) (lf 105015777091735)) (node (lf 51132995510293) (lf 963882476215369804) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020088513050138345532) (lf 882786895388868628) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 119309428007049) (lf 900825483422752832) (lf 8781713136357328388164) (lf 119309428007049)) (node (lf 1581245) (lf 900806792127774750) (lf 1581245) (lf 1581245)) (node (lf 6241820749) (lf 8707601867903835865096) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 936831191234248726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 8781532974780047196196) (lf 13355786375)) (node (lf 127555698196616) (lf 864785696119324716) (lf 127555698196616) (lf 127555698196616)) (node (lf 12101532530700077023240) (lf 819750795330633774) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927751) (lf 972867688861040652) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758734477) (lf 112159850332227) (lf 1153049059096592422) (lf 13758734477)) (node (lf 12148170899) (lf 6641539518842936737816) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 900819986267308086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385142991847472) (lf 936826793187737614) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 84022336846697872777953286) (lf 1008913529518686238) (lf 972886383511781432) (lf 84022336846697872777953286)) (node (lf 35737953558581) (lf 963853888912998424) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 1098953083653939208) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 8707745989688981749780) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 918844280247222339) (lf 1062968272603676742) (lf 1302559)) (node (lf 12819292319) (lf 8265105202209998159902) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 1062924286098276360) (lf 1827031) (lf 1827031)) (node (lf 3244337) (lf 8707745990788493377558) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 140751985098774) (lf 1204359)) (node (lf 1400995) (lf 117653516173379) (lf 1108004269548552272) (lf 1400995)) (node (lf 680003) (lf 819749695819005996) (lf 680003) (lf 680003)) (node (lf 827427) (lf 1153029265873731592) (lf 827427) (lf 827427))) (node (node (lf 110511187370119) (lf 3375473) (lf 1071975469576732708) (lf 110511187370119)) (node (lf 90673421184014633310388236) (lf 900818891184865332) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560262142083443769540) (lf 918829989817319470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 8707754992490189996044) (lf 15638241481) (lf 15638241481))) (node (node (lf 783713206245908618) (lf 878296495538143256) (lf 1098986069003108400) (lf 783713206245908618)) (node (lf 101716973740181) (lf 774702707113295896) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412361) (lf 918839882334961728) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443654324) (lf 1153035863346249742) (lf 16443654324) (lf 16443654324))) (node (node (lf 118209782145159) (lf 94568939749420) (lf 9076861034940148318264) (lf 118209782145159)) (node (lf 12953526425) (lf 7084333437505344225310) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509721) (lf 6124958618387998687240) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 8707908119275567382548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 972868789983297572) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 711652313672171544) (lf 1062977069904658536) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 900814491796176940) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 1062968268442927112) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3539321) (lf 118758396264486) (lf 9597722763)) (node (lf 26941189316623) (lf 918839886764146752) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 7527136372163099492404) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1153051256375050252) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 963853888912908312) (lf 127557845188656) (lf 12013707411)) (node (lf 31339772698647) (lf 810731501447970840) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229187940496) (lf 8265060189303468556360) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986913337) (lf 1153003977911222292) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759285257) (lf 98961684193332) (lf 9076734940747651481668) (lf 31337759285257)) (node (lf 1564843) (lf 819741998834958366) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 7231799291609604079624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522847) (lf 8560027923010472411158) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 7231952429390097743908) (lf 1543577607)) (node (lf 12416508041) (lf 819742003264143390) (lf 9076861061328427384936) (lf 12416508041)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 6051171644292049518604) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988683) (lf 94568939913260) (lf 8560226090190170095654) (lf 11610988683)) (node (lf 1071961176664260750) (lf 112159850725452) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 918833288352202804) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976913) (lf 7305649321597894688782) (lf 7449976913) (lf 7449976913))) (node (node (lf 12147957909) (lf 900806791725080606) (lf 140753461166128) (lf 12147957909)) (node (lf 100617327796375) (lf 864774699660869656) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509879316) (lf 963882478765523020) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248936127) (lf 1044916484390125588) (lf 17248936127) (lf 17248936127))) (node (node (lf 972878684850667656) (lf 918841539252813888) (lf 9003083072441500418116) (lf 972878684850667656)) (node (lf 1564735) (lf 900806795214782494) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 747672308155727880) (lf 1843421) (lf 1843421)) (node (lf 3375405) (lf 1098960780235505686) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 972886382169604132) (lf 11208417415)) (node (lf 11745468587) (lf 94567664353324) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 7379562416274619760686) (lf 119311039013063) (lf 119311039013063)) (node (lf 6912794663) (lf 972868788372684812) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789794823) (lf 9664364611) (lf 1153051258119880742) (lf 43432789794823)) (node (lf 16308920467) (lf 7526983234382605828120) (lf 16308920467) (lf 16308920467)) (node (lf 61028331806735) (lf 918834385179476022) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986896979) (lf 7674674275065304383502) (lf 7986896979) (lf 7986896979))) (node (node (lf 84023517546408279781031942) (lf 810742501865848876) (lf 972891881070002232) (lf 84023517546408279781031942)) (node (lf 4362543159) (lf 1008889885857841176) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881943) (lf 140747554906134) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 972886381095862292) (lf 3449251) (lf 3449251))) (node (node (lf 104464276177038) (lf 109956397858883) (lf 140751985492038) (lf 104464276177038)) (node (lf 1564831) (lf 7084333445201925619756) (lf 1564831) (lf 1564831)) (node (lf 6510321745) (lf 7231952413996934955016) (lf 6510321745) (lf 6510321745)) (node (lf 3424565) (lf 7674737329858134196246) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 8781713111068560949270) (lf 1335435)) (node (lf 55528894341157) (lf 117653516222531) (lf 9003056057440805912656) (lf 55528894341157)) (node (lf 1728707) (lf 7379562415175108132908) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 8707754990291166740488) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3482023) (lf 8781695104366632828964) (lf 110510650499205)) (node (lf 130303739125925) (lf 963869285968166964) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 95665833754670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 8560226075896518934540) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 819738699561877528) (lf 1044943972181000240) (lf 114908697059469)) (node (lf 101716973625493) (lf 7379481339386699038744) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 918839885421969472) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 1098997065864609806) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 864786790463569966) (lf 7674737355146901635140) (lf 7896026202252887867526)) (node (lf 499755) (lf 783713202218582046) (lf 499755) (lf 499755)) (node (lf 123159866687640) (lf 1152999579059339272) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211535) (lf 9003074038853966594068) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 1153012775078117412) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 819738704729260056) (lf 140753059381352) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 8265060173910305767468) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852597349) (lf 140751984984072) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3391869) (lf 7674674288259443916838) (lf 13624270987)) (node (lf 34637770711055) (lf 1008911879311720512) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 8265006135112823734324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 6051207674188580175886) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161436819) (lf 83571205496856) (lf 135254426697776) (lf 14161436819)) (node (lf 34638307581975) (lf 7084369463003828371480) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 109959484915784) (lf 5704933395) (lf 5704933395)) (node (lf 206716105818168) (lf 7305649324896429572116) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094462613) (lf 98964368547892) (lf 1071975471724216388) (lf 101715094462613)) (node (lf 4362575925) (lf 7379562407478526738462) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 8707538817509052563464) (lf 1827027) (lf 1827027)) (node (lf 3178789) (lf 747680004737122326) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 8560118002699601379364) (lf 2617368583)) (node (lf 15637880997) (lf 86871082909726) (lf 1153056760107286632) (lf 15637880997)) (node (lf 57729796874311) (lf 810743596075876398) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 6051207673089068548108) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 98965710725172) (lf 9076734924254977064998) (lf 95117487743109)) (node (lf 3288719405) (lf 117657408553044) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 963869282075836468) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 8781388847497343172622) (lf 7449747505) (lf 7449747505))) (node (node (lf 1237015) (lf 918841536971112478) (lf 7674728341350577111096) (lf 1237015)) (node (lf 135801968320663) (lf 8265042148516679974936) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 117656066375758) (lf 1761367) (lf 1761367)) (node (lf 140753998954686) (lf 7674674278363839266836) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 221195) (lf 107215269298240) (lf 972891882009526342) (lf 221195)) (node (lf 4228309039) (lf 8265060166213724373022) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 9002758780282980319240) (lf 6510338127) (lf 6510338127)) (node (lf 3506477) (lf 972878684648570902) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3490139) (lf 9002902910864219226148) (lf 1122313)) (node (lf 15772016811) (lf 810743600102408238) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 7896071250339426730030) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 936825693676109836) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593105863866925062) (lf 123154966773795) (lf 1044936275599491120) (lf 9961593105863866925062)) (node (lf 64324987412517) (lf 8264852997332330070040) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232104501263) (lf 963870381587415094) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577880275) (lf 1153022669206519822) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 864785697394393132) (lf 9002947957855609290808) (lf 87421443301511)) (node (lf 3825639449) (lf 1008889887736987672) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1098987168514752539) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 972891878654083092) (lf 3178761) (lf 3178761))) (node (node (lf 4362330137) (lf 109964250021960) (lf 1153049061244076102) (lf 4362330137)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490641) (lf 8560117987306438590472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408183) (lf 1153030366324899862) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p40250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e09a819aa78b0fdc0fb53c38cd619b48664225841e00d41498224a7830fa493d81fb277f04d40ae53bd816e03c29ddc5f303f94ee6896912f0daa44aa965d2cb0b894ede2f981faa76b1a2412753b38eca18429d8c5eb275f175c30553ad822a09e405b82aea75710642ea8436a5ef0f341f5840a8c274bdc0fd46118c2616e43084815875a209440a4801916220029d4c4190cbe10da9d3c4190cc610da9d2c5ed0c154e8e05b8112a743085c13c8026a703016c9c0539f867208fa9cec3e708094e6e15986d2a73319dc9cbc41308854e5602c80671c414e4e17683ba91530854342863a8ee31dc44548726a72308440d6834101064e3e11f938d82321dfa9c5c13d0ae6151a9c4c46126f54e1e9c38aa30e162a729c3c70d0e1e2b8a9c2c0870f831f049c1c8bb0f011fbe45387eea6f74db49bd808690bb4d6c42e53818826110c9bfc08726fb20c49bdc8b90efd4de600b801d02254dde13b82d0a6eb13d456253738aa64dc646188639162218a941c74725054dbe20c848b008a10d29b6c41304221f2c418823f0e4611129b5c4890d314da632c93678d7649dc35e4229841e4b74114536587b60ffa9b1c8c3115f1cfc3bbc777115d4d861e1874aa6bf17343a4535d8822109a9adc8b910614d6610782248e971d1c3a5535780d602ba3a4c7470e914d565258a3f02da28da9a9c747078e1d2a9a8c6790d314d3e208864108ca109a9a6c7970f854d2e369827707754d261fb81faa68f12942e584c0a68b17cc1fb8760a5330fbc94c45ab8bde1cc43af44c987921ad43a7440f8bd6103a261c4c30b5613229a1c5c90bf14d062e986af2505103e3b283eb0ec1103620783af08194cfe02784308edb00243b6876aa67b1a8c257533b8176133c078533980f2106c2c3868708a94cde1fa8762a66b195421753338c86089298ac41b26294cc61f8875ca63b0d7c98e532f85ea0eea996c2ed06c54cae027815ca65300740cd5327826a067a404c89510114c6e20d931aa64b10641098051004d4c8e45d87a4a643198c0288432905b2204416531f91761f0298ec6fb0e654c6e2bd8477089d4c6623c93178cfa4c2a98ac57b08ee114a989c13707751f26026832702b91dce3b987c8a623030c013530f817e044a986c41b089d4c2e20d8450a6131a0c34582d2a607106c9815307a5d622f2982c24f0d0a1a243b153038d161142980c215049d4bfe09d8198a5fb04d40cc52fb8a4e182a97cc5d724e9214642888cb11054bde09d83baa5eb1a1c979c41b08a94bc620d868b08a94bbe10a868b049d4bb61e7840a8f2f229c3cb52eb919621423d3c8950f4d4ba637d87128ff71754274477b8ef61fea435c8bb1051215e465886a8ef31de442b47d991821f62973d27f11094b9643588cb117921ce4468872a5c71ddc43752e18bb24b7e1e781eaa5bb20b444087c6a4ef176493b52db8e1a0f1c3a652d98d3e1af296bc7f71162230a96ac27705a54b4e33d8698a5a309dc35c822f055122763bc889ca59f0f3420252cd872e101293cc39324f14b2607581eaa58b085c10c83baa52309dc15647e381e60b6a3bad2910a56149c30385ff0baa1d943ba87e28efb1df43fe8346a56f0f6494e52a1950a0ffa3bacab525421dd2945c22b07a20a9a3bad28b24ee1dd49618acd154e29c454b83d9256d1dd693b92c307a607ac0f480c509be1dd2961c3c3078230da3bac77514e14aa608781fc8eeb0e0417192a90eea2b32954d2c307fd1dd6358881b0eea1f64959827107760c5c8c3528ba516290c96481e7099e03ac2e292a9258a4b2e09e81faa593053c0aa92c48feb23043fa52c5a55207ec0fe817f021a4b12963c41d083e1712962c8ed11d6009a961c3d9154d4b06174830ca57f174468752bd8a76155a95dc53b0ad54a2e1de83c125154ae61e183dd256f0b8c95ac6b125454ace3588298a5630bb4957c27707a20eea950c50f156a4a8495481fb03fa4a64038818b01e6043493b88ed11d62b145668a711486009c17188bf070203ac36381eb0ec60f4c3958355152e1c5c386918aa55349dc95492ad85c629c2954cacd14b629c40ff83dd0d62290c95492a38e8e0df438683ff0e962a1693f881a8fc71f8c55a48bf8e8e0f2435886ed112e22643be877510a222fc3a785a724f91f8e54287e301e607f495147e3950a4a843f152ab87020df459847e387b61f8c1c0837d14864aa69528a96a54f2bd45d392a587a6055c0f452a3958a03e452d52a187862b323f1c2e107fe20643be87e3158a1b2493b82c504e629c294fc1eb03ce0f4c0ae529d85d20d1a94dc38f03ad4a660c081faa52f194c34c52958cbe10d2949c7bf023322e43e54117822e005408c52918a56149c30385d50eca4a42411c77b10451fae3bd87eaa5232ad494883f714b54a4647588ed07ae0ebc0ff8a4324ee07ac0f4815714e203640758143029e2b1c54b83c105c6009c1be870f07fe206c3ba87f5061a0ba4553838f251f0254946c18503ad4a2e93b928b078e30da3f3c89f0fcd4a2e93b81e91616055c602528991961f8a943c135004d4a16118826aa5071bb43a79281913249fe46088be8f5f232c3d747b5911a1ed293ec5ab0a1149ee1c892798796101293bc0ef24eb0f540f54ea39d4239fc36c8ea2a4e718bc31381fb030606043995271815a0762937c4a909cd) (ReplayFast.packedGroup 6 0xf3c0f2476ba08e416c053876b1db20ff45a59467076a0ebc0fa83e516824bf41b983291661519e82d904707fa2d2ca32c3cf08091dae33b80670422104c15b80b3047a50143e687d503de22ec40b876b107211142af93c703363d0409880330011518e9e483ed07720b42a2fc15f20b6096c81a9047066e421424a945f28c32a9ca2b83fd1569517e823905b014e51765a0945707fa2d2a105c20b20e9516639b908e8417096c1058fb328b2516e24a9084a8b351640e29084a8b3416c82383fd206a290c5a5811d1db20adc58f83e7080a1ee61d982d0841740d433b806720b6104c19b941b0faa1f2c40b88b910721ee4222855f210a125481a905b066e057c82383fd04162ad4553945787ca0d841d884048417029c08e85a31db217d40f8820a8f5322e43d45455866e08faa0fc4190096507aa29c31d062e0eea9cfc211273d51460998172a7ff19f420d847d27fd51261598114a887104c1a0940d2836509ea138836a83f1394219537b89c6134c2e2480b8afe17123f8c57d033d1c862a8908c86a717bc3b0424fa10e0d4c390861520ea016c9bd9075210a016ca21943d010e093c81a9449208d093e31e9451208e016ca1e808704b2416c10a878711021fc4a21863d0c964234405824f05660ff4a0f82e521160a0c96c480ba08e016ca1e80870f0e2204405825920b606e419a864b211a1c5c1fe82fb0705512630b86150f0e22043e9823d05665122a28d36b20cd510e844864720ce1064a28867d2885514630a907500b651449bdc67f0cf640d48479085287a4deaa28d0890c8e419c31e936b2109224645d88910c35228e45c88a2a89f0c8438c544d83663d021a9d0870e420d4aa24c2b9127e422aa1ac21100b24e7e33a939e811b1a7c35f408b87ea0eea000c08b00020232993c411006210a249fc69f0da51bce0df932686a7421c37983529253106449446f3a0ea24fc82d8259206a50d433b821100b6512411e82b30826021c9c087810f121dfc45d88171172224441c936d211e19eca19862f0de6186c3659438a893016ca23c7cb11721dfc0439435a87a421249fc05b08264214a1e80870f021e243c3877f1176205c44088b9112220e43e9893f206a084433b9399047a4db4847867b28661bcc30d86cb285d24fe02d9085287a021c3c388810fe2202c3c4881710721e0445d88290826194410a867f127e0cd41bb824f0566411c172828326d6419c21384b10d7e18bc34f908b0cde11148488723286a423a49fc67f287a104c328936b20ce109c258893f211e1cdc846941da83a1aea49fc67f208e50f42099447127e06940d881b71f663d042be9326927f104c328936b20ce24fc2145447a87a194433f936b20ce10a4823835f1f6606c449fd2e9211a1c3c49f4353a10e0d4c390c7212109510e2398450a7074e0c414543b8df6194c3894725842219d41a0823e8e4319f420d847d08a10d4e844908720ea104c02d9085287a021c3c48787102e220441c87d30e4a0cd4a0d90350e42416c1a98351211e50347d947218e42421a49fc3fd070524a6027943a8e43016ca1e80870f0e22043e98725066a506c81a880b0f12205c41c8781117620a44488413288e423c3398737088a42343909443037219fc12194490c3624a42449067084e1abc49f5443a08e19fc19a81a507fa0e0c17d82432886194c369944b8c5e1c62a24c69b0d3a50e6369908aa837084433b823e8e4b016ca1e80870f0e22043f88781117620a43bf88b92836416ca2387252871506e2099447211e19cc9b68737206a4234329904707fa19fc10a9047049e0acc17286b30d32506c2139066a88f411ca22d0910ea6510e36c908a8e4b423c33b821108261e043c487871176205c440889110721f4c222823f047a1c94159861b0d361a7484586790da551061fb85f30ebd50fe043943d805200c483384190caa50ee2448434a71f08440d88337271e022aa1cc259206950de15b823ca86b104c39987530abe422c3378444a867104c1088677047e111419a855f0e6550c641b9427047950be8458753212150b61fb93b6a52b002c00d9294a8570c840ae5429842206bc19b816f27e208faa13c8810fa550962e084e68aef15dca11c5730b89508615c823ca83f0b9436c828321121af4a0ec62f0e25506e2449084a83318bc35e4591860a052a2c7c58f0b7e1642a0bc07b2605505632f936ea827106494a5411835a0222a07c02f005639b2a06c6730aca1112a05c8810f0d0da6343806f08a50d9e1b383b506d1502601f811d277905c602e81f102e1501e38982f10e2d4fde10893f6a80b084415b823d01f6500e3e79401914e1e829ffc57b08a54ff6007800b03314fee005819aa7f3084411e938d01114fde3368063047d113620d844ca7eb084409981ab066e08fc9f9c17327e31f449f7c8950f550cce03a8450865f0ccc1d8832ea7db17a430553eb8af211329f4c4850caa1a629f3d3e519820f2460153e587860efc1e08c108e3b16e40d0c3f10ebd06760d0801703391c5e38e86210e2d1b1600e80d9253d1b06362861f0d814f8e29385d509e14f8614c93df918a1f7644f87dca7bb1c343878d2c8fc320943f053db84e60b129ecc663046d4f5e2eb93a4a7ab0ebc9e9c5ed03f94f469d593caa79f175c0f553cd87de0fcc12753cb8bd6182a9e4c3ed06c1)) (q (ReplayFast.packedGroup 6 0x11560bb868d04d2421c7d980771062106c345857b08a920c60bb868d04de421c7d9826900ee08546e59075082619ac231805b281a126c20c93f5288a157c222883111721dfc0d98f41026a013c0138087281e078c05d8576a88b4fd41a881c700ee51129fac05b02ee118c335841306a2071c03b93f5088a157c0cf819d026a07bc7a0802d01121e0c45387bb0b3e17d4104540d80b605dc231866b08260d440e38077042a5034a23855f088a20c445c877f03663d0409a8087005200c483384190862009c2d285d50d89511e0e39445833e04d4a26540d80b605dc231866b0826071c9fa946ea10f372c0d68dcb00ae05dc3468269210e115ca06841b00f61a2c23890670822190401880890f0222ec414842709625114847857908a951160bb87350dc61b748469089211650fe32c943d8d3e1aeaa06d08708ae372c02b817720ea104ca0650879b9605dc3468269210e015c0bb841308c650369fa940d211e50e684887530dba422a9ffc1cd0b414fd60bb846328f1421ea0b9074901716144054ed988ae4c2a3e5c07927fd1e9620d80790b0e114a3d0c06327e9114633e820b883611420bbc177210e19f4105845708361e84228c06f08a11e863d090351b9601640bb90870f4a01e47d987cb0caa419c0188ed9211e19d49c84ed98416421c84281770cfa106c22b93ea8f9705dc843867d0e42082a3d2c1770416115c98b90868f43421c0bb867d0836082c22b807b08a105de84387a11b96098c83a81770f42372c03690350cee01a476c806b1f66014c209908720b651dc3ea881710721e9433c867b2116423c2808565088d1e96823905b210e1f2c84794390f491f2e84387a50ca2511484447a58416115c34c90868f4305dc02990750416421c22e908520ce50f44948f410f4a199433f8679206a422c10887cb208d05de83a81770f4242123cec8b90f391e868438263208e082c8438dcb00b61174a1e906712523d043d086650cfe19e481a908b04221f2e15c823d0f9622e43bf93f38366020a5a0c05b035204cc5a047a18f42372a736c01d02352d061a0856527e6506a0bbd08502ee41d2494c6551251201e3e588b90efe020a21ac419009610d23d2d0750f43421c105845d20ce1954390c4570d3105de84387210ca642340bb8b41287e372c82d820b08ae51640e2857d0b411c865a0943f1b9605dc0e2903520b6411c33b80670422104c1058457210e1c8476c82b7047a1f543e78817114e20e43d086990cf219ec8458501088e04042af81ef033a066c09d836307ca0fb41fe8b1d278e06d47a04721968250fc6e58177038a082c22b90870e4204d402094750d3218ac3168027017e040c9e385772122180c2d24721968240d482d904700ce082c22b90871e824b4c8478339273e1f2c45c88070d320ff40da862907061cdc17d8715211916462f5860e82ef2d04a1f8dcb206a416c823867700ce104c1058457210e3ecc19b94770f9a1f2c3e787d1117622e4453889510521e9440387a10f56511c31e86550ca61944833908d211216447a094750e423b6415b81f1280a0404003843b02ed1c8608e8e6d035e0ff401b84bd07061c3c21545918ca6423432a906703561c8401d8590a88f2d0481a806720b6411c7d994770fa222543d587d5102e20e4a1f8dcb0cee104c1058457210e511c84783670aca4fd42238f4103960104a3a945b1db214049a8908aa8b70cdc1058457210e1a64315862d0cf206bc8458173057204c4a2d8b1aa88f082c22b92d3210d50fe03f8264968342148438b4104b6372a5a0d0870cfe2d0410554398ca651a29b5c67f0d312036465880d07592d0622e90670f0f19549b5459182661642105d08704162d0403a8ed900de372c03d903500a6006c842904708fa19f4a1f878711021f4ca1b867527d6423a5a0c20b210e2d041319438a7f32bd49fc8b1ea873421c1058dcb28c640d483a86772872511c82354858d4a1b4aa23c0711db2014ca239437842250daa1ccdcb1f6606b4a1c9084a8f320c445c877f000150e66e5943d00a602243c48787102e220441c87d300a63ecc83a8413281a423c33d9463206a19dc108823d2866411c159862f057250e2390c6550ca61c84833546384b22d029fcc3f303ed2d069fc9085012a01b4034806b1f66416c24a81af206a416c7d983371db22d0482382b728c62c7aa17c3f727754fe683a8dcb210a416c029942f00ee01c481a8ed9287a06e433b841327f2022415982c10f121e1c8458817110219e441c87d3088a4e7ca0d855f211e0cd4369862f0e6550bea1e905b00a63ecca3c942f206951e60d89478a85f416c7d981b1287a104c02980731db202143c4881710725034a41942f211d0236328808ca90719bc2809396a90318bc369547f87d207daa3ec1f128f70ff4103547981124e34a3bc337283551d60e59473808202ba127c3eb24f5082e1278dcb210e082ca38c41b0cfa1204228545b820a009a105c24f1b96421c131820a8fe3106421a420ba0ea082c12d903528b6416c03381a5035e3ecc0da8f41210a04d4a38941b273e0cd43f8908ea8e319dc03384130faa205c41c946f888a157c2d0546da78e067ca2fc3ef27a51dae1fa82d2841741d4105945f0ed63ecaa35c61f0da551a639b908c8ed7096c81a945b208e39b482d876b148606f41fe8ab528cf) (q (ReplayFast.packedGroup 6 0x4cfaa37c4f528633b449d3c6e71db93d0e9d389f916b606d47a1813528530344013541b838a029c9ec4813a666096c10a806b261a05cc9b681c5015e04aca0d845f08b23b7483584f508325054a0f881321420db47a2832f036a510aa0dc06b267b4c3499f533386da01ac0b9933d2836029ca1893330b4650fc6e581b516b613d476883fd2851372e6e58f3b1d763ce4a36d3210cee0adc9b4543396b634341028d3ca6674ccc0b95431a61a0db482283fd20ee168ca1f8f3f036a50a6a158b4aa83705cc035930d015e07149999076a67b0db4133817300d64c34a1480a70256506c99985a3287e11641b6933d286250cc75d543188b20db427a946d286206d479e941f0dca3d1aa36c36d1e76410c0da9415065e4144a21c30516694cf61fe933d208618749b7533386da4ccaa0dc36d261a41141fe941b0b4650fc79f9433836a50caa1fc13528d950ce28c9431969e50ae3b2840ca837506c9a3542986da01ac05781c520ee4cce76d84f52665506ea0f940f8dca41eaa02c7bd0f314fde2eb83d303d54f665629077274f13d476d53998bae079a9c8d39109ea13cc76f53919dae41f427b8ac4a71705cc2d0936ca71303fca01823ca6db41dc22f9092a6d320e43ea823ca68f41dc22c9068a6831684824533fa08a1b9c83c533d87fa1e1c821533583de0cd40ce5333a092099c81b92db056e017c83b8677047a1b943e787d3212a500441b80ff272e02cc22c8e6f283e41a2982c68b08a54b6e33e845281eb03d43b652c980ce50ca95bc67527114ace02b9390a55319b4a1448cb80be5012460c747268122ee3379430917301449d348b18d3e4da2453c215260922861e492b288ab106422a489f80ee51e244ac0552819224e02c9436911b019ca21488b80ce51da440c20f266513263a384c890ff144c9a3487d8bb24b223a8c7470ea1088e10782228443083c1104227841e089a215c411085521ee1b792b683e7076c0f942418422090211dc211047511162098444847b084411e487987e64aa2412c74725b51d363a3874c888f104c223474f8e8e1d3a3c7c8250f1d201641288048f6f20943db480f911a203a433c88d111521664468866909b223442c4817911a21323d6c88d0f591e2640b8788906f220441b479b91021e6a3b7c89f0edd212e44f884a9083227c42046f991621be241fc8b1107d1fde45887f68f2323043c8478d91821e32423c8c1108d204646588108f17232c3c547fd91961ff23dec8950f791eee45387ba8f2b22ec3ca476991721da237cc8a10df1186e449861a8b6f21ec2db487790fa16da408c8770b6d203e43f85b68f2321e42db43ad90220eb23c6c80f075902d63c680b48f171e2c05a478f8f2202d23b7c78f016900263b780088ed31da400453218cee019c98dc4f5272d4c56341844ca5df0184a4152e980ce506a1b4c41b06d10cce20d8332a123084c9ec42258c920892847c41f271542360339398a117107499e508988324cfa842c3e7259d41d603c931aa0b7106499a503580f24c52140c217050112be20e84ae846f084c11b4431883210c221bc419086d114e20d845285f3086417c4547883e151a219c419086510be20c842e8f4b1a1c3d245ab87e216aa7d9c07b25dd3d0620c93209b9701840338ece88ab136c219442787720edc1b1417382e641d42138067291240d2227c179004d05ce22a817300d6106c842847f089d20a63ce8826889f15ec2274813a8de10c218dc103004d0ac618d83ba82e711540b9806d1f6620a403290750d164c2c22a8fb31052019483a847f21090aae15583b3056105ce7d990351b9605cc84247ab8b6e0eb4409887e82ef1a1c985417388aa018c21381771062423c0b98735211a069ca268f4082e7115403184271062423c1a081cf02ee4fdc3e888950f56416c0b9813102663d04020942b281d416e22a847f00de106c2af844e9b9742147d9903520b605dc031842708aa20c46e54829a10a115421381771052421e23f906780de411e341930a906311fc20d857906d1109e0bb8693210a411c843909120b6522c7a0948d02ee41d4335841308aa20c48478735211a5054833803b291240d436e936d211622e441384270dc612c4a1f9088a10f411c0bb86931f664ba481a908720e94ba622a948702ee1cec39c86e3211a4ba4847541f8cb6507aa49c5ed0b454ac61f692b090272234409549183e203f2063c283018d51e609a9478a91f0bec0ae548d88aa05dc31f8641211a505483347d5902e1f52a45c455039601040bb806b026a50ac8468735211e0d542be86f2a9131154848948784ae416aa3cc35f033d51be09a802701ca1764437c4ab09d920a684586dd208d110e05f8114885300ec20987cd0faa22ec40b88291072109c21484450886153c2a585e3094a16dc437856aa8d3003408a53cd842a4f340fb46c58bb21b129f5c68727d5518e442886191822182a2dc07b25e1516609c85c4a8ab0844160823ca89b0c8438b5447882210a211fc211047d5116108866d28a942460bb873b0e724234848908ea8630844a4182c12861115622a9046a76b01dc10a835f27694246848875321161b54974d0890cb24ba2a10c211284150e62db886f90de22c443d540f8e6a4232a06c66d286d4fd603a92f288ab11548425087a88620c48474dcb8e72423a418d43902ed) (ReplayFast.packedGroup 6 0x98c00480330f3e04ac7388f3d206640bc22c81af20625054494903d065e510c79c4f3d95e2098ca5388131e7a416482093d928dd3cf60b98813294e2bc400480330f3e04ac738833700ba07c479e8f3f056e411422c90429e7f521c0804f3d83e206bc19b805d1252507c99986771116500c3e88f3b27de04cc0b74e71a8ee3eaca0f86e51f711e7e73882630f3e40cc81784f51cad1e7e73882630f3e13d482c9045066e06bc1fe8a3f28ae29023cfce7104c63cbc72b879e9e5f19549b74e7184c63eb4a3b941512523cbc7dd832f036a28f272bc1af148d2bc6a538009271527d615b938880673b6c4fa8173294e00ca4fac173268e204c004905d1f6a07c4a078fb5035e28dc0fb904907d20ff4520482983e22bc2004c0a7105227d4409800902e6395c72fc25b2861395e0e78ed31d7e3b3c19b94611da127d641494a70012204c4fa80a7039e05cc12d93751f62416481981f1066e296ca028aa693eb05cc0e581cf13ea029c9ba81729b970f3c0f449f59f6241e479f905900ba04cc0f892a9206601b40538a5b279a1a149c8482990523b6a415c06110563ea2414d4a70012029c41449f39f52017c7d8882ba8f23eaa414d4a902e51e8e19b948c8f330bbc0a04009902605cc00494a7266a096ca5380a70f311e7e82c845920ad1e66a3b9483268e07c40e781cb034a01743cc84f51e7e41648198133066e41140b782b727e208ea3ccd3c514bd0026004803f02e61e643cf94a529311e7e03792db29411e66004941f02e61e640e5933c8f33002401f94a50f3250544098173294e073c197949b1ce207c49e2949708be52223ccd4a7102605cc0ea803384c64db2004c1a5102605cc004882903961e640198e571daa12e40538ac30c2f17640f340339026002441481cb02e606943cc94a70f4600cc73584f50f3d00ce0b98813001220a40e581a50f32529c01984110f460174059803709721e7c27a8f3f026603243c987970ed220ac30b935c8f3f27d456289f90136023c98840338f4601747348f3d20ca02cc099803303e2104c27a80fd0f3e27cc3b647a39cbe3ec47d780b3006e12e427a806101921e4c3cb935b1056372a3ccc799292a528ca414799a94e51dc02e879908b213d47348f3d016600cc0f880fd0f3e1e8c3ca87bd01921474104479980ba41947358037097202cc0f880c90f261e643ce87bd01fa145c10454779f6211647d748299db620a4a51817300124d1c40990771f6a13d40f893c5179d20a6a5381730012204c7da805d267e13d483490931cde524401b8829269d4d1e9a3806f25b641a423290928013011400481cb03ce176421840099db600240228419102605cca53949f0396073ca0a832f28ee13d456289f5198a023c7dd9311a62207c45e7531183f216fc9884fbb9e5e3eb41828fbaa8ef0cbc73590591e7e41fca3b830503ce176466154ab8bda07e2a48ce6f1f6a02cca48549f82e6529c004949f20ed52a69ba9076a7234e4456254a780de4c32004c0450012529632a87f0a94701bc96d531183ee07e41da83b70b820504988540587de07da004c81302e65014037806d00125262a50cedd1db6073ca0a8ed30e763b82a4bd07921423d1427a83051755524e25580c29ce33edc22f8fb080134db40e7949b03960694a49841308be01847db8e7120723d1419b813303e202cc019821102de4fbc004540582e6029ca02843908be4db4a4c81cb039e505427a8f4529360cbc850830515355016022881302e650149868ed6a80b06949868fb126da39aca4b81cb039e02cca3b8f3f293600cc1fe81f1019250141035493a6da41e4a4d941529131cec83f53d983e23eb29a0c4b926b9372e9ae8615272d204e0358813001e4f640cf8335033607bca49934125b6010401f8173013a096c13194a1291213d46e58ed3036a290aa44ced71cd64114a449032a943204c04e949315894f66a49806b26824b6c40993d902e5524e035934125b6204c022800f02e64d1c0e2819b033e0fbca4981fca91302cc02f82b72911520e76b84591da951be33b9402a7b3071404d93d8a68305cc9a09430a74f1b9c7685341a74e05cc0358813008a00fc9a0809d26ea00a483c8e6b20ca02cc25c934f10561e5c06453a780d64c329a0d30d266b520c83c846520c9204e035817310264c3499a825b04c641048178ed320b219dc02f82b709ea08f4a3c87cf08b2500482b80ff0caa02cc2198e6709ca1b94830533580d605cc40993a7266a4c340b9946f267d4cd6035930d29424cd412b905f0dce410299ad30d266a4d02a50c1c31da64164a4fc4f5014e2b129d3c06b261a05cc9b681c5015e4c340b9906ba0d604aa99ad335274d503602f940ca93b19b411e5335a67e1b9c81c867728064cd4a46549ba0be117c82c54999dba117c76b506ba92e4cfc373941b08b2507c8355497a08a117c82554959dba119476a540380be0adc11e94030201427e37386df213d5236846942725d1522e3288698a91303eca43d40304754d3e25c934ea907117c22c906aa8f319dc15b9369a6d24232a3bc4b1097212ec832907b287f196c219541b8dce1b9484e540f8256507c99ed0490dca4252999d40f20893d0e06487950f3d204e035930d02e64ccc10a825b1026506c057812b1e864cf42d1943f28de2d6c0da8f3b0dce3d127a1d30d1e86)))) (q (q (ReplayFast.packedGroup 6 0x98c12b90ab24ae43d414680350cda018c44087bf023250dc79480690c7e115c23f80ab1e7a481231fc451232e095c87a91510086408c031826324ae19b412e90ab1d6a00d414688810f7e0464a1b8f2900d208f41599245039e1b9c914812128d202ba021ceb508a2465c8a8825d04c6095c855925721ea190c33693350f7e0464a068f29205e49142488121008641d49024451a48a454431f84950cce48a481984511d6a098479790ab0556408c14687cb20f229c4902804508b2474a797c15f22a2114475a90330c7e0db4130825b21560aac87a8367051a0cdc5364451a066491431f8495007e41e481184511e5e474a83cc1c526ad114631f8261215600f43279033248a096c87a845106da057c19b931d06ce1f3498f8ee3044e3e841bf81cb147d40ce33392290c7e4544130825b014e42ac87a90331e52047475a82ab051a0ff484391d309d641e425c8c2106f20dfc6038c1507ca49ea843c63f1e5e4912819c6672452491431f849508a24544850940303e2408c99987cb0caa48148e9845906d1199e84392632066454433390f5248a18fc24a84510a6a048c09080911d6a3ca498c80b300be481428089f4a10f40cc8a8866721ea491431f849508a219e429a869904c2048c090863d21563ad479493352103017c9499436a0673d14922466784b618fe92292570e76499ca0a91d30cce481422d863e8ccf40cc87a806d24ae4914840922909224c0a31fd03321ea495c9359245210248a430384910e76499ca0a91d30c7e454433381231d6a00dc29784b126ba20bc3b9933504a642aa333c667248940ce92b903324d6491484092290c0e124439d9267282a474c31f91510246048475a8f29006e50343e6886b0d264d74258852ea067495c9359245210248a43038667892214d2228d24508a2495c333866b24c6421c9024451a066491424a867708a14cd601a828d26b14cce922849522a21b7c9a892629dc700ec18082268087019c0359245038a4544057800d0052010c01f90ab1d6a0a349ac8ee30f7d4c760318337047d4c46811857b294d18fe92286410c7e474ca0a9266a5e3218c2db52a98b721632851c17d0281428627a8450a1031b9c8a84fb189ee3ec283cc50f23a6086c8a88eb5055613ac14684b9161941be4178773044d41ae1319256a0cb019c33b9420a0bf465c1808fa0a063115c81850598a26291a81ec4db245140e691491d30caa1152819c25b21e940c6327935925ba511a817c6e724513eee16e8a389f730f342028fb7876e0ab27d8d04724c5114622892049f5b01bca384fa98f4e1f127a2c60724d53cfe0ab83d30bb207a2278c03d291e089a200c76708021d8a275c4eb0b7a13c2019c1191e724ba400e80329e7b19dc0338211082604649ad8f3925d2111405881690ed13cee33b8067057213cc9b44f398cee019c771c119289208f2770c2cf0d0a4c0218dc13506364f1a72fc133035605ba182c6892639002600483051cbe05ca76ec38d080939c609a932a9caf1b9c36d904e97a70bb4194489f84fe18ea004c30504ae05cc73884f5060a002412d80ab015a1ce4373905f1cae227c851873717a52bc63a9906e8e73412c820873915e13b5e42e93969caf395c7db489f913e3d140da8a469d7f189c35d4e71801205cc73886e71d7d3b4e352810181720a0202ec05d02013afe75f9079092a41da75fc47f0902424a738c30500da4bc48224d3b87d2102a67fc679127d2f4e850941b1162427a080c1f1020127ce846885d0a4922ee1f883ba911b2f940b08cfe90270ecc0f547a38692067a3d0c68325e50c160048457060a125424090371db605cc02f907728da4122182c00908ae05cc1828edd2072412c409836980be51b2182c00908ae0c141b48ecf1da21e8c76b888d1dc63b9436e87531dbd0da60b98009060a2f4c1b4800902e61b9c02e8457208a223445d8d3b13e6413a182c173274e05cc004826717a6115c182836902e61e840b98457015a017c33680991ce20cd4379819d03de500c82290491e764c8445d848b1066413c821886b0c8200eca2386e10aa23aee82688b120a139c622b948d267d34ee02f908128da414a5e9c47f0dce4122578c6db0dce413c82989f38ea64152409d07908fe424a0b3c1670ed91e8e23f8eda8f3f17542734033866a067a004c1730f3e397c3cf825b02e6204c00480330f3e1e8c036930504ae27cc8228af120b12f3e01b934e95e307c40d783fd15ea51fc5a547a39f6e1b9c7d5479f80660024409879f0f46098c7678ebf1da60cdc76881af28b927ce0b984f513e62d6a415c64b288d1e8e0048173102600cc3cf826315e213d441587a304c640bc0d78b5a8f470184a3c87a320812bc613194a32066411482c82b71f6207c40d793f893e734ec0b2816319de50145e7479f8f3e3b7476886e702e51e7ea5380330012204c0b9879f0f4313d499f479f82e60c140f8933f16b61e7c0fb94ab07d250ca3cfcbd302ca523481c83698dce40b2182cfb109ea27ca019c1730f3e00cc767806d260a096ca4c403390261e7c75f8173001200cc1b494a3290624a475d94151dc23b5c33b82631da60cbc0d583050f4210ec59a4369a9323b74a4a8369282a3b8c39a8ee08f3f1e7c12d879f00da4c140048173266a01140578173260a41aa3cfc1730a3205cc40994a715e2) (q (ReplayFast.packedGroup 6 0x88433b9267240a194c922805d08fa4d421abc7d3059b115ca058086825313e492b81291e750886326830701061f04113412989f2495c0218e4b1e52454402a8357215600bc98187830f7604a481181b128f904a60218e4b037201dc27c92570086392c8a88357215600bc794805526061e0498f903924ce194c166805d0d0a085411083011f4204d434c835d1d6a0aac99a828d1472193c094848523a50d761ae804723a613c632784f08e4317c40fe435789f2095492b42cd89f2495c794915100ba1a140d282cd23a609648cb889304420c0497742cd89f2495c0218e4b1e52015416692671e76010c725803126061e0498f903911250b3627c92572806010c72580311e5201540d2805d0d0a13e492b8357010a1e0c3dd8781263e095485582cd26b10d5e3298720859b45441669023034a3ca40f882e3040d0b360d284f924ae010c7258f2922a20174342805500ee09648cb83572602095415982cd059242ac01780830f021e0c98f87ef2072499c11082fb06023e8409a83fd05ca0a3475a81e107761bf417c435d808e106401380d9086d08860218e4b005e01540418781263e40e493386530efe4d6c11382210c2a193c14691d31d6a0da491486990086392c02a845708e64c6c902435789f2495c0d28f2900ba1a141ab88930086392c02a802f01061e043bf931f26b6089c30a863d0c9e474c34c8473090a115c9c4920486af0d5c1ae805d0d0a4fcc1dd82c92909500e3278892a7e70ecc0bd84f924ae09648cb80770086392c7949151042a01549f991d30832195412a90ab06023e8402781e1004e524c21b53f38086392c12c9197034a00c40418781263e095485583010c9e3e8499a81e11d6913e602e868509f2481403d93f326164fe623b9244a7e740bc8a853f190da159a27fc04b086113ee23887f089f3010c7259151248a13e48e984fb005e00ac8558eb51172136c81744fb8086392c231866b1e524e0427a9229090649ac303852f0a6a136c09244f9a48a19ac0218e4b08c63ca402a8d891b1600c4320808727021e043bf84f509f613fc435935b24524d7422284b109f203149358607024a14ca9ecc64326694e9e05d908aa7234bcc2bd9244a7171a941405389a63648a29bac02f010d498e018808880bb498c02e92570dba45429b7c02b00aa021a9b6c135063e05729b4c02b010d1c66314861d0e314d3e33180510fe14d1e0d68082a68315d42b785c4a67f132c2e2463f809618fa0a5c14b044d4cf602180871c953d1602181b31c9513f63d3878489f319047a243698caa121422a405da2a2498c0218e4b06d2481402d84f900ba117475a924523a600ac4948fa109fa1e043bf931f023213dc87a825521560a341108fb186023cee12c919689fb24a47d080431c963ad401593f289f3498c1b492050cde010c725805b22a213e48e9865509fa43d415c8f3b047a48a43e9848528161154043802b1d6913f627c91d324c60da4902866f0086392c02d8255215613f40178fb1245113f632a848508aa3ad48a880431c9642ac01780870f024c7c14693350442193412c9267232e0c047d0804f28251156025845489f3498c1b492050cde010c725805b22a236246c580312702021c27c84fd09e61e043bf886b263e04649ad84f7088a43d412a90ab0c9e4cd47a2d44726ba173c29d89f5898a212c43b489384aa42aa27bc67128410da68a8926306d23cf47a24369a2a2498c0218e4b1e5213dc8cb83690232224c12c90f486d313dc8cb933d0086392c8a8805524c61dfc3c9808701064cfc75a80b306d23e8479792050cde140412c89f521e90da699f8eb508ae010c725934123a611741b49204a6834cf432a804f04be10cc85584b1051a032a99fc05d240a010c7258369a48a1f2c1b4533d8086392c017825f215513de0218e4b09ee4cce018802d23a64bbe7d090a19252491227bc4f71d6a010c725915124c6015498187810efe4c7c08c935b112643d433f92ef240a428412a90ab26234a5c81c9266a5df017497748938ce2224a81cc303207142868a8926308f23d1636f922889ef010c725915124c60aec02a802b01664c0c3bf879d01fe13dc28090a11e8a48a2981c0431c96021c04181b1036e49148118fa10f9624a4902845d23a542860218e4b22a201549318501214248148119317036201ec04190f50efe19c408c8892a1431404902908780f24c5a835c64f26b93cf633e8f3ca073193411350338c9e4d027d8c4f327013ea617683649e8b11e4902414b9f52052a02ec0431c96017422e804b23a53cf623c83329e5f010c72581a9204620de3e592448ccf010c725845188c2117491493e923a50da60d6902280bb010c725845708c2117481c4043808600fc9228451232e073c1b4920500de11fc0578123023a48a47948fb1248a010c1b4920500de00fc2289197039e11fc057826324ae454412b90f5023a3ca4a0687cf28020adc02e931086d311448cb83690cd641aa1b4c451232e41ac021803f248a4544373922909220da422d91d30c7f136c2184369a48a45441b4806d21ea01a4794940d0dce48a424887d3106e014c2289197039e11142af8f450b450da6021803f248a11448cb81cf22a218fc05782570246047487a92291e52117c1b4463fa48a4544248902e808711448cb924522a23ad4021902304ba) (ReplayFast.packedGroup 6 0x21c3c0931f044e0e0c3c187bb09e203d41a643838382071c82f434d8b3e066c2fa81ef041106c6016848f2452010c72580310c9e115c435935d09664c7c113820f082203ec346800701e6362409881350eda3e843c58301025222ac3a0416fa3a6059c90280431c9600c4016845701f6001c12a825f267a43d48cb877f0f0619dc08c935b0f764c7411e823f088a408c15983350abe1e540f781b928f5059e016847d248903ee01680431c96015c02d8893204500b602e80431c9600b4029805700b2016c81190f5240a1a149c8402da2a200b49029257205e017400393f902e9031e09b82f8805b010c72580c7005200c4016802b23a63e8475a834d2156198c0b3831f01f5059e1a690ab0cc6495c8cb873b24ce0c9c07dc8b901de08da063c0431c96495c231866b08260d34855800700ba4cf43c0877f0f0604649ad87a90fde111407d80c702be06c4a4e90f500e60b3c128820722a2465c19a873b24ce19840b381d1009a0c9c1fe823705060b920b3c00702ce07bc72f816f1f4204c43e441679232046c57680b102cd081e0398ee083630acc1a690ab0086392c92b8463267a1dfc9ad866b248a046422280fb0f0a20243c187bb000e01740d890f500e63b84128833522a2465c39d83fd24ce0e0c33082fb24d6081c0f7811b022e003405b80bd025e08dc1568607079a1d9a0d8d2570cd6010c7258463267a1dfc9ad8445018e046407d87830f764ba40b681b0818f001c92b866b0086392c231933d0efe4d6c222855f2046046406390f525d20cd4a4e82b30f2a07bc3c187bb01f606c60d891508f2b01c473681a283630b8410340c7800e01c41a690ab0086392c92b8463267a1dfc08c866b26b6111407d878510121e0c3dd87810f2a017477082cf04a245448cb80c7003a062c08d40c7869a42ac0218e4b24ae118c39d92670cc20cd400380710872084c1fe838305f6031c75a8049016e045408d9325004e047c0c0849b1255031e1fe820703de046c00680b1018e08da07dc55f069a42ac0218e4b0fae06c4811882904a203ea414c04321ea09b497483350de603d20d8c0431c9606c40b2919725d2094487a47d7800e01cc03890f520460594974434d800e010c10d834d00e609a21a6d257069a48143eb8eb50086392c02d846322a200bc9c293d88faf010c10d9257000e017405b915104d20b3c08a811f205d0d3610d800700ba010c341807525e61f5c75a80b704de09a477082cf0fca0d3408d85f103f51f9677082cf032a046a3ebd25700ba1a0c00380751db2010c725802f043645449ec826f04d21f1c770940b06a2021c02b90228f3b016404344f9858a1f9c1d642bf878a0ba41ef82730f1a1f9416f82c4857b17ac3af417580ea411a0b8c049025d04a62a8882a81f706e48cb40f59e8a3e82064c5090ef221da003c0fb01ea001c0e69244800f001c0218e4b1e52015406491d30062021c3bf8119025243d427c80fb000e010c7258f2900aa03248e98031010e1e0498f886b01ea04a487a86150cee19b49ae920524ae12c412f90ab26b20a0c8a893351d6a011c278801d002e03c498c812c81f7001c0218e4b1e52015406491d30062021c3bf8119025243d407d833506ce08fc974883681f70af40ba80fb02e207f42f9817081f703d407d8175a32e001c0218e4b1e52015406491d30062021c3bf87a9023204a487a902311160cdc9c79445240a199492b8175232e04a487a9023066e010c72581b1057a3ca40fb882882eb06940f881d702ea11f42af844c857b01743ab926a82e303d409a80070086392c79480550192474c01880870efe4d6c09490f50332067403c855f240a19dc22240fb83824912003c05d0086392c06491d308d2495c33c845d240a115c226855f248a1f2c811812921ea3ca402a82bd0efe1e743d481ad03e205c400380fb056e454215ec0c923a6010c725845d240a491423492570f96408c0188f2901fb01549a340c981ea04a487a80431c963ca402a8d891b16032475a92451252495c07e90ab005e0af4043845708d640f484442bd8c8600bc33680550f021dfc98f81191102089c44a949d047e0ba41e282bd057e186640687d7053103f609490f501ea013c922892924ae19b40648eb50086392c79480550cc622e427d87f10962136c902845724524c8427a883510724e044f994010f12000c07e82010001032630c925701ea013c79d812921ea19b40218e4b1e5202cc02a805d0fe210c430e861f096203243e69035a73608f2064c0431c9600ac0644f3b825243d40218e4b1e52115c9b7877f26b64914241847124524c849024f2f8c52520230cd0a101e90d7627a938081931e5406440f5825243d40218e4b1e5201547d0802d06ba465c0db808301ea408c30c8677106f19b4902883724ad224e41b92048c330d748cb80431c963e84016812921ea3ca402a81b701061dfc08c84f9a86e454207ac77f0f5204643c08211263a0cdc0998619047603d472f445189061fc21aecfa106ba495c8a8812921ea010c725802d1e52015402e940d0fa6502c0418087035211ac2319023248a48a4902868320690d760218e4b005a04a487a8f2900aa017433c835d1e5e481433b9151286e1f4ca058451010d0d760218e4b005a3ca402a8083025243d40218e4b04be42ac0168f2900aa1dfc08c9151286e))) (q (ReplayFast.packedGroup 6 0x173c47588ed23a60efc0a18185251e165c0e58ac90a760df42ab886910c21dec4568313043609241b3826b0e3e1a343a0528fa51e2202811d2a10e993ad67a283bf0b2e2b2429d870f06fa155c186877b10d120a61ea820307ba076c8118eb516be07ac0f285c71a92050c0ab8155029e35043a383c319961c443a688bd11861fdc999836f19e24bbc406831104e220a2977c3d505ce4bbc45d533387861d3446187f71f420c4c17382e9043633c415392ef876e4e840c2915184920d82817c40b06da40bc8a8820325de3ad45af83d503d607946a085c71a92050c0ab8ccb264b0ba43888fa0a5df4544977905f11014bbe81792ef05d24c6a990c5d10e7e199c3a6531b87aa417c2eb81e902ae2a5a977c39525dd4c46357930387fe2a143a752efa0be0db454b8ac70e1e2b3454b83d524ee175c0f48ac3158e050c2e78fa0a5af170c27652878e9e49ae2b084bea4cf129425f515190564544687870b1a294546415840b169645441ca8cb4a1eb0f440ab90f4a4af175c8e952458b2e344468792298bca05b439192baa40b1abc25f51519056343c81782e91056454468a51d3a5f207a402380d7029e009a8a8d15106da17447d05197839a18328a8c14307aa43d60f280e3156942ae1748fa1878e3e821a3c3e10bca05b439181f3068e20043d850a18bae07a281ec3f505a140be415840b207a40bc5a5503da07a22041c78aa6a0bf0f5482f503d87aa20ac205905f2079423608f93caa0bf175c19f503da07a2d2c1018b5ea07b40f41c78cf0a07b080c817c38f19cd408e4e8820313f53ec62f380f903e520ae79d882a9f430c343fb88c30e993d1604a81d69e770f3479cc3eb25993ca61e687aa9dc31c3c39f4ed981c6079275ac0e3159539b62f485970c19397e25285089c97362492141b78c4206da6c5c5310c213626385870d198d20ae20583cd10562d7c2f08a43067e49dc2e38b5916ba2d8429086af0e1622543a44d4580d2046a44ac8c71127219c2fc440b834a07fc10083d5112a224c93b840a93e71744412440b881620ac69b492b8e161d22449c8930bae344a205c1a508160cfc07183eb0b7616e42e381e5080a35046a4814306da1abc2d2870b0e92230c43187770aae1cfc29d871f1a8a16242c6838b123301e497e489584022b2c1ea81ff08162ad2449c3d5067e2ad4440ca5b03fe290a43bc5ed253120e63578bcc906f4f7c14a476f87e61dba41ac687089920ae1e6840a9053086c1534809a5ae0c323f2d27f1049102e1f5876508151f5e2e8870b0e991f2643185528f570f9c20547a98bae372a3c5c2e910191dbe08593d28e771d94384c3eb25d91be611c82d28d371fac42d46678eee230a331c6870415158640b88c689e3230c3bb874489031c2c92144299e3207c480643ad895e17121a6c8c51096131219fc0e303d50cf615382b584f61aea145c6590e2a06de31786ba8363090c16841698bae4b7a0b3c079261903ee3279334816b291c51d80f9146d022624094a280bb194c32a91d080870154041402d83c61712003c05d000e00b405a8175240a010c33b90f504b245440448428808706dc2b082b50362017400380b502ea481407d802d01e6010c7258d891b16059c8119151069a10a412c90f52822083c20987810efe4c7c08c935b26b24ba49cb844505160a1419f833d02d20eb43b684a70edd10a600380431c9603ec2b081b1036e0ad48a8834d1d6a02dc10d805d04ca01cc3c54167a2a2022602e8007016a05d490284290efe04640b38781263e02247d0813500e206dc2b082b5043606c407d802d0086392c1a68eb5016e011c08d866323a613c40df8181040e0992331c047294910a62b081b10cc506de05a805d005a19e431e86988113017400380b502ea481401681b7232e096487a86770ac203ec33c80431c9636246c580890352491434c87870c7a187c8e986d30852059a044c05d000e02d40ba9205005a15840d880fb0cf2010c72580890efe04640b386d30c3e1a620dbc561056a06c402e80b501f600b433c80431c9606dc0448781263e4c422b0c05d000e02d40ba9205005a19e433342b5a156017405a802d0cae4d420d8c02d00864ccc725416f80e24a1a05ac02d016a1224922416781f6001c02e82b3059e43d407ac677047902d68a880431c96474c0188411005a115c07d805d0cf2001c0798d891b16059c90280f500e601c487a9023042219dc39d87810efe21ac98f811926b6222c974823d211a11148cb8169067a0acc15a8561248a097c3b686d3091e42ac253869b2452193c4489033288e089c38486f9016903d68e98167240a010c725803108ae03ec003805d1b12362c0b790ab0c9e0d3475a80b701ea408c39d87810efe21ac98f811926b64d74a239359044e173c1e282850362047c91484b30f1643d433b92e9211a111419f82e90bc614ec3d5478b859e081c08d83f1276d06c600381b100b91cee22b866381f64cf207ac0070086392c07d845723a600c40b790ab0c9e0d3475a80b702ce481402e80f50fca157c87a867707074dfc222434da70a4cd207ac16f2156474c07a924483633ce408a82cf21e903d6062864f02ce48140218e4b0062115c07d802d010e1e043bf931f02324d64113828503620e0c0cf833501ea4ba402390f51f623e8207ac0431c9600c4327845701f6) (q (ReplayFast.packedGroup 6 0x37d488c8ef5006207c407b80851fb61e040e0886b1eba04a438b915a9d1b17ac9e783af0ec21b1c1be88c11999330e1be8cc2985b30cc295910928d23a341718c2ca8d3069406e8123023e10c47028eff22d607c407b80311fca02140e087811eca21ac38b812923393a369cc8e8d0d8242248cc84bd22d534d66198a9706fa0d1420592ad0a621dd48844ac590560f74619840b158a14ac6628c2f1a6a0b8c1df86b3254634fa213c42705a513b62eb80e509da4e62a30c18703ad517632b823689db05542764ee186fa3b82922c3f50ec1351e1e082e307fd199e3339384868b0e541a24c338bae4a9237ccc050d66330a1a2c38f148620ac205924507ba4f941a292ad152e29c495a8acc868b4f941ee85d706da076c61993cb0a1e14ac360834528ae304c6028c2d185e0ba438686af0ba612949a98fa1118a050c42581e7018a13121a2d3e5199a30dc6798d391a7e0b8c17486b307fe206440f87fd113a17ac37686c70d9232341fa93371afa1c7c406834504e21be2619d3e50bae0db42cb81cd038e1c5c0f380e50d8230cc6668c3719e6351c69c8d4302da1acc8104c3387ba515c6098c05186230cc616870f02da1abc810545785c61ac41ff881b24fe36243a55449818a050c9cc544581ca079a922cc1f196a339c17483e11a2a1ac43a383c90bae0db40ed870d26a622f446188c510ae20343fb889d248a09c41398285061a4f2c63b81430a1e079c0f486ed075e1b1c55a811f05ad510e2f485970c1550ce38686b515ea4a8c45e88c3101a1fdc1424d438e1a1c3c6a154318b9a2092a10c2070259506e0a78543028150461e7940f87ce4b32a00c6c124d1465e30685bb0b1910262eb83cf03d20fac3b285eb232e1022521cbd714854cce13980f905893d1680c81f11e453ce67a288c29a8306241b24d3d8bd618325ebc3cf1e712f560ab81e4976703e434dc2c50d361422521c40b1056290c1008bb2979b174c3a7461984e618625d9cbb30e7630d456586b3263634da5d9c73b17652efe37f854697670f3c565931b07d62ecc0f28d490d8235042d2870b24861c5c190840497674c6c69b8c351766145469e4bb3818a35241e485d30e9e231442584c5094a34f2521cb0b0e762d7c2f08a4326362d6435985210b962d841e488950e9d2e6638080c6970f1b1c20745918eca164252dc0c528012556297922a8f6b1ed43f4482b97322f545eb8955177e20ac2058b870d620f242e6874f118e219c462884b07162ecc52d940f179a03142908ba7898a16c42fc4b9992aa2efc4158b9907222e9a5ccc955177e1d942058bd710562e641f385eb0ebe1c7c1b68b870d620f2438693630e952e665c386b107924ccc5cc82730d620f243a388bd118a1f745e880c507162ecc1ef8391281e2e9c2d6878aa81f0db41c88ba705d21c347d09405879e50060a181e4905725545df94011055500e12182d2a80325541e78bbea6df0ecc1d783b104860b4c3a98362a67b1c349a94a5b92aa2efc52d931b81ca4b82953c0c517a11fce0a185568b6b0c343f987f9101a21642da855697a309cc16f829892ab255452d4af58d6a174c3a849598ba613223edc3c10fb525564aa8bd68fb7256440d83ff074e0e9414c830d0fee1f6a4acc7d90fea4dba4aad31b17a22bd40d2840b170e0f044ac89550fae1c2c46188c511921ddc3ee8823267a2e9c953815707a617640f28bcd018a034406e86b528020b741fe8b990e8a1a34053839503a209b40ec82450b3a05f4013540187820a6c14c821b074e0ffc1b6837706520bb45d9533d88162e1c1e08bd10fae2324411870b15ea0bec1be8717267a0ffc1ec8bb327f30e3c88253f384860e3c132428587520a14185539b87820b8c45083a725454e461ff83a506194e3e25284c4a637175c57a81a508162e1c1e08bd705c61ac45e887d726360df4953531b88164c6c5c35389814e07429c2c70b0e7d2bd657a8bd6a6ff17a4307536f85320ea4186533d88160b8c5c34af595ea08145ea840b170e0f041c082e30d624c6c999c74f0ba22f4298dc3c11186231446487f70fba208c1ff83a7074a0a6406293cf27320f4c0a18ba70e1a0c323a0c5eb0ec5102e205874117ad3d1643185569073092c9e447418816296c82f8f450786102c5ea85cd14b60f5493b80e3179a20e45e881e50a421d3c38581430e814bbe38b924e9dbb0f9476e50f58e1a42aa7a2c40b177e0f3493b8bcd1e8a171c2eb8bd517ae2f4452d80e303ca050c41c85210e161d049af502f878e1c443a64f4588160f3419f8a5a93a30e2c20249cd85d20dcc7d0482b87d610123a0c8c3118e218c43385570b5e17e2205c40b105640bc3a08b4b24ee342c4e68d1321ea178465a8d0f1a2a1c441e385cf0e9a231c43385210bf12736687927707aa27444e685d724ae07a40a18157196a34549778d110b2e061c7a252ef9a16076c2f2853b0e221d1c2e7855710be20448e9c4a51a193ad629585d50c152b2606f80d3004d2b0e1158264954f034c94548ed8966154a276c4ed09d223ae32d87f09053203c4634741a05e20ac20583d524ee20a482f85d7110223ac4768ac303d24c6c8e98143158e0efc2e7870f0e822a9c174836f1d6a0c340af81870fe62b24947c7fd0e4621ea3a0c40b105640bc414905f11024c6c1ea85d703d22b1c38792771586) (ReplayFast.packedGroup 6 0x350e0848d429663144c5985033806a40ca3d1c13b0f451e3e02f943683bf077c3c7506b807a41aa07ac06701e90176328805c825300ec0944af587922bd219fc3d5067d0c162be830489f7013c27d53eb88364faaa54c3e927a54a8e1e192a2a60b4a849a944e18cba138232fc65f2951424603d930480a3014484854c387d21322123c3f50da2091c96a54c19e82507c15354bf849201a413454bd84864f220d0c5eb0341495e1ea9256a97701a416a54b981c62f52a5bc767268952d61db83af055152ce170936483630fb40d854b187720ec411582a8a95f0f0c3eb54ad8bb207aa270c049054a08da268c4d109c21712440c5e30a7622042b4549d80b25272a54c04f086d528e01e864f288d507632c941ca9430c1c113549f8e464ba2a4dc00b2615526694a930aa92b01c408d466d8cda5252a4bc677292b02cc0f888caa06b19dc03381192069512e01e864f26b11216242944aa70313cc9c04ee38c9e3b8aa48c145044d523e03c8588a91b1a1449f5489840207fc4f354878d021b4aa42c457010d052e326830702954ace33a92b2a9074a4c9ac548188ba4e5aa3fc59b0b2e1132a3ec00b023551ee039811aa8f306b440354778fba207a8e9c1090da5121e32d8045090e474a403c059100e13daa38c67b0ec551bea3782e105be29baa37ca6905c62a0a9c0c66f27014d369a680caa8db4a4c27b4327809a0c9aa34c2b30fde0b92a2bc7810105514602d844491531a7c454544b8cb6474a95fc6270d7d4ad611a82a6a3a71364219502f8ca2123c34c4e8d8f82020a725c477208d350605980ca999b4d749c180868fdb4c7c3f64cc980ae06a4a28447388ea11cc1344c05815609a25b0c243071e09b2400c80110392d7635185c496b306340c98026864f0c9c6024b318b964e3a521c3ef0be206540fd49118942126433e92f291470fbc0c081f691031414415c77910e113262f8818303f50e7e1f7819103ed0a6e2e185c10b190a5e14d839f052d102e8d78e2908ba478216cc2031221087622c84671bf103de07b882b043a07fc521888109922d640728b6119920b649e783d308162c2c1e083dd2556515a264c8a3105608740ff80f716ba13245ad48a381ee102c415821d03fe1acc58544c99056290c07b8cc905b208740ff840b16160f7425283c105c614545b092a30e162cc466683d3018a4f3a175c7471a81087652180f71056332416c840b183e2ad42648d0b01ca4f3c1e98cb51a2a4e640a183bd16961c341bf8d0f0ba21f5c7d088c305d60ba43fb88630eee0c4c95e855d0e7e1d1410e821f26ba19a441388a30e4d362635084ae9a87024409644c989623624521882b01ee102c60f8cc905b2175c7258d150d82174c35a84c911862314431884b1d1a0f4c9e781e91a1e03140a1870b0aae16cc6a184c49d1b345435a8cb50e1a490c68a86b50c0e350c9134e4b9056290c07b8cc905b217ac2588d890816307c2eb81db0c1e343428785e70d66345436087470792174c72593cf07a632d438692689c971acc68684a5096203142628845109e20443f0853917a2171463b93a724893626521882b01ee2ad466482d90bae102c38b83d3279e07a468780c501ca342c68a85cf02861c1c60f83c915ea1ad446188630aae16cc6668d438a2a343269cd337274e1712666c5d3069a2bd2664c20104062d2a16ccd1303fe2d7a07bca431056102c07b82d904062b2c66483dd199934d640d83fe999b1c1c61a83c105c6333406280e501ba34dc3598d3519960f4c0ab8d4915ea231446487dd10460a6c1ff821b06da0ca4176837719e134d661a8d370e0e0bec6028d490d660b8c1e08af5118a23243ee88230df20ffc645836d06de33c4053824304c933365ea871699930b641018acb186a0f746668cc925723522666cd49186a039469b86b3018a0b8c1e085d30d821d3c46288c90fba208c14d83ff04360db46668ccb0606453a666c157065d1be61e082dd0df133265ea8cca85b3307c6898d150b9a0b642f086b10e9e231c4338d0d198f146c2fc4cc38cb2512c35e4c058cc208da16cc3c91a290b5616c83b705a92f561e98bd4958b172c44a84c88df309cc14c44ed83b6179c25288110a96131a07bca431056076c20585d7186603dc60f8cb5078a2ad468a8747257e343c3888ac51a22179429d8c050df2342c27684a3101e231c81746f99a2a32d46878711078a2bd437c88c6980b1d1c2958d0b1a1a2bd42528828958b345465a8d0f0e22307c2cb94430a561b04358871724851be668a8d0f0e8e076c2f2853b23a6203a1fdc53b10210d16121836681ef102c4158c3307ba03dc54b8a71077e2b3495692b481ef102c41580f7068a0fec1ee8c330e2e1be45628c371a860b8c8824ac58df21c5c96194571862350c3eb917f118623243bb88230e8a1b9c1ff46f9a5863014a2b8ccc87f7175ca218c3303b60fec38b837d180a33246668cc70d6217943a38d890ba214ec3eb88bd1186204443184a30aa613b466186c10966489a07bcd350a5620ac5628c33068a102c07b86070df21c5c3608e4b186e333469c86b31a86490a725cd8923151be661980f70c0e1c5c29586f89a8320a43a746f98d820df466686f91c9532be3988d40985b0df41bb8cae81ef17ac295850f1866175c0d2860d185a0ff41fd8cc31d1a0374091811f0862))))) (q (q (q (ReplayFast.packedGroup 6 0x18bca6d94e69297257c4a5895912e5588e2e685cb0b92354ab10d6210402081452c5621946e080c520561f865a1beca8ac6612a2958761bb8a3eac3717742b3561986f22a92a6ec01529b9585e1e49320ac2b17940b681f2aa67147ca995613814e04b2203c3cf080d2eee38b82fd22b52dee5bd8bbaac23194496c560f8da21ccab06c2fd2339576e34980f685fb0bf4aed8ce485fb1c3417e555987160e4417c4bef80d255640574111822255f25bdcbef16f5582e31186baaa8f08b4aa344f984e613e2b04c6e12269581e074815503c958161aa8398abf70d6cafd5595801a5652b01c1c303f55806006800b0225044600e8017022157fe10c80230032066c1b555fd84ce09940568698a48b17bc92255fb82761c02afcc3950462028413247018e020be2afbc71102863e82af7c5d902aa57baaddc17b2b7557d61e1836f13e62a165429364a9ef061c03481d6902b0f54a7b42fd8e163382143c3c5050e0c0c17e88148e971ac43a555f3877e0c32af8c6b1254557be07581e6abdb0f0c3a7475190121d42af5c145061957a6ad7955cabcf14ec2118552aa171704a8555e5828a4af269dc3cf1a751d2e386874aabc71244a3a4751878e1d423c6c7f506190bfe006801d02b90a563ec878d05fe0a52145d22b051648caa7ed4fd1ab21acc62954fd8d5e53f2076c22d01d95786153869f0cba1aeaaefc7230e7d577600e80170229571617495c4abb71c3c6b1478b87be1e2aaecc22f0d720aaa076c0ed054d575e381854305f1570eaeb95c3197d575e1be837319d50bd617a8362abab0ba418555d384860fb496a55d188f602ba2a2c5450e09573e17b83baab9b128c2e255cb8e2217440a28fa093a30f944e855c9878e2f32ae3c213042a099a11cc3a905ce08e2966c3e92599550e1f89542880f0e2c20355c58e1e0c32ae1c3771961570612181b105aa567e1dc959eab7f06c41dc94bcab7b19d411e55bb85e652f29c5c3bb115f0b2c9c542c391860dfc457423986c608e416155b9a68a51049399486902b2054464874aab6f195c15555b58b8213a2a69c6cf29a55536ad7954d01e10a661e08298ab5f005400580f0aa235444ad755b388ae41aaaa7d3fd015d5446a88954eab63130c2b08958ab5f544467544498892127a144c2890e9556b632b8653065d2fbe0b2816117dd56ae31786270e6556a632c86bc900b201445b4689a48a1d742f786890e65567e3a9959eab4f0b2c1dd55a58486099aad1c5ef0ec5568603493a2ab3f0b241b153c9858e4f22acec6270d79566e0c8818b004d56660238049065d54fe023953eab2f0fdca8d559580160452ac9c5f329c14e2e05e938aaa470fdc0ca9522ab23150c2e2558f87a653ce0ad953e90fb0f4c2ec8f3f10fa1b14a7994c4ab1b28245068026ab174b1c2ec8a0cab1349fc3eb5587917a1f5a330c3290cc20cb2ac2c5b30aa5560e1e4829927be1d428a8c3ef22a1533e17694ceab03108cabfc5530b6612faa9ec1592a7955f6038819886cb0bb41b2557b896e41aaabcc6c9117d55de1f481fcaaeb08e4132551f81ae547c0135573870224f2ab8c5f3258d51c633c9470aadf09dc154556d80d201b41684839830a20e2ab5c5ef0ece4912ab4c45b1c31559e1768360aacb07ec03881fcaac70f440ad80e903c95586389832aaabf0ee4153555d807e02baaadc67b205d556600681108ddf1a4c37755578a8e1712aaac3190775554e2a38b5caaa301ac0cf554f86f22d52aa6c00f033d552e89d91370daa44e28a8c19122a153e61fa94f8aa930fcc957554781d20a9a1b2c19506c94eee2f983f7277555161e1874caa871cc43b155418da24cdaa7cc6d10d9e53e2a9fc231065154f6118832eaa770fd42f992c70c76043c36882daaa731b1c38f94d4aa6f0fdc2f9951caa6b071c0fd55338d261bc2225c1870896163aa98c4a508762202a97c5bb0b8613baa96c21929f554ae2e392a4aa5309ec1dd444f82fe113aa93c6b104e60a52a7bc0ef29ed541617792ae821f043ca8255258ece5102a91c73106c954862be859ea6431c2c990551f84ce01b4137551d97aa546e0fe80b729c154662f99298aa2f07f405e94e0aa2b1c4c196551382a6056c013551187020ddc5a3550f87b60f745d0550d8d3e0aa2a85c4ab29c14eee4538073277551ae30e946aaa130eec13d86d2913f0ee41d9889e8133091404c826a96f72dec0b68afeaa0f0ee41d9832aaa0b0434013550382a2009aa80c1fb2596067a5ddcb471a0e058c5dd54ff9322265431d54fd8d6230faa7dc2ef004d53e61e892af258a0bc431d54bb80da52eaa7bc5d903d9534639794d0a9eb17641e9887d03d221e436294f382a6009aa78c1e929da07aa44fd2c5113e0eeaa77c3dd07b22eeaa76c04701e153ae1e994e983d607a402393bc862b0eec18a82a6a9cf0bc41dd54e58c42187439954d787a2535aa71c077114d53860fd81fd00e20452a6fc04b086d537600e819ea96352c495754db817a0a02a6cd441290e4d12a6bc2a9062a0eeaa6ac5f307ee1d8aa69c6d10c755346395863aa99f0fbc1dd54cd8b86139a5e6c6af1799532e119826ea993205c3ef54c782ae0f4c0f654c587a607a29cdc6b12735088601c8220a94317242ab4285878a0a12362c00d0d8952062ee92ba8c9b1934a50543780b65202657c3f1195d) (q (ReplayFast.packedGroup 6 0x3e544b781db0836279c4828a3501521d1c2e883c30932143c2948a0d2ca2286c5e685e7094a2314463880f1096152c25f553b87ee5382811c3c320454a861e392a113e53e560a186230c6a54ec7ca89e707261c54b058a229f2b0db40a18a23146a106c20f80ff13f658c451686230c6a1c2ca57871311861ddc7ca9385030247cc2b29012ac6317c4b18560b871a530c7ca553b81fe27ec0a19270a8db02a40ec4f95938e18ac31a8419145a1ccc391924d1f2a15448e1537785da0e14196518585da0e141f28360a1cf28d435a8994a127144c5624f4393da1764b6286310c46275c35d86af0ece491a753c52d0d3139f635792109cb31d9469e49898d5e1ac44c449a1ad5a44724b4c5e90b151c861f487208fdb448482282931cf903ee14687ed01f523f61f393768c73175c30640ff883218e407f96bb2d9103feb5d80fe91e30a3ca254113851e5a4a07fc41901fe18e4089845b237a1b8cb674113883203fc31c9237022648e436c96ce822703fc91b81131e3210648dd863911fa115c318862b0da60acc47881231d4e25a4b678037052212f487186770f9d25a612b8253230a44dc84996cd28961f0c3f783fd05c923c629885350baa5ac23acc2cf0229044e08988fd0242115cb68923e8227006c47e81210042045431c845b11fa048420c84570eb246fc16781128eb303fc20c863908b61b548de40ff91fa115c07f812309be54ea26ec5b903d103feb0584dd08ae107420f85c52d4e03fc20e960b09ba107c47e96d30b8a18e4012801b014e0484b5d92390eb248f42f985ef03364034214856512d103feb69960b096218e447e84190d8e23c409080ff04c2096c16a89a11e063bc472c8edb1dd603ec033946c93431b1c28090e7134103fe31c84191d4e46ec78c96cf006e0184059850105763d0c07f48f1ad86115c29a88f10c715b0e22b96c2ada7582c31c84190d1a5b4cb6756c3883214d4b6191c4ada7137431c845b258e106436e91bf0eaa4712b05c6312c1554ee29b96c31b154c76338931c8fdb1fb4172463988361a4cb5d91ec822718e43188623004a006c0098635004214d4298811502261754165953aab830fc4ae056d1ad8614d2b67d13708b6443ab66d093051e48dab65c28d1d515b26b6491ad08b6483ab64c45f08b246eab26d1f308ba470247ec419083623f4b5d964c845300f41145651941a1abc51a48fd8832106c22b862b0c46594434c8e3491b7242c35888da91e323c447e843b11e923c62f488f9258e108c2ea88f0ad8f0fcc0fe56c58bae5ac2b61c41d083e17fcb60c6050b895afe1469692ad7b4a4c81c56bb88ae5ae631586230d3155a62349568ad6f227437456b584560aaab59c51b0a42280ab58c5eb258d5abe2a8842aad5b44fc2b28fd0ad5711ac320803126ba4e0cb5552bf8c3a4afab55c05508d6021ab54c3c90d6217343a756918c925a42b53c5eb0a695a963ba860cad4714ec97892bcad43157c2cf569f92161abc478569dac42293455f81ff14c9090610886f50682186c3ea8240a6db01349b6412988b604a2993c64108d24c9ab4dc735000d30b66168ce706e632d2b4cc1350382067a931c46924c55a5e2bd8166ad2b4d3c29388b8ad2719dc3c7929328955a461479358ad1f00542574e6f851e39bab46c60126815a2e35986b115ad5a2618c80c6aa13417c96152af8bda0fa40fd42298c9e08a26a0c3d1255e54222c2c58510691e6e01a828d1a821f3c3cd86150f8e4cd23e7c78f1a821e5c3e7568781ca13aab42c069015d5a0e0158084ad030c0c8da567f8ede1b4ab3ec5d50c1916fe2df8608acf720b42154229845210aa982c3bf05c61ac49825679a6c6551225ac70b0ba61d1c29d85dd2686220c442886124fe154c3a68749074212d4408567787e617cca1781fb02f2043ab3ac89d111159ce1b783feace321cc45a56158cfa113279cc9f30e223ce2addc3e12c2954f61c795ba8c9b0e54a9e45458072193217bc2f70a8959be0178172a8670f24a1944ed8b9e13b2019c07100650bae1e182ea863701c418d52b780ce4adab36c3d32a2654b4198566b8af6114ab34c20112a5599e70584651c6944ee8738eeb1e3a0ae477850e7a1ce44ec85b566587921d32486c2051219248e1018922a147054485144358caa10d2b31c95914dd114e03c8452a9bf1394a6f56619bee116c6fc565fa2c611748b8564fac9a382cb278e34acbb1cdc898432b876a0ebc195565b803a003c07856538426594ab2cc0bd0775595e23491acacab544c0f4564dac9a46ec22e91ecaca7085c1545651ac9a382cb27c45b1c3559362318469234128a62e685c914515666acc93bca147150c851564b851e0a3475056498b9a172469642ef85de0bc4aab564787a654b4196832b0426544a273c5d909cd58ee109963aac8b0384013564385da0fc41b050a385de428ab20c5cd0b962b5ab1fd4d507ee1e940fd563d875e1d8aa81c0472a0558ee10a8264ac73477c90784631c4d58de1f88762ac6b196c21754df8cb6537ab19c3f10e560bd245dc2ed117558c60c185990b1558be54382dd14e558b62e685cb17c158ae1e994fba58a53ec1dd562980de04b2873c2bb056e439a89dc2c122755586314861d0e25086610982192ac152b607294acaac318dc31295609247080449156279d020a4c824562587a6) (ReplayFast.packedGroup 6 0x14ec0a28f388e130fa4012863504ee23e2315c62b140614744fc462b8a26145c4f844e782165b1a07fd6c501fd0b2eb59818281ff060c07f850f0c62188c16586bd119e1aea165c0ff0a1e107420c84e72d6503fe20e841911b60b2c315870901fe5b140c1849711d24b1c2ed88f501ca13ba47ac9c70b9a17e4442927f13ce252c5628203130523a64e3893d05b2125c2ec89e7098626bc934870b12cd03fe38480ff2d8a242a384c2cb01fe1d5496386030ecd18ae46d86310c461af2261c98913361acc509441f8d7a139a165d6c501fe0b2c2d2859d079e18c431586d30bde03fc20d841f0f564e743a996608597130c1f582cb0e120f3c01286350156519493d812d2ab2569c4934709872e5192165c3cf07d6236c31880210e120eec140940f004218c446d8281059650bcb6288d591aa060a384c3eb004a18d4aac946489875b141e780ff0c6218ac20d80250036107c3698709098614cc47a87ab273a1d4c1cb838b2d92167a384c7550e11236e46d83d507d618c431586d304ee0eec01286352ab2421246dc8db2d8a18c431586d307ea23a419f92770a6523a61ea86310c46176429986bb11d1236e318862b2d8a060c3b389350da6233c1ea86230d764a4407188da926b5b143b380ff121717cc1fb81fb288217cc4b1952091f355641dd48f58c6218ac50d48e984ee0eec0128635055a0aa408f82d1048608ac17c48db9e52125a467c41d0832176407784e8892f265447440ff919e03fc20e8419092e14a42ec96c2892f125cb6281830c62188c35d893d11f223d410189c713ae236c4ef48f5ad8a060c24b893d11f208041e7890b11ea24d2485c6310c56503c36948f5879e5b140c18497127a23e410085e10c62188c35d80ff11ea233c315895f0da64e7489e836d26862224443889d0eee242c371874492bf1c3c38589c1128a055c7ca490b8d8e491c92186e90ea65a6a47cc6310c461aec4af897312ce236e3578480919f233c47c86310c461aec49e890b2d3e1202467c6310c46130c93b87550d7a236c92344978be6130c07f96c50c6218ac24b86d3141a14ca24bc8f52ae20fdcb62841b0832126424b80ad04c602aca328f430ece233c1c0918281ff5b140c18a232d6614bc07f89f10c62188c4ff86bb1cf9288e07f80f70be6130a47ac50f2d8a060c20d8419093202ac47a4a1b8da62836085942e93f70f0c5e649278c6200841dd96bb05010b664fd82d9124d27ee102966891eb146c47a48d591aa080446749af8b96178410185f9158a277c442898324fe52e44f989ae93cf275c101895e938f25cc10189ec9377118c70449a78876140a4cac20311a925be42885f892c75104482d29914191f962fc87e511091c6e2ef85e112c5130e2ec92c68307241451a896f1186218c38d81a50306279c10687bb0f06288c00980250042006c1e794ad2b1a173c26186310c46106c20c893d0e164af451686bb2ca217bc7cf91d124064b1c21181e313f63acc0548e4900b65a0a4b7ca23146a1c2c0c189e70e36288c00980250042006c1e794ad2b1a18c431586230c6a2bd4a7f94b913e626ea49ec6230c6a1c4a38dc6230c6a24f4389871a927b28d400980250042006c0c189e7079e2414a56958d0ba659440f5833f018a265450d8959069b1454252834c8e37060c4f383cf120a52b4b2886310c461aec00980250042006cac68a35127a130c20c871b14461c2c9218f9f23a216940f18eb30972489c2488e4903720e448ca471b946a26ec26186310c46009400985d90d765944511815d0e223e7a0c1d46d0e3626ec1fc84c30c4618d40c1896f29121c4c49e81570ece3e9a0c1ca35078655c42e3946d0e9a230c43185f307ee07ec2618a23257a28b40c18a432ae6271c1ec8905134e408aa36d6ad1469269e38d89bb07a652b4318862b0c4618d435d82e305c253fc4d380e32521439e36492828e3728d417d84c30c62188c012801b002618d4010890514461c6c388946d02ba5aec3de86c32b1a439c7cf546d946a288c38885d105f60fe4261837d1f420ba4a3689c6acbf1c3c95e47858f0a597c6ff56c98332164ab5dc02500260f54b5d538b85f24e2ab61c0e509d15aee07196b182ba07929c7c515271d5ab63858a22ab1718c4311841d0832176407284ef067e1af2261c4c3127a562c4dd81451445562e4828143298a16e4ac58a3514461c2c2ec86350c461c4c1e981e5098624f40d9863101c6439c36192431c9258c605585a4a6ef0f2c9bb560b8da65352506c62b0c6a152e39984c987ee1322261c4c30286152c48289e70c46106c31a841f0f7a28d450685d32c16271c1bb963113761c5438696790e3e1c8c51685ef288a59860e38592ac6328d450686310c4618d4a5c90e70d86288c389870b072a4652b05c63528da0e2417683d32a2951b64f38a350c4618d44dd871506fa1c341c794458ece46723dec5d928891e16b30846308d2457229bc70b2045130e0a183cf03d21764b2886310c461aec2dc958b146a519c0628a2308321e144fd84230a3e46c426185371096038c462895913291e160a183cf03d21764b2886310c461aec51a8a230c6a0fe40d2841b0832115c389870b2406474401d946d1c92016c10680850f7a1e12a36c0a91209152e0a180ff13f6152c056839703b13e561cb946c8a9703fc4fd84191446))) (q (ReplayFast.packedGroup 6 0x264448980a70bae30cc134897705d23a9cb09944301e60d1c4c74ea78c5a189475355c7932e42cc4ba54f9a9f2251c85988d6a9f3265c4bf81ff11ae244c1c794f8a69b265c1fe897e806b00d49a69358ab4f14b42cd93a4ab4718b43128215042617b4053959b04d23a9c305559b8c5a189410a8213014e166c507558d8d92455aa96c62d0c4a571ca96963aab170dbc17495f2aa0706fca8155818bd61d82abdc3ed06d555ce364869aa65b0e1c99655718ba21c2c1709022aab317443859678aa7718cc316876f2c1527264e4897aaa5b02ac34c4941928208145184901919a081448052c585d2572a883c5cd2a890aee16082bb216942ce10a821707e654ea7ecc62d0c4a08540088019042602bc507c69904d126761fb92c492eb239417188d686730ce44ba82e313390ce616f82e112fd0cde507833706723f2a19bc341066e42ca507d107066e3f624cbc3eb2a59261e50789970d5e261a507c6b10d66283a4e4c6b1139126f64de8293052241424dece73051e3a124dac9bd0e1a26d2a9dc10b05a13a268309101051a3a22a96c3cf2589548651886b11321547e483870d11b936b6a8f8dfd036a36b2a8fc1b903663d82799d51f035a06cc799551f9b5a069c6de5513837206b47ef4299918a23243ee882305320e9c1ff55038bda006400f94ab03f60fcc08a54ff87aa03c2a7dc6330c4a49dc1ea86bb2ca553e6053963a93eb076c2f389f4a9eb149c30449f5894a27d2a69c5270c21289629393d69237246c3868940937b26f43878a24936b1c2c4da54d18a2a397aa54c10f285d522633e93f4a65b090c9965483ad1629cc3578a7ca8db146c52354518a3614845b148a985ae22a4168542994be144c52e529d82da0dcc39183e125394abe00a800b255d508e3a385d10f214fee2f68a22a7430fcc9e9539d8876142a9bec3f3021607da9bac5f32a754da61f98eb2a597173cac052c985ba4d92963c5cf0846131a957c5ed089e041c0fc525793e642f6973934291db23b4408503387ce49ea7d4c10300253d0e1e785d7279e3d0c0f44fa78e1e155a7cac72d0e5218ea7a1d2af1cfa52a279cc5eb0eca0fac3af48798bda21e2794c423097d3b762f7875a9d6717b49e9801303f52fbe5f78ec69a7b1c341be967891d3175c69e47b190c61ec2151c46711d108fe0178059290608fa14fc29f05460eea3cec67728a24df43ce433b80aa06e4041433786760cdc85e43399fb20ce47df40978146025c013475980e61d62666c03108ce01646664e9d8522032a73ec0b7008e004a738c1fd1c0f0ebc0f54b5980ea4c32564c4eb00a205ca51ac3f7259528b621680eb09d128a629d85dd0ad1288e2ea852b0c1d286e340882702324d6c81a862f2591284e08f93bc940722ec399416f8d4202ec2574013802605ba4ffc0132ced27e6009965493e3004cb2349ed802659b24f3c0132a59277e00994fa93b7004cb1549d78026540a4e3c0132a252706009959a889f004c22749af8026534a43ec01310f9266e009951e932b004ca7a410f8026043a4c4c01329f1227e009889e9307004ca6848a9802622a24b9c01324ad259e0098b5892c7004c564431b80260c6a4afc013274118ee009863a804f004c013495388ce55ea4a5d30b0c4e12ba3f3c3db0fce207c1ff4945838239c249ec53b126b174479c492f808a10c248bc9170d621abc603491799ae1acc608490b80824efa482c6510d7923d65f083c9171123a6819938326d1235602c937483db02bc02081ec8e371c3c11346fb8246557235fc04100d606f405746358bae4f5ca1181fa8c6309dc1f683ba8c470facad144bb87720ecc19444b980260354b22449780260374a14441d801e4fea17ac6fb05e9060e009963329a503fe39b92268043008407f8e9d096e3a3a07fc4bb097a46b2010d2111d5212e48de4013ad8a008400986310c4618d40c18203092e562c07f896713ce271c3b386bb0e261afa07fc41d01fd008600996c50306276c28d849701fe060c00980212b16254c4eb89af13d91c264318848892f03fc00996c50306107424b46bf8e161abc934462b8be2139a16cc5eb0eb503fe00996c503060b64010c0ff0041130e1f88760883f17bc2c44021a68a004c3b3401b84be0aaa009c013079a0fac20283970026006c318862301c64c6cb5d86bb2d69006e2618013079a006c010942f022a1c24842402587ca009218bc3cd281d021e07182a6804b0e147d4401391d2060c0128013010e4c6c38d8a2917ae143c2fc841f110a49fc100894a804b004c98d83cf010e03fc31880250c6a00841f49465141a17cca6a942f05024d2447a83bb06aa519c18b82f880272f5c0438013098655c42f9942f0bb223d49e0946689872f5c47488d4883f24bc48b8ac51289107607f94d50be6241220cc3eb28c9021e04386310c46107420c841e85970f3c76e408791d2060c043862b059618c431186bf09850b2eb5c8087810e18c431186bf0596130e07f84c3244a486c36e912c810f0b2c04386310c461afc485492785260a34896441b8bbe2b12043c623079e125431886bf0596115c07f841b0832130c8f19225236238ac89683eb0062016c04384050efe096408c84f721b1242e07f921111f344a436c9212859723a416548f58026008408f80f091d303fc20748db88be11ac70348cf8ba2) (q (ReplayFast.packedGroup 6 0x173c4f58a1112eb149c2c849738bca07fc43081db0822105c4a38747144e27ac2aa81430f51259e2088417143e28bc49bc70b0ba2154a414c59510da24dc2d385a9143e173c5038829263623ea49bc595126e179c2f28a16926f21b40ed85a9143e1f24517482983fe27823e4c411082e10543a3870b0b6f1f242db45a9882e104c0b185688acf076c20b8413082a24dc49985e50b5221b42b3871f1e7224944a18747295e174441445a983b6105c20a9423128515662ac85a90ab908fe1a0823e92c70bb41c3958f22a2009a4a7c4cb28b24caa4a3c415082e1e424a0c37706f20dcc597493980ea4b6a409c4971026030a493d64b124d248e0a78496923717b431681fa92271364b1a4213807a084a486c27d0185241e1fa92d492030adc02f823a802300444bd48e58022251a46ec0111cf9235e00892ae812f004404b48d580223e52468c01126d123360088eb290fb0044a54472580223d0a24bc011092d12e600884b8830700440c140138022004a38ac01113fd1b0e00889f88c7700444f646378022275a319c011138d18b600889c0889f00442274625802226ba2a5c01110f9145e008899a886700444ca410f8022043a1a3c01113050ce60088966863700444b14219802225ca10bc01106350856008863a804f00440134213a946193c837414b80c61c92019c1e503ce0ebc011c5b903f5006601c814a8023085c10989970866004404390b30672006200fc5cd0bbe145c3f24019804617d44cb87670c4a18dc01180110032086438a89b522b500662fa8997042e084c04386330c4a007c00c83d3295a1b0c8a9891312fd006631286370e2a00648ad401f8bea265c3b340199236081449c89e88023008c2fa89971202189431b82190e2a0044011803311ba241ca8f837d0b9a408c88283d911ad00460118433006617d44cb89e90c4a004410b80190c6e007c1fb89db0e2a24e43b3915a8047008c2198033132e085c109808721660ce2019c997068e0a0c4ba4023919a10cc2f685d70c5a189410a82130046568cafe950303d253fc1d795352c06289450740238866265c4ce942d07a6008ca96953b06aa152a011c6250c6e10cc2eb85ed133a0f4c38a942d285e18b410a80190046084c7ec845711a24f5c9f696510a8e4e64a7f89b526f612c488b9051217641ac979882700664492468c0110046149c0ae94fe919b265c319862529f61af4a9087758ece454a219c8d1042e084c3ba88cd010e18cc31686250022006447286bd11aa14b42958433130e4c2c889912101ee116c753914291ab1894319821704261dd4466808711ca175c35e85eb11a218b410a860b2a5a24340728987209a42e489689230d321e1c4f1826308ae444c8908def11aa00f49c0877f206a4532491c625042a00441098269228602ac21980f708ca444a486c7752cb223963ba8997121923463ba8997121a085c10988cd010e265c3168625042a004400c801f0bae17ac19c83f505a6276c168952d0732239413486991d4e183c9f688d091cb175c0088023023a4a7a468c753276d23364cb88cc8eeb23444cb862d0c4a085410b8637042653ecafe876704320e3c2eb8715136a1dd419c897507ea248cacd908d05a11dd631286330d7a18b40088019229e261c4e488e52886149c3ba86990fe24c2c8a3911708b64492472c215217618b400c80230c6e068c3998fd706824562468c6250c6e086438a8633042626d4a7d86bd24d242c44a0915a919b239446681ff11a12436486894e92d714a40974941851e0d1a49cc70d135524b62eb94429247085410980a704d23a9c097454b8be60fdc85986330c5a18dca9686d30732152c3b14913927208144a089130d6a24b2486c90d124625aa4bfc97f13d21ad44e94939946228244c84923929e248c0ff893894131ad4504566187a652b2941c6b10a36173494156598bae0044011929eacab2024a248298aca702cc01a56518022008c2cd815c93c718b4312847d0d312436491890c929f253c49189e2a7c31ad49f08958906f0f244ac86b5106d56061e888baa9ff175c008801f03d253fc9cc508fa11e17129c8c3f52b014d4e46188c90fee208c9c8480986fa0f0c9519353074a202210cc3d30431591e1be9022aadf08bcab753ed8b2a4fb211ac23513cd5916335943689bb13740fd563ba82e09b2088c0712c7604423cad4d50f2958fe16f9358ac7704540fa9658a91b0b3ca46435d88c20d720a5c13302954e3646a938d2a4d58ae005930cab631ad4ad856138176133c84553638b9a1c349b18824abff0dfc38684f10e95381e0fc81f70b72381aaf8c00f0016067aac4c607091e168a73fd5891109249e4938e7eab3f0fc4acf55c78be628d2516c5d9145955a601d96aeaa9b1194ab44fa985be3ea2a93c05909ed4db60df936c913f0edc44f416f89aa05ba23dc47b20cd0a561e28294850f0a4c143499b81d2266aa80d5652a0150ce3a3943284730e9411c49959e7e2652344c3f50d1153e6a6e954c93f30f4c4fc53b7842a57fa3a5c3c50e954d3617195f09f530f24a93498f8be658fa203c3e5080d25ee2f78f950ebd25de3b385aa928f4edc7d4942e920324044724347a9f60d1a470c0a7025d235e1c788e084330e5410c408787aa021a1a3c99706724d344cb897f042a084ca7c897b2b8e251c10181ff11ae) (ReplayFast.packedGroup 6 0x141c0b186eb12c924de28389b10826105c2ee856925c6221c102893693a71ad4263493793ba177449b85f911ee273e98d8a050a26285249bc5cb0b9a24da4d8c507081228824cac5c1102520ee02288ea8e130fa40118dca8a0f141c2048411082a1c244b685dd040a172446989512636257441d8961097e1abc4b84961881225b428989609077104420b8413108a212442b886310751c262048709285a50bc03889951466218c2e889e30e16230c4dc87490a961abc505499588122454519483b8ad2069c2aa47098b9208142ee855f0822105c209942d285e057c514886d25c6218444385550aa617e40a181450e0e1c24a338dcb0bb220ec29089b2907702dc03893772be20e444f8470993b2144c47387bd13a91bae0af942c8b53051437545078b5210241008a328a07104420b84150e111026204850713d6141c4d88925132a140c209883b03b62544619898f135a1c4438b8d7e907726542e887470a0e20ec4f089cf12a250b40af89d31085273e4ca883b0a0e27842f287c89363273c4ca883b0a0e27842088417082626c44a8942d02be27ac2e8855510be215c2b489d38bc627624e7c5d7132a141c0a18145298a26b24d8c9951076141c4f085a913d52656283840913b9261620b841313ad102641d85030eca10242d088e892cf14ac9d249578baa1642384c5cf09821c242aa483b8e7620ea49bca112636242248ac411082e24da41dc83b0a0e140c4e7851913b120ee28389d90a0e255c4a889150a06273c1fb898f285a15f4a2086931075255e28389dd03b6179c3e489ea922b17a42eb860d0eca17a42eb860b0a1e245428389d511ce417c4c086b313d6104420a85d324d6256248ac5e90baa1834305852b0a0e1d944734843882e104c4b346eb8e1e1562283c9570a0e2844283895712ea2812283c50724ee26641e086eb1086208c48a8943070252cc4d481ff12e21dbc48449158dd6210c411850724ee266417183c1186657bc4df837d29660ffc4d483dd0e2a25c2375c507122a2612283c6eb12ea261434985eb0a060fdc4c78507268a265441d851914292656208841323da468432a898ba8e21a6241dc5eb0822104c303919f13164782283c985285e03cc363850712ea2852283c413082a14644f6850725d620ea4c7d42f02ea263a4c5d4710f0d24564f68a1c8dd726544ba86eb07020df44db8f3f12651bae4ba83dd24ee261434985eb13621c344c587430e3e245440f889d131a0b8c35886eb0d8e1d8c1d794ad13a524561ee92771a8e07fc4bc8f3f1229262e93b8985116622dc420882313da351c4c549b187861a4c20884130e8a22b445988b724fe2104411936108da1b941ff49858a0603dca17942d00e2255c4f792770a9626144fe92c313620b8c38686b10e960df440482990286031430b49f78baa5a9430549ed8822104c349851908d927a603c930a91a30f5497c80d703d203a446849e38822105c4f9871126e5275e4a393f093a723dc4ba89089383218441e49aba5e215524cec04500de02ba4abc9571356267451386930822104c2e789c108da20fc42449c9897e1c242a9495792ae07bc28180f6933b104420a899c93471a4c23649579346255c4e085cf144d255e4d189570a0627f44e389990d660b8c42388992a65271e2eb83d525f2035c0f480e907ee23324e0c50313fa147c2088415097e130435980c525f226624d1c5030822105435785d307862f34462884b134612fa4abc503082210544ab851f133a25c24d7d62b086126ae28189a38a3e14544fb482185c20f0c2b3c515135d140e2b38503104226564b8887392ea2592410c9950bd6139c1fb942f285a5594081815f135627042cd89950ace417c41085d70d86268a410c417082628744d48a2f128626641ed85e30702351c2b488731041268e4ba89a3131a26dc1ed934c9383265429693d6936b0b844d7c6c9118126ae4ca852d0b2a4f5a4cec3c30ba626724cfc5d707aa4be446e81e8932b2654484499d8d5e4a1a4cdc2cf06d5265e1768389195d26562b3897511ed259e4a3886d0ad120a64ac86b5118a212c26345678a06159c41489510bae4f5c4f593ed0b3650bca1689e113ba249446789ad07a6531446e93ce9053175c2c845678a4e143c28185670eca23a42088413090611dc8d545678bd61044209841513d627544ec89510ba61abc1fb84bf108a212c97588c50bae5594a1780f30a0e1b244cf810d104a1b0c4d645038a06159c47445a98bca076c20b8415284621b42d445038eca17ac281856703fe20a447345db8baa53d2281c9670bb6159c28185eb12fd26462ea93ca8a07140c29685672761140e4c88503130f23cc28a88ee8a07076c20b8415130e2754500850311ee508c42949918bce24c420489d8930f1d1c0ed8411082e10542e98811108a48122edc9670786159c2088415130e176c2d385e712fe28045e686af118a212c25f850f275d261e4b383c30ace076c2f5897f130e105c20a8a050ba61abc17549878e8e105c20a85d113072044ac3497f8baa4bea4b3c5eb12cd25ee398858e8a07104c20a8b870a0525d6208841712e71c2c2e89373295d259e2b389091053175c296860a8acf16542cd88290acd1f262e887c890531654414886112ce17940ff89730b8e25ec51389dd0ba625d4502497b8b8e076c20b84152846)))) (q (q (ReplayFast.packedGroup 6 0x2a7c424c71105d20dbc7d081432a360792421d56317aa02dc227482987d62b9ca32839706da0f3c1f58ae51496080453185f3285e50b4ab28adf0f460eec4148a79115e0f24a6a871f264120a605e820114c617cc13b94e08e0f2f5479f80c527c22b4a326c3e5071651921a1c00f0a8d0c2e0a28fa6860b028454685f325322abc1ec8ae706ee55c456f40a195ce50bca1680a1038e1c1a050c5f3285e50b44149299155e0f6438a884302be21243a688bd11861ff43fb885f014207141828a9f05d20c2c1a1821b2ae90c16afc864d040e0c14a6a485f8be64a641bb8aae90931c2c56f47078e2a217c05087070e1a193454f40a1905217cc94c8aaf0e2a210c3a688c30fee028442481d890bf1c54421942d0be64a64557837710520f641fc815f15be1f5c38588bd20461ff41ca8a9f10f61c7ca20876705c6267c53c484982860564ac58a9e90872b9c2e995ef15a520a61e18ae6901f1a1c97993390f9301d49e247b184fa18b23ccc3f10e561d8a375c6c907c64cca286c3e90be21bac39040eb81b203ac013441787ee23920fbc7bd01ca1764af7814f03ed10260ab90a317aa125c0c3808f03a50e8e97088dd1b950c461ea8ed8804b009420483a3062228ca20ac2e708230e3c6574311804a0e8c18885c9144d0c46286802507460c444f58203040a25c426489428623104420b8415062225c42f08909263628445138521268622144238861098215540629404862317bca1780f31212287427385df06221b244d446eb91ba07ea286c025145e0e8e1d1850d13c223ec2048a2b0b9a104420a931b140e1abc29084bf1092218c48a8a1e8a1b25d450f44138bbe424a1d1c50d0b9a1d1c1d181db0bc2080c4a38885082617e43e489cf13b9104e2f081db0f9223da1d1c50d0dd6104c2e68411082a50b4a1783a3018a02dc19c80eb01d223bc41488d88747104c47b942f01e6104c4ba891511ce217c97092eb11e6261c1d14413899250b40ca8193031a50bc24b89b10b9a104ca3381e507a61e64499820513b91e664ba89e31359104e20884130286013c0ad87170f321c2c8e0857b234d1e6649989c5136e1dee1bf90f48dd71734375887312a11bae4698411082a4c6c4ae89610d5e12fc4248863122a25921b2c3f70e620d922dbc71f2a49169ea8d92e08a1b102428685d1144114362048a21081224543858863118659943a489930d5e49dc505450792b20b7454243ab8a8606340a987988747104c20a85df0a090c4620984150a1a146c4b7402591be00942048903121223dc47784b50a2623ca019d38902f6061424b40258a0e237c01284090066171c2d385ad2c464a942db8a32806700cc0aa814f07460c444b843a38066053c0aa81430822105c1d5855510be215c1d1815708121bac48e89b88dd7055c0a781550286104c514815f1356140e4d88e0687572594188c9b1285d00ce204841708260c445108a2712ca28142ee83a303ca00cc1ea815f131a15a49728958862310241d58a33141625b437580dd01a2140c18889e48dd71024208841717aa07944dc83d50e22264c2a9937115e9140e2048411082a031406e80d101c6113c4c9937d0d6a269426394c90df10eae1d589711422140c06e80d10dd5140e209841503ce079401985b9075e057c0fe80f3143a144c44043ab8bba105c20983a317aa07941ea83ab10da15a40af8033123a25321d5c411082e218493f85530e2226cc4ac89788747031406e80d101c61bac2088415129220a44ae4311889e1c22012c50711be104420b841303b617940128843126224943d8893b14220c44a3380c5074615a4436884710fe28721d1c16d0596272a188c411082e10540a181570aaa203c4df886510d20e8c1d5884b0ef6243c3878503097e0a4c188493b91be141c0128a268f63009451388431262009420884171332029c07182cb024a519c4e580f3028656ec3d88554926317242e58a04924b141c46f8843004a24c2487c5131439210e0128409146500962f281db0812104420b84150e8e243c9528bd52972171c0628811130a210c42288bd0e3e057c0b68025124a080c4c989d31415249620884151302274c4ea4025804a270c4ac897c921f1d1c2f281db082e10542db96231022217c45e8915136e572450245b7881228842db89b891bf141c20485d911be4c6c07292a503d61ef4af783af029e07dc492896d1466243c51089b903b616da492c143124a26ac49d41f783d60ebc4d881f71ce205fc4ca844e9363041c08180269357105c4b28935129924ee4728970924b17744928931840627aa492c1db0406249246fc507121223dc79f891d11bd24964ee85b71359247e1f9810f03ed24762e889e2921f10242f18a188b6f1d1c2088417082a174438885b6901f104420b84150b9226aa375c44f2859141e283840912761bac2e489328dd7102449d8413082e1bac38f961b25c6221c2ee85f90a3624c2375c9430e8e157c375891f101e057c0ce83f71361203e3a384091276177420b841313b215a40b689d68dd71d1c204893b0bba105c20a83f11362057c375890f03b6080c4078925118e0094412891c93b3105c20a886d0f22076c4ebd42d121d26c6204893b0bba105c20984150ad2210c43881db0ef2243c2f994d503fa1b1c079850d12610e7e083839e926f0e844084507926e) (q (ReplayFast.packedGroup 6 0x992573c22f04d12b963a9858e94c70eec53187010b1928ae515913c95bf196419e4ad38b7217042774abd8c3a3afa557d52f0b112a7e9dc8a8d24361b749124a8d8db21b8c90e433d867a0aaa542c22b2a0e4a2a4f1c5cd0b962daa0d5cf5521fa06ac7e849198b76278c48c858894f30ab432e82a694c7575c1dd4a5b804e25840614a4b8b765332513ca27288128ce1ec83db150128c646a8edc945f19f42c749fd8e6227f2515cf550aa2443a514c6570d3127be2bc89ee944f15f4a164a25808a50fa4ebc2610555036e4eb80db004d288628d8521159d287e2f085df14bd287613d82ac811709dc0454a19a82e435250bcadd0a262b5a50ac1970732462a508d61d1481283e1c0961894171ca450282f92a522352504c5df29a1281e15682ab009a257a502c61d0c42187c17c934a940701c497e4a0187aa07a24ffc6750c9e08fa4fec58f13df53540ba93c492831a8c05f84ae832f065c4a089ee93e3521c3b04197928227c20c7c197031e009a4fcc5f512ed27c61c0837d165927be59f837f195927b69ee8cc10e1632ea4f5d059148927964b0927493c716ec95449e194c22964a578a668d730bb41b546b78d721adc10a49d793ae009a4ddc277054d155e38585568817102caa689bb233d275606b89d493bb4cac020849c93b3252c2e249d792be524a4eac0e90671274e2de80c2938b09dc4e249cf8a821c124e5c01d0a860eb24e2c3d52a8d26360c3898c92c3035c4b049c3830e162c03781d2937f0f542dd854324ea07a4074815c937301bcae849b7876e55944af49a98be20fcc0fe81fb031a043a225c599089526563888bda8a7b146c52f41b7836e0f5493b853d11c626544d449b395ee26b658089ab930a2bea29ec3d50a7a503c1ea92771352080c55d8ab7130a2b024d4c3d524ee06dc4c3c98714b926965e28bc1130a2f2a4ccc7f5061d26360be80268a7b49dc1ea81b70a7a238c4c689958402264e5248985149d263693b88e307aa261e5308a67130b14842e5870b0d5e4d7c46188c5118e218c42588670bf216c42d784c514b65282471ca4504022972448ca3d10ff080452a41d582fa053c0ea46cd8b321b3229ecf3b0a7921464af83ba8d9b009c04b94608a7b06dcb1092772c82243c42890a317aa031406b80270a7a080c5308a5d14ce1c2caa288c710ce297c365c5df0a264d0a29ec0532c82157c54188e3156e2aec52c8ac10e8e2ae4212c5e103b603e428984a52686220c44292eb1022211c28485050a7a21fc36686cb084a108c4488833088921460db88510406298452a927714ba299c52f89818bbe144c92b4851836e49dc52c85e1152a2aec55b8ac124ae0c662898ab8855f21449a141b78be2290c1ea927706320fcc13b81fd03f6043419c80e92ac6079402682af077606dc063497d84d20ad615382ab0ca20ad2424c5af12690c6618c85f107d207ec0c68721298625f4424946492fb0fa4ab281152a36003449bc15d28cd21262f883e903f60634ab2956312be546ca2994668633132493b83d5148617c449b8205148a28fc2e5897d07ee50b4ab28a4f1492212451e8a470222546c2ef851303ca0c649d686a9217a57b2424c3f714922124527497d948628fc1ea85f103fa07e41db818d032629244be802701d2558c52781e5147a1c440a182e906de3e8249bd27707aa290c2f88a41154a2adc2e5898107ee50b4ab28ac115761d1c4bc8a952a36044455c81e50632177c28984a5275a17e43548883110a211c93f84bf26be1d3c2a489369303290c55285f103fa07e41db8abb12fa0ce4ab18ac112f22a524bec0d7018616f493a497986e24b124bac01700160572126c24d2af525c6387874492db0e041be8b3892cb050cac5496181d2009a4aec6c927b51bfe37f813d0a8d254638781452be5253636494d092930fb4a0144dd82f2053c26e4947921e1c524a1c621283124ee2cd897e92670f3496649318ba2174c6a744c188461302492c37729652476386870b19bd245621684ea921f0f54b034909abde1c52481d3df114123ee07592e091ef2efc2e248f38e0223be314862f2c15239e0ab81d491cb1abc3588c3c91bf1744af648d1833e53e409a93988687175c468424186861fc2012c02504811da6012876891230094448461b804a186a3b6c0250ed92366908941d2429234e27f90892731217e1e9885e852b49fc3a395ed26c216b414a48738bbe2dba434c3c925051c1e1bf93628c63539c50145378ba214da182c70d2c8d02863838abd01422b9c4348c33153e0df45738869014230cc54f85d70c622abc174887301422b9c4348707157a0c1453183dd18662a7c9a68a788c631c1c55e8ae710d202841828a6307ba30cc54f85d70e1a4d3453c927707aa2b4c0f48adf0ba6050c9508fa105c20b9c3188a8c90e749dc1ea8ad303d22b7c2e995f690d31c1c55e80a1149607fc53185ed0bae0fdca16942f2aca267c53c8869155e53741ec83750d860b8c54f92a115bd21a60508707157a292c0ff8a63285e50b44cf8a790786217c1e98381153e0b8c358874b0e1a595242fc5d7279e07a4023882987de246c05b93d28e0f1cec050cae510522af4573820314c6081452585f325322abc0508a8d0b9a0f0c42f8a7904e60b743838a9f2bea2b7a42fc5f325322abc050942d285e0fdc1ea8adf1086) (ReplayFast.packedGroup 6 0x1c84453818d136200841e78193097e125ca33830f02860eac6008c75193e31943c68ca4875720dc209898519310086032821314861c841f585ef03f606344d880f32aca229c1e78193092e519c0a1830f004251442da8b3d162e2d245b982e906e60eaa2dac98516221f7c5b6402180ca084c52187210bde0facab288a703f606344d883cf0326125c18786c128ce050c38b80f30b960084290897d0d6616d42ef84252cea17e22dac27319ba3574681837f078a0ba438783df0b690eae1ef85df0d920eaa4becc47189a1b2452d86ca8f1b0de438786cb078a0ba43c68884804317d4032821314861c842f783eb2aca229c0fd818d13620f3c0c98497061e1b04a33804f0082050c29086af106e0b7cb54841b118a1b1c44e87630de215f42c3868d0042127429748378b962614605877b182d1f7e364841a8ab314841ef85df094a1b24858430f813a08b44be421380ca084c18784bf96560f3c4c28b24861f08045d183cf130a2e7a109c21300ca0f3c4d6806507d649ec03282130c9a17841f585ef097e14841878b17174e2dca187cb3d16920dcc174852107d6038ca338b7912ea050c9a1870f114e221444387f510c21ddc18785590e8a086c211868d180a03da25fc3cf097e1b044c28b37079e261425f86af0e1a2c4416f85b18e2e453a25fc3cf0b96038ca32946706da050c4c28b4521ea2cda109c06507d649ec1008065042619345de837907be14842e585f517620ba425f86c1183a2e4c13983c50b620314a33814317da1c5c38785b59b0e16d22d8c521102e1f7c5e844bf977a2ec41748379079e0fac2f792f701c626fca338bed12ea1c5c0a1870f114e4bf425f85b1106e26647ca8683143926662f7876324924984916872d1732169414f902f092209a241bc6a90dc60aac3a2821b133222b22d8c6c917cd12fe89e91311fae16940d684911be5084e032820107d617bc326927b079e172c1f585210d5e26149358b8d04e6106c4ac82df158a1b1c46288370b621d8c425889d097e1c7ca99821317720dc49b1526b81c65194a338bb9175a0db49354bb3a4ce15249af4ba785be09cc1f184a50d922eca40bc5cb10ce205c5d3527594fa29b4535897914ed49ae0a190f49ddf100c1dd4ee98a362f6256fd3bf03c9296e44192eb14110aee52d82bb1dde0ae47744a8d951a12ba542cadf15094876378912f8d5e1acc58b4c1d8d5e1acc5c94b878d5e1acc60e4589970e1622546c6a70775296e89790db056e3c4a4fec3c107863102212c515084925464af8a5a80c70e044a8402580c600924f7c6e5151926762bd89ee832b06544fe432386465552473c39311cd246e1f7891a88eb11d44ce520584ee06c28acc3ed265945463259568a24b0e4438b4315a10a09dc1f383cd0629286e22d8a1a850f1d1c143511786fa50ca14cc3c10531242e0de890a8c6b17a431a40258cea009228bc2a50a2d42ee230938094170f6c1ee8b9a80cb42ec0329117040a080c57b45f7836e29ca032d0bb00ca445c2fb8205164229140c98b3307b62dac2fa830505ba282c58651178a42019285ed0b3040214845e050bb80ca42e628d85211a2d42ce5a68513169d423635795ec96c7177c2f08bc296630dd428344258d921acc21249f9867207ea4e9c3c1259101960328203040a274c57b8af916021a6c57d49d380ca081452189d313f1285638b919d0e1a1c2c59b49f9836e28ec51f8a39148a293c1bb850693a701941028a430bea064c0cb839913a6282c4fc8b6316ca2ccc2ef925693f327e44ac8507118e2c9459188670d95282ea16818d0be20fdc0c98a4307aa1d9c50549f9961e1a6c58849d38e2e17d459e8b790e1e5112283c3c30a0d1a6ea5792e70d95196641194b288370f2416f88c087570f1413984a50d36196442987f5108e0c24146828f1661064e2f883ab0326037406889b1067207e20c9c5f10756248428183391362274a032c9f90bea1d9c0328201083628546748bc11a3e50b41bc9441285e06340c9871f1362125c9b18921196d28561008a1517962f0c2ef8ac5167f2e141ea8985178928562f883f7288250bca1695650afa040c0c68339092e24844f68717142924861e9815b03c9109616f86ec80cb106c2af8b4d163a248459f8b4f0b960f7c25285df084a2d5c3a380650bbe12942e59345285e1b1c84644258bea1d9a032caf301f22d442fc8ac50e16220c4428b090f5e4bac430927f01c60f540f9850526be07940328143084a12f42ac50b184e6424e16f869aa11b03cc4b78508a0df08045e0506ba59631da20dca21036e41ac55b8ab914de106c560506b836e08145278a471472106c522431986322ada4e9c1fd076e274c73848518e022142110c057035208827d3cfa70da50aa67a094c1055108fe33a823ea0b338cc80581a91f1540d6371922a94171d7c50587609cbf0294216c42d093519662ef8e5e8663196419844478cee111a7ecc73524653e9e13d950c81db4a4cb4840db84ee03b413b92d1048a1894ae780da9f2b17bc3a985929e873afc5d88ed98e1e2fb275fc82526be1c2c5d6497b831225ea759c6512b6d3a9e2dc9424943b24fc50e4e7d8bde550a703c2790185287650e86d29aff09b466fd47114512e1e9da858a965b0ab453c86ba95eb505c33183668933126424f804b0d2e10da514c26d1452))) (q (ReplayFast.packedGroup 6 0x347c605c72326c530161fb83cf28ce0eec5f4c2811da6340a4c3cd5719f2334c4bc8d4e862b03c40148201176a2ea418a8be081e300a44c38205285e03c41e982ed299e248405e8ab7188e0e14a7940f1804200a4102864d1a36347c65b88cf1a3102e605c80f0924350b41cf942f0316125c49089b097cb022c1798c0497030814837498780520814100864d1781222631883b91a811eae1e787aa896712ccb51479d8e22579225fc3872acd12061718b8087432f942098bf0861f0f540718d5c8053081401441118be60fdca8b40298042044425f802907421774a1780f30b9617d485c85f911062214975927f061e282436394b68743309c69884131a4500a601085f500521b042cf83a1290614842fa853324210e862fa85f30b3e0fdcab2942f141a040c1d0863328ce037462389db180204021d0ca0d285a50bc1fb852101e60e843599211023e519489c94671d520a349b6909487430e842ee85cb0bf2221493f84b52b92302a014c021014250bc0818a0d004217cc1fb95650bea1b042cf8521005218cca33811f023a3dfc0d98e26805314842e58717005217e42ef8c431abe356c35a848080532214444927f113a00a43ce8987084a314225fc021040204445f48bc70bba42f425f4be9849e00845f485dd0402334429085dd0402172c2fc8ac5110a2ec44308c1717d933462e58b931d7e2e0a5f4c201079e2fa2600c8af1a0525f60b2816314ad0e864be8c00822304446c383a115762b040108cf501410e86010956307a208042e580e303ca105c5e38bc51796177429d85210bf2221493f8bcd074233426c3c1111b0d3d0e4678aba9b0f00842fa889193da1c5c2cf8767249d044601083eb0c9a49ec1e683eb0402361c05085dd112217cca17942d2aca067c09d808b0221361e1e685cb167e14845f485dd0bf22214430927f1b0e2fb460b8bb09123172c4488a671d7f14846f9c8952b91361e2e586af1d7d2fa65f8898517d13576a16942f2be2085c0f24d03ab56535267bc48f0a5d2b7e07183d5285a57c456f4cf5863212d2668d423094a2f0a623c62d2859305e38795e490d309f4434495f81c60f54ab181e5073e054c4af94ce980b2714087920497fb038c1c3822b251612ec13c86330122092456147b18f62533a4c3c98717f92d169c3873e8ad70594391856a967f0fa4071833f28ce16e4a3295650de607ea4c3c95919511e7662189591abd0c3e6938959184500a64ac943118190086014830f148a00a4109830f169a0084101862b15ed0c3e102830e8bef0f041df8c0687570f641ee8bb4861f084c014802104022f043158ab6842700a41098a450052084c010862b15ee17841878b0d28a22dacb5488c710ce4d0c5b242138052084c2fb962315ae288456796a90bbe2252109c021040200a43158be107ce084a18ac97917b500a601483ab144100a618a8021135200a4a1783f30be207ec1d585f5036e14cc2af86c1290648442d2857d0af6115c99b91e3059e43643ce80a51c550e0e22b83828f1b25043c684ae87570c542f884e700410c564c39621130e0c54a2883ab004217d45798b010ece0f0c92286c70d9e230441b82e315d5296e3638e7c935702ac097498787560c5458083ab062a0f3c4d543ab84060c541d590b304062d5c2f08987158a2c221d5c5e1062a0eac0db8a390a4227365628a4e935b108c8de43ab862a008418785e1225e0fd4a32836d079e514432683ab0b962b142fc8b7316f22d2444284a50fea211c26280c528ce49ec0a18b3d078a57124c3c3d5130a2d4218ac315040258841e7898693331abc6234993acc62b02434c3ed27250c561028314906f0f5407192910d760f5413b80e314f11f7e13b8086862b0c5410087df0b9642f441b47df8fbe221241bcb630bf11f7e93f8bcb12b22cfa3c6c27f05a516be0828109004d12fe5e58ac517090c561008021097e17d41f3830f28ca0f3c2e58521183a0c542ef84a50bf2221442384c5018a519ca29827d0c6604240958125012614ba25fc021040219341f3830f28ca0db41e785cb0a42307418a85df0bf222143fa927f1d7e3d0c5de8bb117da2e4c17483c52bd50c565f3898517c50c3e1e7827701c60c3c045808728ce04dc116815c861f038c18a40658a422b12010c02100ca06dc54385f72c822b5c1e4948305be28848738ace80cb008403283eb0bde12fcab281fb1486064cb11818d092e519c0a1830f16d62d0c599870d13990c3e03283eb0bde12fcab281fb031a125ca3381431486229c1e781930e4226c418780f32c4600842d78c9719fa353462083df0bbe1b2428d82df27b617e42dac8670fd116be2da85af18d625e462d45af8b5e333c60385b38d920b7c43445af8e1625e41bf8fa1126a33d460a83a9074a16cc2d786c90a36424a2daccf70ef6334225fc06500420fac25f8af716d617845b2945124ae49ec59944bf80ca00841f5820117c212fc5ed421397b619345da8979042512fe5ec8ee90bbe495c109d27b175100860328021079e084c548898515150eae5888985162d084e0328021036e084c39080f314860f3c1d58273097e2acc16f83df15ba14842ef84a52ae512fe0328021036e0f3c1d58413130a2b621d5ca7d130a29da109c06500420f3c0db899304022944533841314bd008603283eb0bde084cab281fb1486) (q (ReplayFast.packedGroup 6 0x9a7bfc3b704f6004231bc847052d050622785bb0b7207ec0fc83b5020e26c431b81409c07564425c427184e20b426e0ce03037206bc6e04e039c0606b47f04f29814e4a6a30cc2df0c311df61ce877c9d5302a429481269b0f14649ce4d7b9e5e1e626aec0a703a5353e1c7836690032494400929c810b115c0424d358d26146437849518a3e3ca2124c3c1049122a61dc82f11151054608180a702a207421b7c3c306de0a5469a450381c626c4281817f12a12e9e1ea890f01c60794471814f0b5d2dc60aa81e696d30e549384b1f86de57520c1c0a703052c3e3b38982961b174c9814183848e0e3c1218b612ba628a434b8182960f07940a190aa960b454c1fe91989607023c0134adf8a2a499a4c1c5f307ee56e24a6c0f91299238e0538124909f208c3f9c37d1a8d1f861be94b282b31db4a2b415182a2056401347db8d824092064c5e301910d661108e2a8203040439d8358869b174c1a645578a76155a3ecc53b13051be62119585258d1bb62f186a7a95e4b9495d44c1a8f609a21fdc3db06090c562f183fa82030d6418a8100884b267ca164315862a417c5204315a0be291482f92f9018a293c1e185d30d5e2f34462884b09810a1e28f86930dd104061ac8101062a290421282870bae2c343588c05285e53a41e98b330e960df41d3c70d1012512414c4287884a1b0451c942d285e01c46028287147604341e18bcd118a212c3ee86af0ba6175c36186a711424e3c1d392a316691a9e2eb86c3018a4e6451e8143270e2022143c3c3179a23143ee86af180a0f6c28386f91f5203146bd93cf050e238a18ac35902021dbc2128315169a2c2458e86a70ede2c74a178d4f169d0c561ac8101084a1bb4586876f16420f6c35882e306291bb61ac8101084a1b041ac876f0dda2c0c4108b0e8ddb50bc08383590ede07bc17183c3179a231444e86af0bae082467487bb0f061bb459195330a2a2c7c000852d015638aa376c8210a0e0df459a4425949e2dac5ab876f162e2cac17183db16e61b24212889705d74a24a1780f327b509261248bd082030d6408082eb148a290451b85d3211a23144258c05225e0f749518a3d07a64f3c06284c1a71e291a175c10106b20bac5a68b0d15ee1ac417183dd062b175c9518b3307a633a49e78b65018a1744a57870b2b060a64138827306ee2c845a1810903610bae1ac810105d61b042eb8b09225e174c4ac88c510962d3c28a938f24ce03140f583d3165e1c3418a852d01ee108c5a843158e2e489a175c10106b244bc1758aeb05c6175c2e9908d118a22743ee88c310c654cc07b852d27da2bf457d870b257a050c9cc94c5018a4e6c57742eb83b6175c2e9908d118a212c46187f70d8244bc18a84c1160617ac1fa8b0f094a179c9c782eb018a14e40f593990b8a0ecc1e98143160a1c34ac58b07048606c4082878c89830f742e9908d1192208c462889d05c6351c260850f0a5a576c37844c18bae174c84688c5113a230c43183052a6603dc9f684c10dda350c67446ed966a1c5c59b85150e16489a260cadf164a2c9ca62870b0a761fca18ac6a709822c244ac88c5113a0c52260c5d307b60f0c84688c511921f7444e882326ca208489785d715f2076c5878bd11f521094062828703d60f4c59a410196d6293c0808358852f173c2528511098104060808b570d822cac580829707a62cf458b82e307820f74897837d16e60ffc28a881f113a54cc90e86ed01ee1a34363852d153d0a5e58093cf018a175c0f48b1705c60f041ee912f16e614543ed8b3d19d22de42e7938f109e211c41187e111320ffc14b9533243a0db410d87d901ed1f6e0a180c505c60df43ed870f16f11f66346809882032dac0808a4e8d4f0b8416f8b08849351dc4e9410182022d5c3608b17169244bc17083db07820ddc88083ff0732206c1e987d9254e4f3a080c2b302022d5c1708b69167904061f885eb05da0e1c2eb83d3298a33a49e783bb02a609240808ed32c661a9c73e955696d32d5c58b93e506fa4d9440f889d084a2dca4d3c5e3094a14444d34b47833a3f6a263c0c5098d27e62f889f886b30d645d38b6916e22dfc1f585d30d5e0f34202836d13a249ec5a38b3b2b921c3446290ab1096050c9c780c528cd2e9e58a8ba706b22dfc1e48b690ba60f9c359946506da2f34462884b16e24e3c06294670c9a40cc0a18b4716760bf48554ba796d22c5459482df16fe2e9c57f942f16e2353e07985152af12e9e5948b1516e2159e28a85e7174d0d6652685671a9e0f54071833f03ca4a4441b85b90c5e1a7c3ef8987120e4cdc1ac96888acf2d5459482e116d22dfc1e1856716e1353e5aa8b1505c62da43598d038ece1b048a94cf9876609f4a784cf5ac025a12674c3d3298a054c24b81ea99a30d1c3b14c0585c628e2600d30b066658a256fcadf16392e0651d82e114810cc619e83b906612b7e1be8b18930f0f5404548e387a628f218ac425169d03c6010831501421774078802911c650b45548ad715a2057c4c3431581e200a40108205062a2e0468f8d1b19d20c3c39183791a32585c61049878e460de495d967127090a066008280862b093c09dc02102760284078802915522a6456b8379181504ee078802900420c541fb85f315be50b4273956529ba57c40cf8417027608144c38029004230140cb8cb719d2) (ReplayFast.packedGroup 6 0x1ade12785f51e7e1d9c3608a210a66520c91546378bf2221493f89e088133154608427d971a26145c441b183de080410181b104fa2c245ab88950d6e2d3213ec1ef0bc2080c0d8827d112a102461280651a31102610181b103de22542f0827d07a6317c85c83c91cfe17e213ec1b104062b040198ced040607bc44a8d1f158234b413e922925c6221c3658d2684fb225468f8d2d17aa031469884091a4e166436580f70c6e22120d8c2fb036240cc01441b187d649e2082c39505da090ca9e88392bf2009c082827d036132ce698816d19d932b61ca83d305da54f443488392b1e009a62fc985184100ce1c4803294f32f5479f965b2b5e068a192c1c528590ac619282b091530fd4a8283d101160f4413b80e718aa2a1c1568a791152009a5b3cb6716fa256458946b98b9a17245bc424b87da092c35c4c5584fa041425580d501853046294809f025a04bc08484b8915304244544c09805e089a368c6d10e5a188a5fbc97d26a92fd62ec86c50d852e76357938e972b11848f64b218b764b5a58cc27f05ad085634a869704292a26aa58a890db21b7491b4a89a4821b8c91c4a8784ee0f4495a4a1580f218c2014c13b022200a2504c63303c926de290908c8053093c01449038daa4032014c903040600a4b109661169a2d441e9898516ad240e014824f2c4259841e989b2805300a410080f12636299c93b92e112062942014c20504025884b3080291781026e04d8b0292df23740eb4903818a09cc16f89032d5125ae0788b668b133ecc2c4496381f22b72479c0b7004d22be0958d45025d2256b308f3f2c41214607382aa901f03c45a947eb85c20b7c5c246a78a362f0a09dc13b02222e541018c5714fe4c6c62d8c5f079e26146324559815225aa019c15700662f5209dc24f027513762e696a90a46225217cca87151229a209dc2f90276044426e82031e7e2e7c5cd869b1739137654183d3295a52e463c8bf7082631ea17cc24f02222e8c1018c82827704ec58c811104022e5209dc24f02220be4b30813b01e2080c57642f9ac4204462ac82f9285a1a9c088814118ae530c630951918aa1c8c0af8c5d0bbe146c63285cd0bf2220c42b92bb18bd0be608886a70ab254dc62b89330d4e04442ac953718ae0f3c1f484dd17ea530c6309519285a0a0462a83bb18ca1c8cafd82f90d62250c00345598222203c3f58b190ab20444353880f0fd64c6c62b47ebacc200840788b2116562c9ca2884b5164915660148c5a82772c740148c7882231a9c0888851027622bc3f58933285e03cca8c8c0911e6335c6598559182123ce28d85df0b9a16cc4798c068fd750bc0799519099232f46568cb9196e17741ef86c929a2216c3f5895d0a06300a4aec2df12b922be09d81f710a104ee088942f01e622bc4b180210b9a04ec59a887316665144479c6c912de2822457c8512636044435388f324ee22ba479cb2f005232da428c8f3101e04442f983f7121e0f5426e92992aca565c4db885103ca0eeca6a8f2f018d23ce2f983f7101e04443539299285a05e445783cf05020eec47982f8915f300c66085b319711f5638182f88c371f5430d480f822228f4935813a83035654b42415187d25192088c11102a20602318c80f0f4253520a8c151285e4eeca1681032bf2113a140d42f0be60fdca6d88af24e653520c0d53702230fdc088927b03020a041e885f50ece18c2140c3f724f60a020c0c19303010a062fa80210ece0a022a5ca4f147216cc52341118be60fdca17942d2aca04441e9854b2bba22ec010819e8c630fdc9a29441290e1a0413d86309147219c426927d0bf11ade2098b4e8427084c286c5d91b9614340f546a78d4e1adc4518cdd18ba07dc2818a1518b5337635b88a3040a2c6250acc6508262fd2451c3f90bea2c3c35b8a1502762ccc4518962942b17cc35b86a707f217d43de85d9285a1d9c50a8135268a51043408f2f2aa61b4a50ac3f90bea1d9c50a4ccf86ee49c250ac3f91486065c1cc8205142a2cf2604c4c9199e336428185210bba33745628c088a070c4419f890f029e16f4281496399ae00a459e48a390422cd2444cf2f1282555a35bc6a70282598401083f707f217d43b3934528821a0435b96610042060235bc3d111110a060739441268a1a0439486b72d690606a1781030be60fdcab289210c6617cc1fb9565285a57c44f3942f07a65894140951482a3228c1c48181073e054248ac529020e26c425c891490e717744394365870e0d920a0d2a517aa037406881408d4f1a9c53f86a70be60fdc102951d14751a9e4b18aa3243a2a6c26480a112c6177ca8c942d1526057c39186a7153949c6391955892c7258ca9b9271040a49dc5238a490d3629124b1d53712c53eeeaca93bc92c70f6c93885cd040a291c7dd8a490e161a6c8118a4506ee152c3628a3f002e258a938c205149d49ae36293749513104c54452499e7e56645ea508d912a423290ec20514790a063d1828107750d261f4834906aa100c1dd88af29a944be360904c9f630f8c7d8428985d20f1440d82890fea5752873d29d100a577a85ec89f05a50a263a388191036203493f8288a16724fc30e92d8a16303e44ae4f638bb20cfa3ecc5d10fb10a5614a881a9c0338040d98f62a12701c49949494a0df599c713502f92ea4f1c1b54fe1801a51f204fc09f0126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26de93b81269347174c4db480f8042203a4a8c5cf12a126561bf8970884f0fb4213496f8bc6361a4b5c3d517c9155e2e8855692cb1744992430f8a060c3a404c70d1011146e1df851a929f00844b54213879e084a3f0c3bf0fc11e762e8879c923327ac08048eda8a20402451c0df150d14361e7850c9093278c08047d58276318a014c2fb005104fe09f87d481e3069407840db859e036a26bc4d7129d205e4ee815c819f16e448c40cd877e4d4a001c0cf00060332409c43b13451a6e4938172812f025c94680268c6f1b042e4d483248516d63588be08abb212492b45538b921774409453d8a7a589c1488e6e8a7b4254b6591388a3b45848c585511ec113f64b781d8875704b446e812e850332bc1d889d083bb1c3c6a9412797ae0eac0ee812718420a045c28c250bc206c4601852124ae30aa1d5c1dd024e06c42fa83ab0a3a1ad438b89ed09f914761d581dd024e06c42fa8cb70e1a1b043b386b10e2e49a2283c70f06e6439a1d5c1b1024e077468f85f50d821d9c359871713da49a21d0c70f2bcd0d162528d2683bb080c0ee8281024e2e245c988171719077610183ab0742077414081b114aa0df4533850714a614f428e834514ad14f60c48a570a3b0f649a644dd83124a6a1d5c2030742077414083ab09ba256446187f7014e14f428e870d0aa603dc2cc8f2903a625945dc4553803e2f8a28ec1b10e2e0e8426e86b5024e147229ec1b1050207741d083ab09ba2564464882311861fdc35a83c1024e05f40c48187092e1c5c28e8bb90e1a0f64174851b163e445c1468d708a3b17d438584fd8d821d9c93444dd85020eac1d08127036217d45f6871709f90eae1d0828103622ec45d6869b17550e8609382810362080c52e8be117522f6c26e871111861ddc05383a106fa1d143468b6107564d321d0ca0b2c5a2ea45f085cb1735077610181b10502049c29e83a1024e0a04b1686370a4206c4140812703ba1c5c2ee85f5158a2fb427ec70f0d821d9c359926883bb1c5c2ee962d034a2ec45d6874709ba1c2c562853b117a230c28e886301ee155c4768553015200ec0ee8d6f029213f4000453d97522f6c5ee85dd17c23ba492b451b87b259ca26ec959220e26545d44127824e0a0426e8a6f0406294226ec53d024e137455c8ac12d52146c2f088c710ce4d0c55d44dd8502137229ec281040613760938a672d52231c43385cd05f314f450f85f8824f57bc3de814f01ca52b41d9828111460be46128b63185606c460189f3118e219c5e081270b5e308c28d8c0a85f32c0c5c188a32c920a045b187bd029e050caf780e50bb206c45c585b505f213745e1871113e6230c4318c0b0aba1084b4384e9095612a401386bd011e01d4328849b1489302e45182f905022d8c92b4bc3981632e226ec50f0a5203dc92b84dc97172c0c5c188a305022d8ca5683b30f7a053caf780e51d52049c07b850f09ba16d492b82f985f231f22dad6491a4e16d46414b038f7a053caf780e516052e0e451828116c652b41d987bd029e57bc07281b1174a2e145e28bcb178627cc46388671782049c2d785b3172d2c0e2d788e29147080c14081b111462e0c5c58b93171a177c28d925691470a0410194ad077a1ef40a781432bde03940d888e301e616bc24088a32d522c0c608871106fa4d4a608cbab181716cc09d4bc18a1e4d0a451c20317ce2e8c2ef851b07b61b244ae88a30fd12c0e5f185b3173d049ea498b03024d2ed690d91af097a3a7a5b8c0a716c12916291851b1a1916d61f182df139a16d485844818fd612024e6c5df198d1a9e5b186a70bf113760d88cc109ba300a449c68727e9200e8bd828f21f510ce94788188827224c4014281882613240bf80a10bba17d4522962305022b8c51087e4882705fc14081b1153905fea168179285e26c40aa83f70be6559424b946702fe17d458742f9984a16cc69042818bea2914a8c84c908260a0421980a1285a057ca1780f307ee17cc0d8951b05f20f3ca3383bb018e57ec47744338bea104ca168179285e26c40aa83f70be6559424b9467161d0be62ee81110b92273417c8b710a262b7453a843315552dc656b8aa92c5e57d217cc2f91521104e2fa8a450362283438b85f508261c3c36085331442520c9134a45a85a05e41fb85f32aca13240fb85d91212542c07585c525be2efca924413836229ac54d8a9908262a8a409c5f928c6597a0bfc4e726fa042c2dc85c102fe05e424b881316e2009a1a2c731068922563878894868b0e3c1a249e1a51225724e6c5dd156e144c55c4319863217e2289c513094a17e444192eb10ae1424a9c948091eb146c54d489586e6577a35bc3731815172e16e830488670b74afa427d9e5e4e2a0d8c1b10b92172c13e86b708665984524820114c11ade0788b64886709f417d8433005109f6a9581b1849e09f40d886b701e2008451c89eb10e6273452246b785f600a4b1084338be610ca0d8c27d2cc2008407881b10d6e2bac57e8af70a4217745628b008d6f09f417d8a0d005109f613e86b705f6221e5068110902f1a6c5c5427d8d6e2f540198f3f0d8203141e9824f036209f440b8bc117c223d45da8bdb05c61f5c1bb86b10531205e2fa8767018a221c4ac86b5118e148440b488797961acc41cc2e322a51b2e5e38bdd136e2fc213ec27d172518dea148a1f0c6d) (q (ReplayFast.packedGroup 6 0x8040938abb0ba2175c412893d118a050c3ee939903d203141ea946f14de09cc4504203803e20944f985d31aa1080600f8abf14ca2b8428382cb1561049e548812714ce0efc4008ab305c20df417d93870e2e4fe20dbc01f15d1049e0938ac08363007c55f413b803e3492093c01f0e762ba2088c07711f903c6358880e80530e2cad2401f803e00a42fa80f10362049c0889549141a4ac417881b70825049e07881272cc20c8a093c0f1036200a40db80a124ee049c5608abb156e288425a41278bba080c52e89a314cd03c600f80f1110e03c409d801f024e080c1028aee824f03c409d801f00522e941008b2e81e3007c2a580f1024e487400f8029152903c6a1780f3285a057c00f811124ee06dc4a380f1014221cc4248b33166a144c59b454b803e00a454a820314a9148655989fb1551104e3b395252c1e4d1218cc5472b990be63998762855f0ecca4942138e464aecb38889480cb0b8c53640218272057200fc021003e00a42fa87070e3e54940109431118e219c00f85cd0402081401486a68043007c10281a505f600a42fa85b3285a0dfc38b89ed0ece5104b02919c803f00a400f82130b9a0f1c157927700ca008405085dd0e1a1d344638867123217e2157c0290276007c0db821301420bec1e382af040649dc17c86b7285254645568aa913022aaa157d277027606dc05085dd0b9a27b43a688c710ce0c62109c01f042600a409d8ac1027606dc05085dd0406299ca16951924ee057c5598a172c8221ea00fc12704260abc19185210406104c5068af9003e039418b80f68827080c0148413024e1c34a1888c311921fdc41187e10b960c8c59387bd1486050cac58b1a882717340938553082514861578323024e084c0148b4f003e03945a583178a5226aa157c1270426173401485f52c420abca92871f1a790abe01481271481084e01485f50a4217cca168a4f09ce0c8c2e585d90ece2df4a20934529b2160c5ae4029929a00a48198213079a0abc93b89631545084e18b812703620abc2fa8213074623d42cf85330d82245c9084317855e0c5c0d8887e862f049c0d88a3c855f00a41f582af0be650b4ab28317079a06dc842808b12661e8a18bc2af062e0e8c0784317855e049c35c42af855e03c410085d914ce0f3c0f485cd028619343bd8a56855f00a42a582af062e049a157c021149e212448c82af0141152e93b8127149e0f3c2ec81e902860f1c0938a392d521c34461864d0fee28fc2a592c0874750bc2ec83a32859152e1b98a3e8053152c078931b00510be62e682ae805300a42f9854b07d6169c078402985f2152c0d2802910fd0be62a587e50b9a50c4463886704020be23f2c54b0402299a2a5c54b129a06dc050894f0052293c93b89190b9a17743f28a3c92c72a744c28a98929f3cec2a546b98426028435c85dd129e0f1c386874d118e219ca3685f8929f25340938a4e8a97049c4a68a3b024e152a4a6d31b064523b607c8a9a911f19fc1b3488592c62a42441c06b0335203e93b8a6e8d9f2634a0d80268d9718749fa45e180ea0492285c82b0a15172e44383230276172c2f9927709ce1ef40a1893d1349172e191813b0be64c6c93b84e716ae50bc58b86b916e62cac07989cd07b6278444145b3840208145e5455395da172c579452196ae080c580441395d6080c584432382760084078832316fa253c03283cf130a2dd2191c06501e204ec1e783230a42104c5994521849e0192209cb3d130a2cda191c323027603c45b580650d6e19345a14323827603c442485530bc23afc09d80f1109201942a98521082619345a440658aa6178409d80f104062d3440786cb07ea0c8c584806516ad0c8e09d827701c60f543ef85b303ca0c8c59746cb827603c42a98203169a203c0148b1d165e16cc5848567169d16ce09d8b570276038c1ea81e516a215760a1893c8aa704ec07885b3079e26cc506813b01e223b401088731092154ca17942d01e6041c0af85f9110a49fc365855d16cd1b2e0a88311167e04d41aa86cf29a916ce09d80f1004216cc57b8afd15e617744d18b008b67283409d802101e217d42a9942f285a03cc083815f129a15745898b2716fa16cc5b7455d81e223b401088731092223c2ae86ca934b2c945b685b31621253618881350d9e52da447c0f116ca495c5b546cf892e0c441ea8a1d157a281a2e5c3db0b951b2e5b9851316f1157692b8ac51621154e014811115dd004692286cf0021148e0c48f28889f113ca4a43fb8ea61632157c5dd0fc905fe1fe916a827704ec79d8126827726dc0bf83fb0aa6178409380e329722e9c19f85c707aa079409d81430a4614842ae8df30a4217846938d2d055e25322aec5211906157463e45238bc217d468f8d190e2224f42918d1b1a1616642efc76725dd154e4db817f024e0f541fd89a4827732dc5d28cc1197604ec65c86af0bc2076c29084a5129a214c423927f1766508a1fdc17f136e049c07194b9174e0f540f289e30406050c19f85c713d6274417085f50ece14841fd8be717da177c44785530b561b2a1fdc2e107f527465cf89851745223e290888f0bbe2f9c2ae8be2911f14842fc89a3111e27445de49eb97c22e6c50582e10609278e1018ba9176204ec4108baa88271784209929c93bb0f0c988487b8e46104c43d49d19046146a291c52324ad) (ReplayFast.packedGroup 6 0x9c15781ea84331d9c10c834c87f7007c6078c532542312a1c9d06f0726483c23391ba872711acb2b434d803e1c5cb064323803e06c45508a7b14ca2ba41ee870d26090a2e00f8abf14f60b745474219803e2a841be8abe840717bc1fd4201829e05f40e940a39e76028a0f9c01f15422ba449a8ae082b3007c5508ae9156225945704127803e2a841918ae88147028c13b8127012e02842f485d70b2e086493b944307aa025c0508187002e0fd40ac8a6282d7321c62c8c6912ca32320acc731089614c2051c127012e02842eb83d503d2050c10c8017002a510c287890f24ee14c422586cd0e620db40a38a3301460efc9c3815910360ffc0b5851312ca0804540416b85c22a420acc7f524fe562c2904147952a2b0455d89651549049e093894707aa022c00f8adb15d22a8404b80a112ee299455f85ef07ea1d9c14585330ebe2b5438095fb0a2a4de480581f11e2d049e00f871705fa49dc04b80a1034a2a8447f8a8f157e2b8456a8ae9077e080c1be85d10e8e22f43d78adb094a1324532811703b603e42f38fb11dfa20441c7853f156242ac3c5816b028e09d40ac8f1f039e367205cc01f1775025e04b812701720f4ca074127812e30cc0db80b9195a0e4a04bc1270e76025a051d2f9018a2a8c54c86af0145025e0f9809724ee0d349f3812724ee17ac49d81f3154629ac54d8a9705c61ac469a889924fe1f5c54e434d83e62a5204bc34d012e07cc54a891715462a645358a9713f60b8c9409532869b049c05c834303e6172c2d9409783e62a5404b85cc81472a8c54d8a99069a27ea04bc1f3024e025c2cd88e9122e1b0405c83f50bae33e42af887710f21c54318815501464e640ec804b093a09641698753000e1c8c54945cd83e6172a04bc1270b36175c05c855f2796175c1ea81e925f217ac0458097027e2e642e29613266d025e1ea808b07ea17ac10c801725f209dc2cd85d7012e4cbc1a585471a71172e5518a9b14aa2a6454e83c3094a0c322d9ccc10b6632da283c3b3279d12d661586b31a3d025e10c92f9121e035c00b809683e707cc39d812683e7049c0f984b50a0e172c2e680b914c22ab44a383d9269a29da2e6c5d7199e24f4a578143118a4e640f487dd018a0f549cd8a6c8b97175c2e583dd0e1a0df4556929d260a1ffc53b927f24ee572456845cb87ba0df4667893d2542050c17181e907aa29b2283c1f3096a2aec1e387d711861ddc44a8aa4896b2b0425a8ae301722acc533889507b2251c45b884f14f912d657185071565104e35883a7874e1d2a186c5e503b61d1c3ec41f3824e21dc20984b503e60c34528837d0e1a1d2c171855d8d62033614c944901990c360f98127082612d41ee830d03421c7c9a68a770ba234f2186c127082612d40f992b901720c341c7936e861b175c0f4855d14ed07ce0938413096a21dc5338a7d06fa0f746a3881d0eee07cc0d0871f168907ce0938413096a21dc53383dd14fa0df46a388190f5e179405c830d07620ecc1f68243071e0d841b1815f0ea61f8c0f9430d824e21dc53383dd06fa351c40e877710361fd41df85eb01720fb42eb81e9270e2b8c0a1830d1dc20b9c38f83bb266e0e3cacf44b581720fb443b8ac114b229bc3a585e5117a215c121838f096a0ec41b183610e3e057c95d8aba896b175c0f4855d1575104e09385eb01720fb42eb855f07aa09dc10c92f924ee07a499780170a8e00b49d395d2824f007c55080b92822049a144c3c707fe408c2d68288824f06c40db80b90e1a049c145c01f121229941ee934d24ee29ea093c01f0ece2b543578adb0a66145414540b9824e02e42098c3314fd104e05c873b0172157c20984b487470e8ca5745b38ba630cc2eb83d503d227b465d8143257a218c35788c30e9112d605c8c33024e2a8c52a8a95078612d453582dd0e2e4e1c08b88ed1de512d605c8c33024e2a8c2eb83d524ee07a454c9387153a050c2e9874d07474dc42ab4393803e2afc25a8ae08173049c05c9519285a50bc9dd85cb079e0e8c1b9815717aa0e4c4219409277a49242d9953e8b9702e4a17942d0b963cfc5ea88431f75172e00f80b90b96049ca8c8cb12b8632fc391955919c1172e00f8127017217cc1fb951d19c916ce94295ad280d02e605c85528b4f007c6b14553803e2b8214ec01f1a5502e6093855f053a02e41b98157036e12d453c81b111ce0e4c2ce80ad03a102e614e812706e60f4c0ab88bb07122f4c79f8bd5046202e22a5c01f1a650a7609381b7053a12d479d81b0896b007c6678ab0853b0f541b9815717aa56041c4829d17a50dce00f8aa085e31ac43578c3a824f157c0938413003e0bc4547432393e62b82178c32306e60f6c17843738646049c00f9519157e2ac439183a306e6080c3338ae0886749dc2984413a85a05e41fb942f0bae17b4a7080bf0b8a2efc477854686472a4419181b7024e21dca168ab305c2057c219851a8647049c0db87251581080617092a0824f0c8c25a820114a60f6c2eb81270826298225ac20107ba0c8c2f585d7024e0f1c25a859b12764f2c28784130a272a2c56c89b515a112d61ee870d06fa104c56386930e8a1ddc545881d0fc1104e1be83f9127a4a840a18a0128dd0c8e00f8201024e543c178c01f151e0b841be92a115c1081635886af1841080610082050e762a0a102c2010e76))) (q (ReplayFast.packedGroup 6 0x181c68f88d30d8212d42d582bd084633b42be81611fdd06ee06c8d150376227469385190d92072461582df0ddd072600f905f1a6506ee693801f0f6634cc0c181a11a62165c5ab80d91a2a06ec5e58fb102c233b42d58607049506ee00f8d3303060684698942d0afa510430381ba8343007c06c8d151a6606845e5876f1906072468f8d270d92269c42a883f0a26108c69641c9803e34cc0d08bcb0a561dbc64185ed01b2345434983f7131e349c21d85190d9247848f2935128e2187cb3f41a1803e036468a8d330342349c0e48d1f0a56092a0e4c01f1a6634b406c8d150d2607246198cc08343068400f81831a66181c06c824b1a29068600f8b5702c6179406c8d151a66349c21d81a110e221d43bc87b71f62320c1a289a70bd6288c68f41a1803e34cc2b6871f0e4606846764183803e349c06c8d150a3210b45e582a31a6210ec699818316ae058c143852b0882417c36084b523dd11060b3844d157a1a0c33e900f12064042143d1df02ce40020c1c01f085a2f2c1518d311a4e178c06c8d15087634cc2f58eb51a3e060c14389a710aa4b8c220856c850f007c69985eb054634c406c8d151a4e10ec36386c919064cdc41a869323da4b4c05394e50cae4fca0c1c01f1a6617ac693871f03061b1c36493371905060e00f8d330bd63ad468f8d2701b234542168bcb054634c44d3885b25d61edc44b84c70ac63ec464182870e4612d40c18cec898f007c1518d311a4e34cc2f58eb51a3e036468a89a710aa4b8c2168bcb0bc610ec2b4844182be3ca4659442d803e34cc2f68eb51a3e34b41518d3101b2349c252876f1906345436489a710a6211c4a8905f09690d1600f8d330d8e4e4219cc71723810a8e00f8d330bd2417c75a80d9003e347c68a8d331a5a234c211850683831cb4aa040d9803e34cc0e0859501b1087e2ca85e912fd070600f81c102860a8c5ab8d31067234cc696842d1796110468f85cf02c614ec29685d720be087c25a86c10842197c2aa8865109614841e981eb068a131a290c9ed128a40820e0c01f05462d5c6998d2d088214b40e0905f043e0b6c25a86c1275233044f684b3828a3e7a220c01f1a660ce4296821f01ca122c097442d803e34cc29681ba877b040c50a8d7b031618b42a3809f122a10b42e286a104290ce600f80d91a650a8e00f8d330b3603662eb80d88497007c6968d3320be30ac0e084570546347c218842304950a8e00f84571a66417c0e085d701ca59846938519054623ac66184e9095224144f68693243d0a8e00f80e51a66598482f8c2b124e2b22125c51f0d661b048d8421f803e34cc2eb93cb003e34cc56085d727da34c42cd8b57043e02ac125421f803e34b40dd8bcb0bca34cc0ed82db0f7a33044f687171a3e05147c38d73043e3dc2125c01f1a662b042eb93ed0b360a8c4ba96610496007c68f8d3320be12d43608d830a2a349a125c01f1a66175cb308d1f068a34b42e783d30b36070400b929f27da34c429d81bb17962d5c0b185e520be076c3c8886d049601c4096424b803e14ec69992bb0ad61c7c67685eb04960fc445d8ed30ec50a8e00f814303762f2c6988b5702c634b42f28d331582076c2eb8ce9278e27b438b90091fe235d409780e51a3e087e2e784b2838307040208047025e2b020e0c01f043e34ca0ddc01f1a6607040dd821fa732037456041bb803e34cc2eb81c1001a002c36193d70bda050c027804d00820554023871725f24f3c61583af077a07ec0af83391a5a34c45ab8cc11a4e16844f68631093606ec7528173051a44c20ddc37f0a76178c3468995115622b445a88570fea21843d68569062657942d481bb0882087c2e782a3199a3a2c12c8e788673007c6998a4327da15ec1cc819713da34548b4821d22fd070600f8d330672070469883f727a6233405f86348383007c19c8d3327ae17b42eb855f07ee4f4c0fd88cd133e07049df82170d8a53aa19cc01f1a4e34cc2f685d727320b6c0f4882919820ebc9ea8ced03f602dc0af83391a62178c1098d2c8a27146440940d9803e036469945118ca250f2283c4b50d8246f226ec3f50579109e1d78fb68743178c29d843b0ad10c8e744828f0522399a16dc5d729890a26647876f17b1080633c842683ab17544b341c98876173c21185110742270423641bd80ea1e820c3ca0d161d036629693ca815b007c6078c5313e6312a032c09701421324032409587b2061a032c097014208642cb85d700ca17a430680ad2bde27dc06c81d50a7e3eb412d809501d60abc0139399279e045c05e81bd075e2b9416940d9abde175c0e4939903d2025406c83b10d9d061e1be8288815b086404b80a10bae144c0568064828f051c5d6870b1761019604b80a10432165c03285e90bae1c5ca2180a3270e18dc4fb811707ea14fc79e947127d2593471d41478e1a3b6203ec3f51cfa1cc44cd4065812e028410c85970a4257bc10082af030e075c1b683230286175ca2180a30a0e137412c807d0e2e17a42eb860d270e051c89e946f00ca0b6c80990e906824932283c097014208642cb85210bd214fc4fb42db87ea175c3a9880b05b64cec283453f8e2e4e1c349923a8a67165c26e4521812e028405182190b2e1c5c36093870b91144e2989442864757bc0e9861701b2263210cc097014208641b680a309920c8a157c5d901d6) (q (ReplayFast.packedGroup 6 0x24446498ca118fe108428a84fc897350b40bc942f0206026c26488d709e2142c144852b097204ba144c76f03de0a2421d8c928a1713c4a16815f285e03cc264876f03de184c9fd93450512324c64886c70a32178c28583a08c2713c4a17876f020650b422784c9142a21dc3b286130a3231ec6368c9b193e333c64c461390ee1dbc3098c7f192631c429581d506ee071c8b6461390ee1dbcaf785b598d6325c63c8ccf192113c63b784f1194a13c428f84b1285a1dbc2648a1510ee17b435789830a1a16d42f8cca1087632622dad1e30c0e47ba286c3f7157a24fca6a927329ca1aea278c76f099250bc079942d02be147c27886af084621dc4c1876509fa31fc63d870b0a76129447644fd8d5e173c4fd88c51096499c6368ccf193513c66549531193d0fa6990877d11550f8608e84fc85e30bc462643718c6a1ac429f42b1841609f630e959c82b3015402d8f0a82a330742da8b888223539479c40e9836e03a42d983cf0146199c1b983c70e8e21ec17480230ef60f840ed874b117a503c406827310f103a643d837312f2154a05ec37105d21c443a8402382a2008c1f485f103f60634ab287210a1a290c39283cf118e1b0405e862b032626c424b80e903ca04bc026852f04fa115ca7182fd0e2e42a48a792611c924e3487940bd8046054428686c10e4a231ca6181010be20fa4ab28721148621ec0db855306f21c2c4bc80bd06e6519c1c894090ddd02f60a18159022218cc8ca80bd05610e16278874882a30e141e783e9004617c40fd89d503ca143452194c302a24f049b689c5056a538c1344385879e0fa401185f103f627540f2818d298603a493d815c86933d640d98dee8323219442389790fa9044631980bd28a5043e385863681d3010401f946680470fa408580a1012e0644011942d29ba564a011c19107d20f3c1a4908504ee008c0748613123e25840878110869306441f483cf02a20d24011c1eb004616e4ab24349870a011c1a4815310f90d261a483858322042c05080971b961c242ec94f88693042c0508097008e4efca164191a85a50bc08580a1012e062c0c888fb02021c941a4946712c250241c246ef9c0206e40da8dae870b167c6d6838505fa1c5c71d81b31f250d260c8810b0142025c0c588fb02021c941e7838b0692246c31943498b3e4efc17e8717008238ec0dc918a82170fa439283cf2636042c1cf86ef0de607940f585b9253255dc0fd8103042e062c31981511a7601342cf8631069214bc15a8816821750bc45a8b3f0216037406889b117d2184a45ac3e9079e07940f585b92aee07ec081801302aa57c2379c3e9079e1bbc0f281eb0b724a64abb81fb042e010409746ef81ba0344623402383ca07ac37980228c270fa41e7861307d20f3c2dc93131b951a961af874d06fa1bbc10c8661acc2040210cc35f0b660db43308361043119860d8837710f50d86176809702ae0f4c0508bd32c3e06241b3825303a10d7e0d288b507020dfc36682ed06da0fc448c87670b561ecc493879102c61a94998872b0e5e04ec1af83611176107405585a30cc10d7e121835f0ac61b2481348bb86da22ec2b186c90372394245dd40304ca08cc44f466185da492c80b86c906be158c16a9403042e0ecc330889e8d4b1d9c2d580d9034a167c14e870b249e2ff41e985e511761ac435295a9248d249e0d288b507020dfc36689190ece510439794b701b20fc417681b9285a50bc5068d41031624fc2f289b10d620274726491b817a533a48cc3810361240e46386c1225908d627a852481bf0f441dd89df046a037c481490f8ece22dc1a6490993de2a7c36f86e724a5240e1d8955e91ff0f0c98148fd8d62179247ac70d0ddd123624680450fe123be0ff887291db173c4e4401f803e543a080c01f0201239e00f8b7a85fb007c17e48c7803e53f245bc01f2b8522d600f95109133007ca774897803e341a443c01f15fd21fe00f8b1490f7007c5584879803e2a3a43ac01f17fd21ce00f8ba090cf007c5944865803e32aa292c01f0a49215e00f8d58909f007c6a54849803e2b52423c01f18e5210e00f8cfa904b007c6784813803e33aa407c01f1a11200600f8d508fff007c5f547e5803e2dda3f1c01f1a091f8600f8ca28fb3007c62747b7803e35523d9c01f1a5d1ebe00f8d648413007c10447ad803e2f7a3c8c01f17911dee00f8a648e9b007c5aa472d803e347238ac01f1a251c1e00f8c0e8e03007c66a46ef803e2cea367c01f19c11b3600f8cbe8d73007c672420d803e083235bc01f16fd1a9e00f8b5e8ccf007c53d465f803e306a31bc01f18a518d600f8b908bf3007c62245f5803e30fa2f2c01f1851177600f8c4a8b9b007c6b045cb803e34022e4c01f15b516ce00f8a4c8adb007c64a456b803e329a2b4c01f1939158e00f8c808aab007c66d453f803e2fca290c01f1a91144e00f8d368a0f007c56544c7803e332a25ac01f1915110600f8c34885b558494b43458016005cb5842bd80f201ac24d42a38936181c24e42879172126a117c22f2ba60f540dd410d821a246a117c3ed07aa09dc99780e32ba64814312896b274608bcab78651297d092e0ff8a548393168430841bb84ee578494841a181b22b020c1c5d7254a019206cc01f1a6606ec641876f17960fd40c181a11a62165c5ab8d2d01b2345482f824b0a56) (ReplayFast.packedGroup 6 0x50b418783d501c60e740c68193067a2814a5b43118be60e7ca16831107aa038c0c58a06873b0e7418845f3804652dc93b8abd141a24fa175ca0d00461d9c9a294410d02061c35285f307ee0eb488482eb26921b4c49f960504f6535a175c023030e1a943b383ad0a9621941ed93450d8e18dc4e982eb103117c6054852d025d177e80e8e4503523e6a27ac45f1c6908d602a84f51dae08d22dac46b172916761a38362846b118411a4521828e07fc4f64513821603da286d189035e4042285d3ed0fe114161f88cd0898f14ac4c8440b898e102caa688da89fb06bc0dc8dbe89e3145446044c78816131c23384591c39131e7068461234512e69f5931505b112d64d894aa895b1754ada8eb4818709e406980c3095a2cb2227cc330cc111062a1815c88371d942d5441787a64f3c16d942f11ba50b21efcf3d278a1e9403c904729a90dbe1b785e505c221d21d4c121285d0e760268416858b0ea41ce87e705890ef613e948a875b152c170886487431ac441c436f85be0b8c2b142a3a2a658248a5417980b6020a0aac1f7285e040c264876f0bda175ca168179285e0fdc0aa888929a905569398bbf0759042e085905f0216008c0aa8d0d06de132468885e303aa21dc67383df0d9250bc0798c1f05464f6c3f4884d29a207dc685436f82160dbc27e815500460dbc68a8b4b1486339c68789792cc232d21b7c10b0046055468a81d51a1a1b2468585150836417c60f415586de042c0ea83db05c250bc07985ed07ee5594a1680230742175c82f8ce9258630b49b2881925120ef40bc8155092e4e621decb5b12ba2c2a1d0c36f021621dc52184fd02010dbe085942f020617b41fb9565285a1dbc0d2836f1486062c6bd862d0bae125c278854703ce17140208941095e535431393b506aa28a21b7c10b03aa0f6c170942f01e60dbc67786c919e60e041e1936510324a249ed905f18250dbe0859509021607541ed942f01e617b41fb9565124a206440d928924fe175c82f8ce906de257461b87d718610dbe6178d3f0e963312085c10b141a12d219cc6b107920f64171833882171484085882507be008c38a82e10742110413986b106de131c0a096610d4e2cc428943a18a42008c38a83c305c2042c41283df067e49dc28185c70a261a9c357833986ea4c0a085c9210a42131c3868a43021616742ef415591ae17b42eb892302aa26c473842a385c20b7c60f4289a2aa1b94917421398a21f5c62441d5804605ae144876f03aa05ac63e41d58512084c151416b85121dbc652828902d61dbc65083811932075464884a50a2a178ca17810301e650b450a85d313f61abc1d084b9117a230c4628c6f0d8e4bac3bb884b0316535428292670e3e17c42108743190e1a34296809f093507560b5876f285a50bc2f683f72aca084c2ea852b03a905ae14482130ede290c151942f285a0ce46378ca5074232442ea852b27da05aa1d0c3c307b20dd42e986af26060b8c4cf8bfa86731dbc1448c7c85471dbc59242898512113c10982a307421dbc64484fd1926108c2f683f72aca1684654870b0bae33a446983388743113c14482a3042605ae2f6876f07ee290c9dd942f020627e4a16818d131e55942eb8193092e065c1cc81e70286013c020816b19be1e12151c52d0546175c9f642a38bda0fdcab2942d04261dbc5938a1519520e04aac94af0e161c7c46194410156218c3bb87450d1a0a8c2eb8ce9084216a4630428984261dbc1448b23193e233c285885f18b90a262f1844f04261dbc2f683f7285e50b4ab2810302be0a241d086c729aa1c7c1de8101257621b443086ed192e175c36185cf182e31921ded42d0bda0fdcab2942f0abe1dbc2ea81d583aa0ef427e43a1889e0a24a16815f285e03cc2f683f72aca178c2af82130ede0e8428685b50baa07541dec3bd2d321ef22dac0f30bc6040430994d1192e16d4467885f18b5184e0af85e310aa4b8c95d871f29aa3cbc4a085ed0bae423c9eb450da85e03cc109876f09fa14321d0c3a1105625ba286cc8d0972321227ec5a103a912e6a68930713f50a26a16815f285e03cc2f1876f0a1e14b414484a5110210ec25c86c729a2214c93f89fb191912e6a6a871f0dda3232144c52b0a5a143ca16815f285e03cc2af876f0bda321414483a1110221c4251877912de1b1c2eb8a3511ee5352227c5d7089e17b41f781fb0316290c3b78c7f18f635ec2a393d30206084c2e284f118f212bc4a086a1268a036425c860709f913c61f793d30bda07ec521876f0a5607541de85a0889f50b406c876f089e4fec63c86af268a5104a6c861f0d3e13c4308852d18ee10bc4d644f18afa56aa227c0d9089e1dbc2f683f718f6559425c860319d112e63b7870b0ba2075463c86af0a2a1d2446c88c3118a14b4431884b20d5113e3b78c6718ae0364109876f12f22c72109c2130bae569a109c76f0972321c27884b9285a05e4a17810301361dbc227815f0992235c43b850d191a31d464f852d0b3624442f18213009e2da4632450d8ede260c3b284f10972132443b85ed0c2614b449d850d0b69184e63b8ccf18d1143628584b10a1a13f2285c50b18f513f635785d10e8e14ec27e88bd1255142e6678c6c89fb178c28a84a51b022042278c4b9285a05e4a1781030136132446b88770ede17b464d8ca9191214b449d859b2766)))) (q (q (ReplayFast.packedGroup 6 0x274048802689cf01acaa8945f033512860ec8dad0201112609c813d03a7074c224449f82de12bc05f8124893740440d68e3888771a4c07b4425a31e45e436f90fe88471b9436f9192836f06dc07b4411803a005c08d43938726128407b440b8a3e03da189c40b062643ea205c6e70dba45f21b9ce2d03663e121b0c34906c21b5c6f4836583663d4a1b0cdf103663d6a189c6db22050c3ea2d93f505a10c2e0b687b2852f10ec07b428b891a10dc124c0e5025d08e63f682311cd60a3c74b4231851a0a4483d421dab8e009a10cd5f126ad06de187821d1bee11848ae41b1941e28420d5c49f09ea03da0abc49b081603da093d64f01ed019621180f68053049c0148361005201941c3812680cb0194b4e802907a6049c176815717a616cc03295230456167c0db81b1297a0a2c0d541b7846200a20d8c029024e0f4c03282190f620a2c87e4157836e00a42a98143024e01940d885d10e1652bc4618863257a02841b2969c824f154c0db8065036221ec2e88ccf0e1652bc05088c3118a218c425823902ae049c2d941578052055c79f8bd51092031437c80f70b322da211cc065036206dca5788c5109621ec66780a10bde00a409385b32146055c9528f3f17aa16ec42480c50d6a199c4b089c30b3203dc14b85c8824f01940d881b704320f0c0d293210b6e5a72032c24f005300a440d927f024d00a601481b106e601942d9837b077e08e4a598878847300a42a9823907aa06c41b980650b660dec04582e72b9606da11cc1b70cce0dcc386802903620dcc03285b306f64c141d295cb0aa507ce062824881d31ac4139402983e602842a980e906e639f439881b7024e1b1c45e88c325121fdc431877700520b2c2d940298ba20f1c38783e5066a0dfc0a293210b520c2c4ca95cb06261bdc3478691043600f4393838b0052229411c931f2c7d07ce1b98553012e14ec2d9814503e50c1696f8064819314ec06442c3833a168c80b40f7860a03da085c74b0e1a0b0a07bc10b09ce03da085c10b01ee144c2088417152e1c34566410b8a2603dca17841102161094956841725562a5c5668a710aba1d2a085c0f7021610442b4c3f90305148e927923f0e6a4942283c5710b41139e0858ab4899316ec2df44499e6604021f4c3790e160fa439f43518b2e148a182c02301ed0b1e3739258838712bc3518b1883330c141a881c30332095c16341998bde01dc9dd8589027a0662163c2c706a201dc1fa81c308920664a8284c9025a00741e98bf52cb62822264c35108920c142f78259040e4cdc2c384f5093e03da224c351060a17bc12c84e7285e081ca6a858709ea127c9eb8506858f070c18285ef06a211241f594e327660b1c27380e8858f0d441f594e300ee4bfc2648207058e3bbc3b044c9825a03a2224c1c306a20e620e1c3050bde09641a88077038611241cb83950992161c99b8207025a0192264c4f5093e132407b444989924c047d9844909ea03da182d45b04b2095c24f830508224f5c07b441181ee042c283434d87ea1d02182c25904ae13d214ac1910ac60c1443388ef060a0bec14a8a43060a219c2b588cf0fc10c160c885630e1a1bb4aa288c30eee0c1426495190ad6211c44a87e0860b0bec0c8856306fa1c343769545117a1ff443983050ad64a74423838f0ece0d32182c1910ac61bb400f830510e6076c386954511861fdc45e837d078e1d1c2b48875050a203417382e90822211a2b4c8790322158c1be870d0dda551445e92eb014e0f5407192770ad20794092812f0ada179c0a180f30a1e1294855850914b6211a0c8c6f305f619340c846f397ae219a376c5d10fc11b361f592ce81a704bc09680d328f500a643c868d0051037e2eb939903d2557403493d4815314b405440c387a2228c1fa88a904ee54142d782d10186091406f45618ba62e742b089fa8c4b0f0c1e485e4897750b4038942e876b05b43d740c181820eea194c8c7225d07460ab83d317aa0ca425d81d101a203741da807713b513e61fa862521790b761e1874705ba13e21c4c3b927910d861c483608d0311fc34045b59eae1b847ac44f5ac7216d427a8e1a8d771d943d54171813a05c2144c00705121b6436b91328d4f09bc9b582648d034c24985467182c605945db4661835a36ba1f0ce57209502a62cd85f101520f84096462d8e0e256438045f38be61c1a315d1430dae4512309c59f20250bde4e782f7033517ce35886b88a9719c4a2a43fb834e3d921cfc1b3035a3cda1cecdb3034e370a1bace9523de12f48d0433184c6096c85f430fa2be45b422e8dfa85d71b342a5829d12f2204a14ac867032306443f0418785d2186205ec5d1028a02f20a0c023030e50bc0a0819306610506a16810702060504011813b06622834187836f2cc20f4c490872d141257c428a8a131205050619882eb2cc205042e885d31001050619881410cc20bac1878023141a0dbc14a83db073a0dd419c88431042172a1bac3c30cbe0504b308661118e17d41ba8b0c873b2484198429585d60cc41878a0d10ea0504b3088670ada174c19c8921108d09ce1ed8273052a274a198c2eb06621ac40118a0d061e0dbca5b90b30ee90cc61988023141a0c3c1b788750bca1c1c1ed81f710fe0dec1fd4331861e008c506836f0623231c68142a787a20aac19882a6861f49dc01183f70622) (q (ReplayFast.packedGroup 6 0x4c6c01446b58a56424c096469f8eca00a2163c6e5058d19ce6f5865988b6443a323d1370c83443c22c911c8c2b0ebc3dc45f788ce291a0b5c16b0e5916666028a408b130fb413b956c8b0b3c0c234845b1e324c5c783442da4f210b41954097812e02822aece15087e388a26ad1b723d2116c71840a581760292264ce21087e38ba20ad4e525a50e7e136826f2122162215ec2bd1a410d7691e845923850ca61fb85ed0b360c94a9a8d7e832306443ea42bd80ca345a016c57f0b0a19f49858015005a029626784ae801300248244085899225a2004c08520961054004849108ee120c6e390452086016c3208031014a06942cd92630f0221ac23784b106fa3cec19440a5810a412c20a80090922371c241904308ee411402d80310cd652143bf935b20aa111430396a0801300246e38085209605cc370904d014a055ca6f8e6500564154822866b073e0d74768875320a6523495b902c814b05cc0048dc70aba0214825839f082a16542cd8471037a410c76896ab096204040d68fab057a1e82004c4150aba1654004806908fe411424590430b3205cc042904b073e1b8482a904d0bfa180c05580a504ae028481685f71cca02dc013875320a615947d5813d0b8a13544a045f7979e209c50d8119293e414a2ccc0850b3115762ae85f7208a021482581730c2a414c2bc81bd1cad1856042904b02e61cd41cf86e11d75157620a85f7208a11fc2ae45f78bee021421c8157082a02ac01445f7882a122c042904b02e600a409794df0dc241322ccc73902e51056042843b2095021620a9045010a371c24a86150b3202146e385f70c8e125405385348c8f02146e38495082a411430ac173087e123482145f7810a371c24a85a4810b02140b98415208a123c22d904306d224a430b905a8b33181c82a4085882a411402d845f0912410c01885990b3617dc30a8677205a0964820864708de20bc3c481b90109191e25881b9020117de20a904508be1a5c24490430062016ca4290bb0f021dfc827886b26b650dc2fb851508dd17de323864b209a414434f8cff2b52262438b4599a0aa1054822845f0d2e1224821803100b6521485d87810efe413c1be886b26b61d4c8298673088a11b42af851508de191c826859f1e764b6222bc85d08ad140e00587f0882b11f420a93eb20a510567d68dc70f963eac33e847d082a09643c3902d208600c49594415a82e09921bec76720a90ddea538b590259064e1fc8183020207fc52e416b820a215c0b5884306ee200466787b7005252e40c9810103fe1eb21bbc7010e1a0ddc1be810112f220021bec3d501460cfc07185c7160d05ae42b816b0209030e061802882d700a45fe802902d61eb41ea80e30e020df438681ff02020cfc0f285c71002050c49e8fa1082a1eda0b5c50312be290c08088010e02233c3db410594e604140b58100820b041432c8bf8820b166460a8105188116660d285f5089e31042fa85eb034a1b6c2fb8c070e1a1664349843a8b33301c39e87230b3230f22fbc5f7115904162fa85eb02d6040432c8bf90db60414603870d187652bc46186b50eee10ec3a24105820a040236dc37706fa30540828c068d6b17d4349c52d0b364eba32cc5f505c20f6c0b5844f180e31041be92a1187505ae0b583810d2623244fe865882d70fe40b54693988227f4349416b82d607fc5c445f7a4fe17d422785f718821a4e3eb8c3a8b3317d4496852d187610ec4b844798b3211e2348c1f102a1104e2f196a284e7175c04b8e6d014103360668a6083e71acc34840cd8d262e340f98bad0ffe03345cf82df08261d945f68bc50d620df413944138ffe17ac3498b8d03e6288c5ed86b3028e1c5ca0040cd8ffe1a4c5c681f3175a0334363840f178a0b8c1be841317d903363498b8d03e62eb43ff86b50eca2fb40a38bc50d621d2c171837d01991ad63ff85eb03e62eb43498b8d078a1eac5118bc517c62f6c17184f117d91a4e82f87fe83e707cc1278bc483e759845f687ff17b627ec35788c5113a1a4c5c682e30d22175c67483d303e614b46a18b9e8d272fb44fd88c91046231444e86af07861ffc0618b9f05c24d94348836d070202a457d41f3889e07ac1c081f28ad7215c2b5853e8d23102c21d86f08d1f1c2c0d046678baa3962315c5d313b9179e22e84592369173621d923a8b3b081406c45258b5e243222bc4570a49146622b944688df115c9ae444588ae1112000c457000111b622b939681ef11bc07b446b88da03da234c46901ed119e28c80f688cb119c07b446388ca03da040c08101ed118623180f688bf118407b445d88be03da22dc45d01ed116622d80f6887f116407b443d887e03da212c43d01ed0f8623580f686270c4c212430fa6120c3a1cfd09f07c10e761cf839c846b118411a44ad8a5612b22a5c3f10b390d161ea8344860b531c182410d821a4e8223cc2df0dd5017e02f854a87bf11e41ef416b82d605022c1c5830dfd123632a848c83ab07540a041c18bde070206dc3f501b5172605f878c8b7f175c9cc8041253d16de16f82e318fd16ce4428a668b5349dc0804295852a1f522ccc7b51f6116269a7815689031fac2408b968a4f14a429380288adb2a342e2456b8ace17322aec12d0051154e4848a9f0aa618aa285d3ab0a15154e54f86db0dc2453228fc8dd1b59144e1c08ab689eb) (ReplayFast.packedGroup 6 0x44608886510d2e0194173861d061a0d62088c69700ca0444186c6af0d6616dc6264111822212c434b865104c60c3403282630c0e1c844c78f3d210e1ffc066430d8ca2195430f861d0f5e58549858015248e12bcb4641118d2e04441c8865109620b9c32b87670a5e12c491591350d5e231c1d694b52961044617381110d2e01941318651061a128c25e86af0d661fcc0718c4c861b044434b82630c3a0c321b9c3730db20d82088c1110d2e019425886510c3e18743498f3d0b6214bc9859087002a005c00584b5095e03342bf86390fff181c78d81f1201d18e62f4968d232d15fe2f493eb0afe5b0431c45b18d2e12c403286af0d6616c2349c4b10d261acc357869700ca16c62d886970a5d1a4e13186550ca21a5c3ff852e86b3098c60084a28223044413182e70caa194434b869306b2585425187ff8e421de630387ae8947478c22d8e2a86b30444349835907320fc425184b102021abc3bc81a08fe7363422d8e928ef3417c3ff435982221a4c34b806504c60b9c32b86550ca2194c30e8621071e585439983590d5e1acc2d8d05f18990d6639081c7039a16c43bc8f8302e60d6426447798c0e113a390c7791c6d1a4e25882e70ca21a5c3b389550962231c2dbc0e31d65044625882e70d2e008c1cb838b033a04442d188e70a5e4002088c38b022116c66df845b1ff913b680281ad1c55128e2f5861f0c3a59fca1696050ec5113e16c84dd28d50e8683f845b1ba50dee77881f11fa10c36199812c85cf143c32a8651061a5a1c173428b8dca1b5c14542e785ce1a5c205865106f6113c396816b0ece0e82227c37b061a1a5c205850f0caa194422784a3020a13b408080a7025a07cc0ba89390b2e1dbc39086df1c8d13b6233840b1a2e0b8c1c09113220211941318dee8947417c186444f86f60c34173869708161ac482f8105820a30821bdc69708ce102c39d884e864b0cac93d430d8d2e119c2058acf0d2e00a417384670a1e195432886530c3a3a9c27585d50f3e128c1bd8ab907860c342fb832506ff07fc52f43258976263caae84c90e162b62186c0290c16510ca3f8ad901421c2c18684c9064a297a1bdc50f12ae00a2173c69708ce2b7434b84670816143c32a86512d0e353214cc1f30dca1b5c88a84651be10a2e88a843f224507ce0f9843f08be383a0f9d1a508ca387a0e1c52b115d055680581ad1c65051632a828a81d31cec2f585d7067e03a40a280d917e231441ee82e302aa355c0ff844f0202338c3f9881f113a1a4c0f94155828a1cec06c80e917e217ac29580e50f7a3ad409781cb03fe2df20a2c0e90e7617ac2eb833f028a14ac07287bd2cc23ad40978143039605540e18b8f03fe2c4a0e1c6b105c6070c0ff88091671070e4048bae82ab309c65e8b532bfe0c5c21d41458e76175c19f8155184e051468d415581d220442eb833f11ca070c080880102aa20320e1c0e9038620442eb833f0d82175c19f88e50e8e24c448e87172bda453c45e88c507fa0b8c4259195171e30f4624838f183243d40a19399018a13b4621414581d2070c40885d7067e2394360873b0e1a0a642db83f5028a040405387171a52392410687bb0f060004469806523a105161bf81a50e1a0f1c38b8d29232a0514ae5932107323e7c173871f048640ba14cc70d0b6105562eb82e313f60dec14c80c503ce050c40440e982aa03a2408c5d7067e239439d81c3197a30346698baf05c627ec2e983dd118a23fc44e836d12da02a40f941c38e76175c19f93f7018a070c6138c3d0ac2310a0e1c44f0e76070c68d880d83fe2f720e1c3c927ee034406289310bae53140a987e918660cfc47285eb03864ebc2d08959013e231409687dd109604245e8938f1935070e9fb80d1018a24c42eb94c502b60cfc47287470e7617ac287852d142620345e38d230ace27d463f853907ea070c2e2480d8ac256c40328d5a83ab14ac07287bd062e3ad409781cb0b4103a6a1780f3141a105c39d85d7067e07540748c270342348c1e485b70d9213c445f8d1b08ce084e072831681d325b40ea83db05c24f949b2881910364a2493f880d04260f6c170895d01d2357a406ccd912ba3032400c1ff171d1ffe0ff81508ffb1ffc3fe846508c637fa3ffd15f1bf611a48bc47fd9bee0f848b147ed88b647fa3f5c45b08ca47923f4c5d719d11f9e99c945b06c51f8622d8ff68faf049ca1f87b48fab1f5421f845f1c2d1f5671284652355132626491e71c5e116c8da47c9a436119472047b988c611a471547b7a62a20d43b147b5887648da3d8d46b26a11ebe726920708b647523c6cb8719fa1ac460a47859c6e46f42349236818303042e2477d9c6e1dee8de877988b647ba3b7c46523791d460b9966f007a3822264c4c9234e117c70944c988ca13221f7c3ef0bda3ad443b85a087df17b41f793d303f6062c48a46618cc206cc0d38dbe8cc3198479a474b8366383a3a2d21123c659ac8024741a47e0f8490c4739a38a48642328e3e8e4f13fc497812e8a3f047428f47259f1e06d48c34721a21e44a42328dea8e2b116c7024295852a2192388c8c70d820dbc8a9470983fe18d237fd17922be11648b646f9895622ba37bc53f02c2203a379d31b01c60ad2063c62f018e54a2318ca150f9218c2378c43b226d1bb688c912708b637d2375ce3308b647aa36dc73b0202))) (q (ReplayFast.packedGroup 6 0x20401d82210476181c834802f0db25a4422391be847700b434b83ad0caa195c040803b04421d9c1c8823b0afe41a211dc6d90caa194c01796910f7e046407a82b305fa08ea1d6c03b04c6195470b91ab0ca2195401d83ad23a9111e3df811906f50eb601d86570caa41cc34b8655005a020401d8221005e5a443df811901ea549c159946b23b108eea3591d68443096486582590afe431a01dc08104b21a5c01d845b044208ec2bf90d28477088434b803b08b6020401684a30476111c30386d9241108ee251830d00760884018869708b6020401686570ca2194c31e946b056615fc39084dd00b200c430e8621075a1efc3e38119281608ec0418335035a1ccc2be8ffe8e4314d4297908324160eb4428828f0f8e043cb3d457f8c0e1a4a251c03b04421a5c22d86510946481c25ac767072e0c1a251c6510d2e088404082630caa1de2223c03b00b2088401884470f020c1c0d28082888f088401d869708b600b432b86510ca64c7c223920320f60c1c2a281cd1ef5111e47886d920f90eb684188f1240d088634b803b08b600b412c82630cae194439090cf20ee23c402c87bf0232549c8f891f728d61d4c15995bd23e900ee13182211c36098c110803b0102073418386071c490c1e34b85a4844300ec12c82630d2e0c1c1108ddb039a16941d0c26304b202043038de0860f1efc01d8081005a098c32b86510d2e187c31e8307007a23c411393351c6e0bec6c881cd12ea0bfc02380a50b4216942eb80270bf65642183c2631b9a0c1c29a852f0ce63752183c6071ba9088601680670076046407a84f70566055604082630d2e51ac71c81cd0b4a181c728403b805a096413186570ca2194c34b8221007605541d08e211bbe3924b4893950f7e046407a84f7056651ac72742219b52368c6d08daf00ce00f4b4887bf023203d427b82b328d636c20aac2210aa2020401682630cae194434b8dc91c3e0c1c1478155045108862a8803b005a096413186570c7a0c342158827105e04643b985451b8a019c07a84f7056651ac6e8415589620444298413380ce111a040c02d04b2098c17386570caa194434b81730ea204cc0d496910f7e04641d686970caa0b9c1318259005a195c0b98155010204cc32984c90ea219440d496910f7e046411087c7105a116c7ba830d22a1088670490c5233e549c07a820f236504ce0aa80810cae0b9c0b982630caa194c3e581331c1246d47b482211fd104ce0aa87cb0872020432b82e702e6194432986970c3a04cc25192270e8a00647c144a385ce09640aa87cb02660534040865704c619543a88173005a194c34b863d2d220a3c3e3940b105a020c0d2830d085616842bc84a30aa215fa251cf491e6208fc7c4414d80b2015c7e1413382aa020432b82e704c619543a88173005a19443298e2b1c5e36ac6dd9691060e154409987c50f4e05320aac65705ce098c32a875102e600b412c86510d2e0554713430d82220c34014415581da435490896910f7e0464a93921302ea3c343c78675242e1d4c39c40eda35a389c22d91de810307340aa80ed0cae0b9c0b9802d04c619543a886970ca206a4b4887bf0232020408041a9894646c2040c02d04b2098c17386550d2e0eb434b82e704c6195401682590102186ca93840128d60acc11e8675096a1352076c155039a195c17382630caa1d440b9802d04b2194434b863d09d6011c2d285a101da1e7c2be88dd026a4efc05d84d5025a009c07782fb0722014c113946f0f7e0acc08c83ad2b7a186a076c25902aa098c328865514963a9c0e6865705ce1d440b9802d0d2e16842c981a90fd638ac07683ac8fd71fac251845b0db247943a991ea8fd706b47f4461ba18a116c86644b5aa4e1004a358753056603d48f544018fd646ca1d6ce091c3237641d6837b81ea083e159946a8353195432884eb039a1a5c2d29687005a03bc2004155839a098c17386550ca21a5c3e581a90b7a05543cf85a483531f2c0e6865705ce098c32a8173005a194434b861d035213ac199930b06f6083c07780e508031cec2cc437b839a1692107c017008e0734077815d01ca52ac1c884ed051e29440ff8a6e83531a5c30f861d096905560e681010b4a180c0aa402d84b2098c17386570caa194432986970c7a0024016910d226244a485a8de906b21f2c7e7912d221a083c9f591330dea19d44ff814b0d56186a00cc55103520062016c4010cae1a5c32a861f0ca619448a082630c72421c7e880091bd600bcb0a8f3d04b242dc02c910f0d260deca5580cd035a4acc5158083227e1e04016931f0a7a512a349c5350aeb19cc29744018d2e1a4cb0a93eb0aea1a6ca3587f30c0e10023f9c6970d261a6ca3593eb1dba585234dd6150aea4fac30a85350a5e0fd4339875e8d27098c32a86970d26181c376469384c6195434b85350a5e1bb4339d31b0ecd18e6339911c8c2b181c9f584dc8b6f202c41a45b18c2a55ba2bfc1a920110c3608884b104b2098c17386570ca21a5c2988173061a0a0ca2587bf0232175c2bf85b1075a51ac1ea956e8b63187c30e9615261617a400a84af2682182a2bfc61f0c3a44a46f4845b223612d6b0a930b2d1e4d021d6c3ad1c3237648328e2c875b116c3f5952721990c3632b84b10a620194328861d061a12c4a4143599bd2116c88d430d89464c2cad7869b14ed) (q (ReplayFast.packedGroup 6 0x194c040816b01ee19cc8ed416ba2d637dc82b90f90ece00bcb4886d9051e0fe43e191670fde08ea07bc0190cae195432986970e6e03dc31b816b06060a3c2f986ed064a1d9a0b5c00920e641c436c8af081ef1ac438585dc81031a5c32986550cae0064002852f065200a433980f680bb1c3431b40058d2e0ca4a0b80190cae195432980050c0e017404080f7a82e1bb408886d901ee087422d9209059e51aa07bce051baa39441fe828f11e251aca3487c281031bb48b590731c2e06e4223805b235501763038651282e19543d740358ca2194c901805d08b63922002c6970652505c00c86570caa194432980350caa001434b83290032195c328946b0bd60b3c30685d5041d001634b8329282e006432b86550ca2194c3028229000a14c40aa8759006b0dc40b5877b061a1b6402d91f0800b1a5c32a86530102006432b86510c7a14ac08f8eb301ee14f40028e0b1b9a38dc6c78303097a301c1928104800b14f40b5877b03720c1c22d90771d2a0dd4223800500690c1e8d0906900b6111a114c6970caa0ca4a0b80190cae1944114852b041f505c07b83071bd6382c6e68e3707fa0a3c47887c30fde1b64172820f1c710c1ea0b80f702d61dec0dc810103ae01dc2c28055088e0c1a114c6530ca2195404086570a6212c407b8229061a014c02a8584845337ac7058dcd1c6e0ff4147830304521d9434743719bd638dc36c8e388653006434b861d14510c3604080f703720884183d06908b641da110c02f1d1a40e2088c1111ca50876018845b1e1645d484190390f820cea0b5c6592239055605f80b709dd04468ed845b2415043e01e96bc807714d429885d52d4e1834034803b2bc60ca406f40fd80321a5ca7284c328d656fc0e2841d20f103de6fe916108b645ba056c45b23ed02068e091f308b638ea021c019081900ee9d1930f09dd00b610e93a2803305540168019056e010a00cc03b0d2e421c30e930b0ca202b40aa822104b2098c32b86530c7a37748728fc721e640ec01880191e9607344ba82fb01fa089a021c6970ca6194432b8263007608840569087061a18f407b80310086490c22990208087088431e86970ca6194432b8263007602b4843830d005a055407b8031010210ac413882f02321e243c780430cea001c9f581ad201d020634b8651010200ec11080ad2c2a421c30e930b0c3e1544087900f1e6a07344ba85a5063a5a3405293ce821f08842a8863d0d2e194c328865704c600ec0569087061a02040aa861d261603dc01880fd021e42547a393eb0d3607344ba8007070e0c741a08a81295a31aa07ec7c7281603f2087c0310c7a1c6a07bcdcf1b7e392471b803d27d6001c0a587cd10d64c7c38d842a815b0884016811111e21f0c3dd87bf02320a3c04080ad021e03dc302869702aa00ec79e825904c6187c31e9615210e0c34a55965302d63f14730878f014a19d4405901482d707c40b58209035a376c6c7814b014a202c71e4209820214ac51b416b834a0822088c0ad021e00b4110803b04b2098c32b86971b9a40dc01890871f6a4acc0d69099100e1d4c84b40f7815a043c04086970d2502b60168155010200ec34b87cb015a015407b8447034a0c1c0d686070c2a1b64a35902681ef00ec01680810cae1a5c07b86070c2a1b64a3590ae81ef020401d8f3d04c600a4092869701ca14ba056c03b0f96055404082630cae194434b80ad1baa36d4303852f03e200a4428814106e102b6346803b08721a5c17380f7108222cc41e927f0f9600b4110808104c60db447887bf023202b430383a11b86052c3a140ad844200b414786570ca21a5c01481110b4a0e5c1ca816b10a202b2087c10f04c638fa087c6572136055401686970442096487582b70ca6493c02a8031010200ec79e86510c7a23c414784470f7e1f0c3e381190fde20b436c890105ca492c1fc946b210e0c341ef85b1202e10ac0828161021e14ac528415584420554018808100763cf412c86510d2e0eb47768f1b0f963b24229d2b327d6001a1d6c22102aa00c4040803b1e7a00b412c8657075a3b3c77588f10f961f1c760940b00ae4d1a1d6c15500b21a5c040803b1e7a00b432b908708a61b641d644539db63b1c0d68446875b00ec34b908702aa08840408f3d005a195c9f5869b28d63b7c7658f2d051e27fa0aac221010200ec79e802d04b2098c32b86510ca61a5c30e8d971b2a366c6ce88f10f7e1f1c08c882d26160c34029915109ee364c0aa869b1b3108861d6808100763cf401682590cae1954328869704423b547828ee700b2111c0d690871d8508861d6803b005a096417386570caa194434b822120da432401784390d1a11ac8de883f0f96226c7f794790dd108861d68055044200ec040802d04b2195c32a86970c3a128c01784472d2206940d687bf023212d43d284530af6470c86386750f1d12d67e08feb0f1e562433a85791fe5128e83486070f9600a47d78141035a07c43b38397110d111e0178e8d2d210eb6040803b005a098c32a86510d2e383c36c8e1128d61a6c70542218442020401d802d0caa1a5c36c91d928d61a6c8e242218caa19448ea403b8442195401d869701020eb42bf91a08477083c17242218caa098c01d8221075a1a5c040857f1c15088601d86550ca208848de83ad0102181c25a42218d2e0eb432a8657005a) (ReplayFast.packedGroup 6 0x2bac12b81af22c905fe7848ffd03e2029c74b912104a60aac1188aeb035e095c8b9416b82460484055816b02fe116478491211d2e43443368ffc82ff450c7568f2323f23d1487680b30cee232a0b5d1131e0a3a448d28fef292e4322089c4e31c0503f602c83572a4d03ee017948481ef3ee43b340b18b4a48da02fc05f016247e421f921a8163118c22c91e280bf471c8d2845d236100d68de923708b247ba00cd1d92412116c72840138db2010a002c2e7000a195434b8013282e096c32881a9008603dc00c84d50ea61b64016c4011c59006617380050ca6195434b8013282e096c26480190e6e00b2009c0f70cae0b9c00281730032195432886530d2e1874009917b2362489c86c803d20721efc08c803504160ccc7158f11286a017c3a98006806b006417380050ca2004c8bd8653244e195c0b98655236200f481c87bf023243648f1806701ea03ec27b80fc802703dc002801905ce194c00980350ea643ec8988737226500d6009865705ce00140b980190caa194c34b861d0c7a00d41058333210e1d4408980b100be3bdc789931d1d8902c685f90dd21aa4fac058405f80be38b48be9435245e4fac9094115a18a46cc02f8f0082271f3498f82270fa6502c089917f217e45f477b8fdd0d3a0b04012917727d64602089c3031c5e0cec78a40358cae0b9c0b980190caa194432981130f9a4c7c01a910c8227006417380fa821f186c6ec40fba1f642d488d806711164ba4894939f1f9e0cd4899857d29c902c639b90de802718f432986510caa0b9c00c80050cae05cc147810f0f861fbc3df81190c3a1a5c132820b01ee004c36c8113022a479486d917d05660aec44581812426071480340138c7a194c328865505ce0064002865702e60a3c08787c30fde1e5c3df81190c3a1a5c132820b01ee029c04e8113022a0aec08e84eb0202004c07d8330802706bc0da86d91d46401c7c291b3006e12f474e80b10025045636c91e501ea436a089d46b0ea60acc172811307fa42fa089c0f523d245b439b91e6821f00d4111968122bd03de32b82e7000a05cc00c86550ca2194c34b861d01ee0994105922b2372438489a91eb006a1efc36c811906f648c207ec2b328d6489207dc2b922f903de17380050caa1a5c12d94170075010e1ac910c80771bac8dc4035807a512c401903922620a3c913402da2be45b422d8dfa800b001412d8035005200b407b861d0d2e082c00c86570caa19442f58043089e03ec01d942f01fa165c2d581b1021d03ee0168035005217ac34b967d0a6100b601a80290d2e14c42ea800504b6006432b86550ca2194c30f860701f60294089869f022a29d4016942f14fa29440b5821d07ea462c168870d2a0e29aa0b5d46f14d203e477841158d2e00d421941138c3e03ec052803500521a5c07b80050032195432886b10eca00a430385310baa00b4a1781a105c643f4778821d0b6503ee01a80290c0e195c328853d0d2e00d429880290baa195432884ef0956181c32980051d6617fc07b825b003229dc07d8069261e199c08a83f303f629bc35f851d07fa28aa07dceb30a62195401486070ca61754258861d0416195c31e80fb0db205ac089905d1cb20ff4537416b9df23c7c78e87370ea63c82089d6531d1e3a54b498e7681f7044c004403581ee1a5c00286570caa194431e8121024603ec01a80090aea181c29e81139de23a0488784bd2ca500d607d869702261d9401a411381f600140918eb301ee1a5c00c86570caa19443b3852b0c0e14f40828607022645841fe82050341044e03282f081f70014053812101ee187434b820b04b6006432b8655081a03ec352810fa21245ac089917481f7001400c840d02463acc09080f70c3a1a5c105825b0cae195432886530c7a14ac07d810f02d605fc0048e871dea12f4149965282ff044c0bf903f1cea3b9433b84bd052200dc3e7417f86060a3c111810513321efc25e8425023239ec3c78e5c8227430c83181131dfd05ae11c8105097a3a6a087c52b081a048c88c810f051e0a44734410f820a1abc0bf81a081f726f408291db097a39e472d8e991d0a044c73940f78d2e001400c86510ca603dc07d92430c0e49a207dc6970ca2006400280f728561a5c3288019000a03dc07d91870c0e466207dc0fb0d2e194432a86570032001412d861d041603dc30f816b014a083c08790f722a60acc15c946b24c9083e29885d50c0e00b410e913928de0a0c107421dab82060c0d8402d807e0554034802c82d71a5c32986510caa195c00c800501ee03ec29885d515a613bc255816b00d24c3c08a83f303f64e1c35f832e821f1a5c32886550cae001412d861d041643dc8ea9207215a043c07a416b8d2e03ec29884b10ca6194432a86570032001412d80f702d643dc8a990ad1e561e6c75b416b8a622b4ca97861d041618843039387065e541c19586bf05a225a4b21946b05f103ee34b86510caa195c00c800504b6187410580f70242048c0b580fb0c0e14f489c820fa37a42548f78f1b2d26439207dd15321ee3cac75b90ad056e0ff407d91d482d743048b9916520c2440477d83232d2503de01480a7006a02063b386a5233100d698d852e800b006432b86550ca21a5c1949417000a02043d7877d006a1d9c2d2842d05f9020600280290ca2195c34b852f10a20ca4a0b80190caa))))) (q (q (q (ReplayFast.packedGroup 6 0x268444b421386c6061e179888281ef1d9c3529109070e02e202ec1410a7e0ed4407401b8d1a050401480f700ba006c123931b079e097c1c58391072e1bcc08088c70d82061c29f86370426203c35c86f703b60f8c1a48d7d05d20f147ea81350c324ff40628936830f00a498d88c707220e2c0a08747050a171c2d685d325be17d43d68701108603141e483e3030d0a161c8836d052908ee3a3802926361b04463839107160db411d8749117a230c3fb91250d9e17743f1914f1b0a0f1c142878a84771c3411d87070ace155214ac0292636231c17e8384848f0e4414a42138c6e0b7c432401b80ba1d9c00d871106de021e01480e50f7a04bc0928f3d0a521bb44949140803703dc00d865104be021a00dc02901c6006a02ec0f70052097c3ef80f704be084c014805d0c6e091c06c82e300121d9c8a988c70526039474342478282017429f800501ee084c014903307ce19341cb880f0d6e05843d5931b079e231c156824705a20eec27c81090dfa4bfc17e902080bb03dc17c805d0ece40cc32683970cbe0d9c43f405d828218d4002836d0d1a0c1c43f838f072a197c383805d00221f64391929d100a1cf2008c3f500210c1e3d58305828218d40ff85e485f303dc12f800504261ac417c9153215a0a3475b8e4d21ee0acc01483050d3219e433e82d5023e0f7a182c05901f61dfc08c80f5240e11f492342f980521ac41e4800501ee084c346814107ea1d9c32683970806091c27c8699055a573c16982d1077610242d7957d0d8e1d5438185c90202171433085c7008e1d3c09788c50a1e5ada156c00501ee084c3b38397048e13e481983b9055a150439487170e090ab607b82130ece0e5c3268141053f239c0ce859f201d091e32681410d2a1b442d188e7033a403a109c651005209ec1238907287a039c18b869881ef03dc3288213053e09ee13e827a853f084c014826501ee19441528247120e28a418b943c84f7250c27c421384f600a413280f70ca2084c1528ac3045a04bc09284851e7a1d9c14a82ad062e123c28882f90d4a22dc0eb933107e20d6c14f42f9a336442415c90c2855b1d9c34c81f705f219e499888b6842703dc13e86c10052084c514427b8052099407b86cd0d8209f41278a2909c20c5a043c02926ce09ec04340f784ca00a432b82ad060a039c09784270a4e03dc34c81f70cf21d7207bc02901ce03da182c029055a59841568657028200a40288237001a002c0b880e10a4e049498c811b15a60c143b38306860b0f9c19542ad8cae00a4156833f07d610141e58237060a05c467b84a0867f0ab434688c70ece100487b91531c9a2c141af81a10e5a17942e98959118a212c44e813b15be145401888070dd10ab636687671586243c01483f1045e0f54071833f055a16e438e827b13e1124ead5875c806700a401980b888d703949d34457828214fc0ff86b688a700a411d81ff0202598447a423b828208ea219c67d180110b66f5845f223910ae07188e085cf05041738812884b05044738b4688031b04463919887bf3934915845f240d0eb6a528359813a0d621d3c43f1b710d9e31b870712f21772160c3670c0e0b021d0c2c11b790e366e181af1c090d9e0d78dfa86a349dc117430584ca09b4026945c8503115c236426b8a56039436288ae83df22e4155865b287906260c485ab06ce0a043b341898b5609ac0f7818910ee165c30283510a660e3c57a8969132e150c182853106ea03aca7b843b247610a40a34375871e00141bd426b8b560dd42cb836704d6029c1ba859700510d9e1c6876684d70dd42cb876706ea3cec1d08189074e4614135836700a215e40ab43a7a82e055c9a7826e874305fc73e437b83ee223c34c437592f60624a0b87311a9d07de00292d283df265c38b403b8faa00ea0c9c1ef005207dc0c98ab683df07bc0118ab683df00a40f78a5d285a105ca17899f15320dd453941ef805207bc0c9437586ea0fe401483d9155221dc080851305c600a4b4583a715ad0dd69a68ad686e31254a694359809604ba19dce25067647ac3ea83e123fe19543c392d30cf20b6219dc2730bf6389419d91ab08d20c948ff433b8bf6288c4694331837206d40d78e251efa1afc7ff4325865600141fa92d30f621d6a0c1c1f70052060c0fb8a6f064a028401481ff14a2105c52192748307060c51c4325864a07dc537432b800a262a192c02907f20c941958a50864b00a4192841714d50cae0c181ff14710c961928a7c8653060c014432583ee00a40c18a39119e29da191d19122d611648ba430da24e116488c43078e2e0bf408842f9a2ea1c548b542e782c21e42172c12303c9088e3218222814730cc05142c1835e37f20f6d55d03d905060a08028856f0a5c8f640ada38a02b471f425380ca55fa11dc70b01990306060856c847347343f68e4483ef1cec01441f38a560394a5681f70f7a04bc1d786c5008223320d4c1f3035108c66f28de708b237b2114c04f2949087610e81b9036a369210ecde303663d32107d4df02ad081690891bd087e47ba0c0c0b1092605fe33c816b800a1a62058c0ab02d611ec01a81c5087602c4303925882d711ec091812102d601b434293cd015606040bf8f452032029c0588209035e095c8c6417f88b205fa0c0c06d02424f3409191131e0a3a447f781f1014e094c83682ab051a) (q (ReplayFast.packedGroup 6 0x36bc7ce8ebd00aa1d4c7c78007090611dc3348f6f1ef600c41c1408f80e600040d98e371c8e366c3a9848308ee001c3a58e1f0cd20184222883310d604a48928e48810f01cc00081a500523e0c0d992112c6238aa041c5ef010200a402e87ab26361b041f394650c9a01cc008946725be16f4019808f1d5a3a0c37386dd1d423ac429787530106021a047c36d0d8201cc008808f2286027c146909c813f01cc008831f064e026e17e9254803f00a4040931b00e61d3c99e862d0792007a047c5bd0bde0174326843b0106021c38f808f000205041cd83c90c6a197c2ee816107d1023e2e385bd028617bc02e83e70c9a020c043871f26421f8c93d90f50d9d021e2dd8001034a050401480cf0b2611dc23f812e810700040d2814100524ff450181350a4a027c092408180e6017400d8001002200a409d862501061b0439683f5179a174c28a84a5118a212c93384c50842031404389772ad617bc173876701021d7c812922b087615f42c380b10939021e00d80830e5a174c09d84a50c4a2f343a381410f22076c45e87b3062a0a72041c001034a00a4b30801b112225dc175408180361d9c2f2801100020694352807300ba49648c8914b1d5e0a3485282510cba09ea039c01b0052231c98d88fd0341017602e803300e60b7c127819080e701741f59465048e0174014931b006605042b5805d00524c6c46386c107d65194019800100e6213c2e9864d04760e442e589790aa901ce1e480110052450c00081410d9213c43d68479087606b40558dee80bb00cc00d81a106de158c3b386b122a642ccac6813a8067007c00d85e500020d9c326865e803f006c12785e4803700040a087090002069422b81410036007c1fc8001034a1a946a3881b24fe1ac4229936080370fe400d897700660fe400081a50ece167c8a0401b87f200cc00081a500361d9c212401b80360f040a0889907ea00cc1fc8001034a17bc3b386a50ebe0ffc38f881d0eee017429f9385019901760ff800080670b8c00dc3f9060a0006000810100363d8c014401b80021adc43f86b100361d341718141110e0f7435288ff0ba21f92000c011028200a40008f3f2bde176407292770f7a15640a7803300ba04942d790b328d61fc411b81550981017601487bd029e49dc07285d90136017462a90b310dd00ce0008f3f003600ca02ec7bd029e57bc0478121055d000600d80110002017446386c10ece454c93286dd24b10176000801b005252e4019c0110ece0bf438b80b924ba1b749364001802200a40008ba707aa038c50e842b014e14bc0f281ef0d0a1a0c24e81cd04d9000636088c700361dd436088c700360044014836f014e0acc019876724b23934163922b0a5e00043c0877f0f064c7c08c87bb293a083487b82e304a218dc2fa85f9215a4f642b04033803600440148b7107ea029c13682450592081c47180dd01a2276c487401b80524c6c5eb81008023006c008825908310046008805d0036096448740118066093c00d8259002200a4b3088c70d82020202ec01b04861934019836f0036096c3b380870e2100ce00d82550065004600d867f002205ac12180110596006c12a805d00660dba02ec01b0ece095407b81a50cfe0df46fa802f00021e04435931f00ba44643c3914080bb193c237944b09620a0c388401197ae006c12d802904b209543b3801120c6074445b401181a6004402e814900e60fd400d800504b60694a2d80831b863ffc02d844702b240920a4c14102920b8c3c8830b102505260a086350cbe05b43ec408380360044a2d805d01a6096c01480831c4a052472688c7051e1b943ec85f91c6614a414b414980e60fd4008800501a60562041c01b002201cca2d805d07ea096400280d3034a020c8ba805b088e05648cc40838282006c03982450022068c09a813100ba0fd400280d3034a052402d8083088e3e8c0acd61109261af20a4c01b002201cca2d805d07ea0964069825b034a05240ac82cf0eba482436c86df240e47acaad81d88293006c2238201240d020e180802f034a05e43c093230291017600d8073048a004412a825901a6096c0d281410052002402e81a3026a1d9c8848f5d28b60c048938df50106074435c408380360954004802f02f21e04041931f030e454a041c2010035017600d8255001201cc00880d304b606943b38df51fb6015c017808300ba1e0498f818722a60806b0889430d11061e35686b126b101ce00d80d304b619fc980836f00e6061a008c01b04aa096400280d304b6069433f80110d321d9c980836f089637d48848053001250ec110915a830f00a409280e50621034e00d825901a500463b3801081a7034c5d3802881a700a400d825b0cfe0504980807700e6034c0eb8125091e039c297403380520f5407192770569006e0028029003602ac34c86790c4e07dc05382630066050414285a3042608040c3854a84270504473819d1fbe1b3435240338036050401480f70066001413180ab0d3207dc31386790cfa09f4109828511ce06742d1900f0db24042109c213050b28c43118766842705040ce85a3050900ce00d8033040300a4002826301560dea019c01b01ee050401480330ece0fc4002826301564d440fb8623042500ce019801b0052001413180ab0d3207dc10040f7814e00a2019c40706de00cc07b4285866e) (ReplayFast.packedGroup 6 0x4160c98515157101ee0b581f7145d019603d80651ab901ee053807b0e4e0e4a03dc0a7040e58ec0df87a500f20e54a0b930b02ce09a430e81e502fa160438c807b046e0124109407b845a0c6c0138125017e0cfc2914065840e029c0eb839500ca18743458269009a088411b4065840e4c2c05381d7072e0e541b68143040e0054005807b04d2086c7a08785089a07940948221046e245c2ce878d0c3e0efc17484af061217143fc87f50a72216440d851b05c60bc4082870f00ca173c2ad4207814e06ac0398f4104de0e3c48980731e8209a40398431009604941038a8886bf00d4371923e86b74474894843f221d0b0616091ad234211748dd42c18582477c22c920e858310fc23191ec80030b04000426b84d600021a9c9c700010d362b48000868b0dc4000433b86760002104c20900010d0e1f78000867f5b04000433d889e000219bc8d1000103a6074800083e707cc00043278fd2000218bd3f70001070e0e1800084e709cc0004085810a0002189c6b500010c4672c80008617131c000421f843e0002183c5bf00010c16273800086031fec00042fd8bb6000217cc92d0001037e06f800085d71aec00040a981520002173c4b900010b969bf800085bf106c00042db90be000216cd3af00010b462568000859f4f4400042cb8be20002164ce6d00010b1e20b800085870b6c000410d821a00020e4c1c900010ad675a8000855f234c00042ad92760002154c82900010a9e16c8000854725fc000429fa7da000214ecf3900010a564748000851b2334000428594460002140c7a9000109eeb46800084f35a540004271a8fe0002128c5910001093e9e7800082d305a400042479b16000211dd3cb0001088682f800084274e64000420da7ae0002101d3ab000108069f1800083df4e9400041eb881e00020f2c5e90001078e2fe800083b317ec00041d58b2e00020e8c595000107362cd8000837717b400041a38eca00020c8c52d000105e6295800082db184400041618c1e00020adc60d00010566305800082ab1824000414f8c0e00020a4c605000105063018000827f1804000413b8bfe0002094c5d70001049e2ea800081ef1a34118846108d2442a071d10f08d237aa06dc6a1093d036615182c7206a488a069c5eb0001033e1a68000818f00042f580a2818756cc9c180fa817313cc3378280816300042f4852b025e038409681570a161394269861d0c3e154c8e9811281470fd4195407d8002040429585d5263607ccb3094ad01ca1ef41d883af076604bc095804100d2028c2f493ed26fe110475a826b277e0cac340807d1f2a065c1cc831281470004080852b0baa4f2c00081010a56039409785d5014613a42e081d48147122c2d0409f8002175433c8cff24de1b4a047c45d08c238c2010c0210b89022e00083d50bae07a4000809f07aa022c1fa85eb011e0914121827726262e644b081bb266d027e00083d5011617ac047824301b620545cc9336811f000482f80a30b52000482f80a306a200441cc8197011e020c1ea83430bd6022c00f813f033a57eca4792fe81374284000408f8002417c051835100220e640cb808f0c0e1c5c9c3919c811f000482f80a306a200441cc81970686023c2ca80a10e2e06749c38bf71fc5023e000905f01460d440088399032e020c1ea827724ee0aa43fe817f0ed5021e7f48ff708b2400a041c00107aa417c13b83430bae07acad0903c8103102c0c94073893a049a02ec03d20610156a8983a080674be4000401faa2637f2008c73b000300443268011003e00040d2876712ee1c5c17e859f249d004600f8001034a00441cc890e80531a0c00dc0732615004600f8001034a0fac01985ef00360f340a0802901c64c6ca3392ed068a26fc97e80c705fe20dc0c888a7115e006c00081a5002200a402a862311aa2b9c05581210b4a44ea02acf951c96080a019c01f003600040d281410052239c0ce80e328ca519ca2682fd0c25007e00f801b005208ac071805c803f0154019801f00360f4400081a5002200a4071808104560e1c94596b5054e0cf41db86a9157a056c319865b01222b9c7d98083093a3e9c1a9859e810700040d280110b4a1f5a040c24f0ecd01ce03785e080bb015400d83d1150a0aaa02ac01b0052039c94583b724f6006c01480e72516576402a801b0002069400881410ece3dfc473819d084a0b0c80e85270dce402a02ac01b17fa00a2019c01b04f22a9c014401f8186006e02e80290036007c06c864d000206940a080730f560f9ca3286f726361b0401993fd24f60bf435c8001034a169c89293bf096500ce0008011005240647ea843b0dba407c05587530cc2001ca2687352041007e0148073000206940a080810c9a4c6c360829f0052020c062805d01024c6c36083e728ca01cc000803300aa021c2e381e3003e0d24462811d0fba228412b8270810f01cc014808126361b0402e83e728ca372ca26809b229d0156014808100ba020c2af931b0d820f9ca32807300aa372c04386e70dba5134047809b87220bf2047c6c1005201cc000922724c2048cb098e49035a490c2bb9020810f00441c8871701350156014808126361b040398001034a00440f180551f2e06cc91b96311c810156040802900ba1eac0f180dd26361b041f39465079e01cc37386dd010e14bc50982e5011e))) (q (ReplayFast.packedGroup 6 0x560c8801b02fe0eec00d80290032053c00d819102f200542178055006a0194053807d04c6019401b91890db2461a01bc1b500c21b6428680371f2101860d78725201e00de09a8306806b053c00d819102f20054217863904c6029c87e807d014e06bc0da8fd11eaa01ac0208327277d006600c9153003200d40c88179002a10bc00d80550dda455c88c8e87224e048425e8ef50a0208841308c390526002200cc035032205e400a842f0036015401b86d900323ae48ec8263052212f4206919b07fa275c6104037806a06440bc8015085e006c01b87af240e475409082631e5610345828501057900de01a819102f20054217801b00aa48048e78eb108b6391c0908f2704b6098487896bf214d00d600d802980aa3eb479e81248037006c1dd8035006e053c0148122806f00d41dd8029151100d61dd819102f20054217803700e600d4103864700fa0d7c1d481a3079100de1dd801b032205e400a842f029e05240918037046239048e3845b23f100de0908149029e076409f819102f2005421783bb003601540c083a91d5e47348ff8f25052212f401b8061015a1714845811f203a07c41108b88815b01540a78eaf02423c9405980cb0f2605e42e180ad203a07c44ad8b890ed2381c09884f48293053c00d914a823f071415d40ad838a15cc09e8304803706440bc8015085e02b40298abd0292006c18686dd023d05260bc943c815b0644056814903021e140a78029047105260c886e3029200a418641498322053c0148640815b052414d80ac8293052414dc14f1511052693286dd22a5048e0569258823f476422c9208815b02b436a86e322ad02b692d86d92295005602a80d3002a187408f80ad0ec1047e0bc8191029e014c0b58a88802b00540a7811e802b005409f811f8052048a00ac19128d6047c0848179002a422c19e801707ea034c31080550292048c092956d07720ecc06085710a8d05264059314823f06448238123029e047c0bf82390322411c09180550292072c10941498322411c091813f00aa034c30f81790b42272c1834123823e51ac5068179032205fc03980a700fa0bac1e4836f0069047e0c88179055d00a602a8191005103de903845923a9006e02a8191003502b61d7824e80ab064402a81d9076e048c0f280f72c2a04ec05640f780aa04ec0ec80f680ab015409f8149076e048c0c8811f037e02b208fc13f029203de1db81230322029671f923f08d2471202ac12302f2064402a80a501b618bc30f862701ee053c14d907527d609c4389816b00fa047c9e2812302f2088418481ad205640a439a901c861339346cf86911b850a6e02a80f7029e02943138123076e06441df8239876247fc8d584691c4903de052862702460edc0c880f702d601ca07bc0a50c4e187c0bc93a70246036c05d83b70322252c226807905364b4c3c280e301ee0f1408040f782460cea02ac0550776064407b814f064903de0c8816b0cf219f41db81230c7201963be86d923e20c248df405580aa053c032807d07760edc0918191047209ec2bb80f70f5d0f260bc81518442054211cc05500ca06442d040f78322048c1db80f704631b8c11c40f7846203dc0d68fd2878f11349868629002e151a02ac06500fa0eec2e283b7024606443c280e300e601540b3931506771b6424d405583220edc0918073282e05e4224807d0b02074c023815d00aa074c18f826880cb0eec2e283b7024605e40c8833b00e60f1c22693150c3a189c2828064878f06440bc83c58312019219dc3b7024606440a783c50c5209c419d43c583aa053c1db81230322151c00b930d06770cec1d8c3b108b2118470b43bf832205aa1ddc22102f21b021dbc179032213fa1d8ce4508b647321d0cff5087e402a1b1c07f20b20f842ef4299895e00820f4c1e3028258f40f44013853200b40d4829900250cfe0da8daa86373e040da917880d301a418d8463087e47ea18dd1a708ba472215dc01d01a20c1a152c37702ad0a861b18f80847b11747f6416fa23611648864069a43e179c8f3405387420cfc0a7805306360ec2029c6c106de014c19f806928ea0eea08ad1e9244211648db4053867e0dbc029810103aa025a029c31b034a0cfc0f1836f01020e840a0814f076228941db80af002e014c03683bf0d820a0c019851705420a940b9822302de008417d94530eae0aec08a4223a35e478489590d72d263c3a08ad3c304461efc08c8115047a116486643bf8d820cfc1ddc14114010ede19f814f07420ec402083b5807e084a1d8d63502ad0e861d08abd08990e8619f8141074200546c4934087430cfc0f181412616189c95f89cb13c90e5e9e281fb00ea2d641f9844326810cfe18d941d072e0dbc040963507420e4c331833e87430dbc298439786de58d429882c0871744dc6f5846122390e0e71e923d08c247d21bec41d26ad0dc6a37864681c7038c89b436f84421b021b3cff91fd6116480643639eea11647b4433f8b9a485c39a920e86372af40b542e9a0b610bc49784310c3a526c0d540ed81da0ba4705843f1c3502260448939025905460a8948303fe1672184c45b1c710bc633d829c85d303b422f846523410b261708a52845b0b240ea80a7045a05b2164c1a3014e0ca2116c2c9024e14c210dc6e70dca48da0ebcf771ed611647c641bf8cfa05aa0bed46f0c71) (q (ReplayFast.packedGroup 6 0x15c03086e30aa601f4001805c801f003c01f83068007005402b825d02e60a3c83391af04ae088c478811d0f863a7c5da87970005017618d804100b9018600a855320ce0182064c01504c607dc0bf816b051219f414580c90db2597487d40c9a2fa1cdc916405da2f20c6c0d793bf2005015e0558008807300548a386e5243d00be07d817280130054096812f026e07340178009008e04a407280390dca1b5c6fa81871be100e600a8de90db238cc0c38e2c801307340e88137005e015c00a812d01e601f40048de91ada35ac0b983731b5601640a686d90c9200e414781bd09120964b488e191c1237643df87c70cee0174033935b105a153c236844508de12940644009802a04b407981d10dca1b5c37080091b4a35a46b383611bda0874324803904b206f42448dd71bce379425b95b3104e20bc08c877325d203d49ac82bf044d015e00a8056829b1b8c3728e2880b30cfc6fd402f83a20054017805782e20054096812f04420394a2e82370d960a1a017c1cd00fa04dc02b800900b219240178015025a07441b081bd029a016ca42878110d64c7c9ac86b308de06cc00a8f531e9e12242da405980ae016400a812d025e073403e8047035a07340e882170e2e3f5a0c3c1e3040d015e00a812d025e04dc0e881cd030e011c10b86e50dc605cc07d805700b6400c23e8ff6830f073403e813703a206cc0c84059802a04b409781cd00fa04dc0e88059030e06cc03e8191802a04b4372817306e603ec0de805b1ee9061e0e6807d026e00240178015025a07441b081bd029a016ca42878110d64c7c2a28f530b6a254c2448f4e829b06cc7a84059808e085c11080e5122e0534004802f030e1f1ca05948500ae016402d8fcd28b63efa0c3c64526b2061c35981dc829b005437286e302e60c0c07d8057029a3f7412c900281f700bcb4887c101f504e60d981b91ebd04de0e680ab026e01f400a8191025d04de05581d1039a0054102812f025a06a40238217026e39340d69024826f08140e68975015600540978497026e04e40f080e50252078c0d1821507320fc40604215839a08140558015025e039409681e312ea125c09c81290b8a25040d481d1008e085c27686df1b81081e4a08020840b06a40558015025e03741408717015607440e68015025a1bbc33080b70732581403887a3004e0d3c15482f7027a08140a081e30b8a1d8c35187a1128208549bd8156840b39340d98fa2832337bc0d6834903223f520d4c1cd00f9064602393be83031954167402b8032006c01581a9294a05be025804f0425006e00c802b0036387c715845d1c81006e00d83e108be47e200dd21b08c2478a00cc02b002a006c3da80190a62049426d8616824b04fc0ec9089009e136c26584510b8a1884092813903aa151a00dc02b02de006c3be416f86d208a41094125809e04e494f402b805610840df8785024a053c7268469029e4962092c1bf00561ee43e4402b830210ec0b78191040a505c8769237024a5a5c9f59019000e0d040a587cd0fa24c7c9f781230abe07942b78cc926f64d3c7cb8ead213a13ec015863d0c3a089c98582fb12e908160a48191887606fc8e34181887605bc0c891c72c2a421c0e291b103021dba0e2c0150a610646218800b26161874217418183aa04540804179a52615120b7c43b1c1e39040a4c6550a064c5a09ac127099616da091d30d02461132092c1d504e24c34091c61d0a05048608081d5135d047e09f81d9099617142b783c6803300648e38e0f08c2469200cc01908d2116470f41159fde06b470740ed81da11742318f6681db3de421f8f6c811f023c08a80ed029e477422c920c822b0d748fa408f811e03b408a91f508ba485c24380070dc644fa08ac08f01da045408f804511d6001c37091e8823f023c02288eb000e0454076845d0dc644ca08ac08f027e06940228015015e005c08a408f81da0e0c08f808f1c460f848f4411f829e48340a784611ca903b60d2923d23fa03b4721845b08be472c910813f035a06cc80d8f99009e04d408ac63f253d03b608f91fd247a20ec8e5843f01da045208fc11f2442001c3729148823f48f4076c14f24bd032e266894a81674774906845b1ca902b626a80658aba119422f91a880c300540b7912a80ab47fc1f08e24805300a4185801505d100de2169128806b486471f845f23ed00a600a803500aa00540b68035005204741688053006e0d6c10286e502fe23e201bc015086600d2014c015006a00a47d6803680ab06fc0764035802a0b04014803522523c34907817500c100d600a8393005200d4032811d02da0b4402a40659e32118c781405580a6086a014c029002a0b0402a837703ca005401482c10d060ad455e8a8880ab0054014805504160b02014c16b0052005433e867906b61b7c8f8843f237d00a602a8029002a46b48948065015a189c33e86790cf6477c90b88f924220984131817322ee1cdcb499215050656a2056c16b00cb005402a82c104160054894920f0d06018636e921280ab03cc0304029802a00a450c802900aa118c032941721c5019607980291f5a018600a812c80ab00a4a0b90c68053005416080550052431a02ac055002a0b0421f8029219d015600a82c10052435201bcf031e0e10fc7864035a26e118c88740298cfe05aa00dc14f0f5d00668fc845b1c81) (ReplayFast.packedGroup 6 0x20c12d8261033a07347fc8feb1fa23ed47e2843f087a00f4327900103aa1f3498f9691266a512c8078e610506137caf441d5805203d43c782b317dd0736014897d014105360a6802901a604a42988158829b004401481290652034c0ac829524ee073406f814d010607543a9841f0b1e150c03586fb060d0756008802924ee0ca40e680df029a0dc41fa8cf5025252ec16b83b303d90536014826303ee05fc0a680c928de06c487e41cd802200a403981f702fe033c0be414789b6093c10983d309ad038601480e0812f04cc01480a10106244c0a381cd012e10c20e6c045009e1074799414783ba040204bc02924ee47dc923829706fe051a041c133010607540e38015012e0732041c083038e00540eb8073034a069c1b3806b2aba084a041c07303aa071c00a820528e61afc036808301d2037c1b3816312fa193452c82c905c616245284083840a005436d859901062e02101c0970431078e7b984591f3507560e38647029e452c0e38647029e0c320e6c6db0b521662087c2c1000e043a0e3c2c10267001c2d0410f832e0e6401c40d9a5d2509c09940c981a658da056c4f30dbe379a054c6df1bc5029e37c83008087010c89b405d8c863022021cdeb07c244a2016c007002a08ec09380a7005a0e4c45c8029059606aca6f80a908e601742a9402d802a0be400a800700520b2c053812d0616522424c4007800e00b40ea81cd040a071c0218203029e04b406c817f03ee031c3ca4043805a078c00381c7040a07340ea83f106560364101402d842a07d40168205039a010c82d803a808700b410281cd009100b600381cd2d2d001e10381cd02d619fc0df800503ee05fc1ba820503f2031c0a795610406001c064804300be02b408784c9005a0d0415c8c6f0e1631d2103c207042b00541014207840e073421d4207840e001c1014207839a075410383770405081e10191e1039a069489582051c52055c097805b269e537c0b9844700550816053820380220ca20eec12703b907ee053827283f307dc0bf82a683eb049c069816083c30bc40b541dd81a6056a054c0a90051073e338888c8397049c17240e981d202820ded1f708ba48fa0d1c0290a61037e06f80410d7e5a149e241918a8616820c3c30d229502262d0802880ef034c16c404b8112074402b8077009610dc10184d3030e06741c3826d04860c4a0c3c01503760d0c09681f52a0101de30e8233299609a41c38077033a28349804089802a16842bd8157011213fa0c2c5d30b9e2b8a0bdc2ab02f505de0f2858b02ee16320bdc53d03050416906923508be3952081c12f0256084c127809d02060ebc1464023804605ec0804023830a008c2878081030a064c28a8ad915ba04144fd88c30252218c14f80a1058e1e7454d4185832614540bd810114be00440ff8ab882f7143c17c809680cb021c0d3806482eb385c1f091cc82e30cc48ba414d84b633d416a4113887e369a076d00b08c64072043c087022603b47f341479a4e1ac4611413783f207ec1f9959480bf017c7f487e11b75017e02f845f08ca3f9a08ec3a11ffd044e231843f1ff503fe7b48dab08b63dd2076c23d010d0386a3780e2816304a415782130096134c3f88621211d016609c80588113134c0f2812d00e2044a032c0ed0541017e1d38db680ab058c52f404980be0154024845f1c89017e91191eb08c238ca024c45d00a900e637f80b1087e118c8b84007839a00540ea800701120eb40248039082a05ac053805f00ca1cdcab084c881b300541cf40c9802a0d643f840b1a2c611748ae40498072073400a800706ea0014053818502f61a9c097812d009223ca003c039039a0054058835911d6001c0e6801506b223aca09934f03960cbc00140b18072029c0ea81cd002a055c848826c8073073400a80390e4e073c0ea8395054a073401c816b157a000a01cc015039e04bc07381cd03aa00e4a0f83bd054900e600a81cf025e03840e68039294a001a01cc1cf039a00ac00a81d506ee1b9401c4061802a04a40b0405f80be10fc2328df880bf37dc22f915c807300e421f84651bcd00e66f2845f2215001e01586e10dca00542a98ded08ca117c888911f00724c52001c057000600540038553025a05d40ab934f007209a4137805d0b4100e600a803880bb00541c79420807304b439381750161001e02b8003002a05fc0b5867d075a004a001c057002a000c01c805d00be098c0fb816b22f6001c38c80fe80bf005402f405d8072000c02b801500ba017e02f90670aa5017601c800300ae098c0fb817f02d6001c33e871900ba448421f911280bb1b7c211873724c100e600a848d01b20054246855300ae01143f8861f0c3a505400190670da6068c506805d00720324913405d891a50548a1925513da051c1fe81ff00c2463201cc45d0dce4482001c015000612342a98057008a1fc430f861d282a017401c86e301b244c436981a3141a03264f68147014e07fc03e403980ba0054001848d0aa6015c02287f10c3e1874a0a80392256036436981a3141a27b40a383fd03fe45e4030c1cf00f9017600a8003091a154c02b80450fe2505437286e101b2451c30f861d00ba168403e86d3034626a4290405da28e073c87f87530e6e4522001c057002a1c5c064855300061b943709111087e419c88f400380ae1c5c06480a7002a)))) (q (q (ReplayFast.packedGroup 6 0xa4016801506b20084012819111d62c8406a84f4804b006401484d12cc2000a010c0150491006601681e50111003e00a816d01560092006c019040a006401a81f9001e10ec0068021278a5a140dd8136804333d479281f1146d003e0fc803b006a008400c800d034a00fc007804108f6069c7cd8f5d0dba3e92020c1a703c63df2007c04128e626e400b808303ca05741c88321060e003c0778530807f06940fc803b006a008400c800d007e01044dc81af064500fe00681af07f500ee00c82050076040409382e5039100ee01a8019040a05b4010800d034e06bc01f8263009201bca3a803a8093020c09482e4807f3d948b5918328e610fc037817080773dcc7c584631f35009601680250b4100d60168089004b079403040218032008401281e5050a24ba012c02d0111008600c81fb269e0064010804508ea02bcb42806d006a098c01f803b004a42240e593fe804b008400c934f08ea0114b4280af00da00d4131803f0076021490c8025010100fe00c8045252a02ba01dc03b21063df48698f0b241647fc01f9126807700ec22e8f171f1643849198173226a00fe0bc940c8077497479290ef214a3e6c8a585450cee420201ac019008a02bc036934f091a099a012c025003211d401085a1037a4862012c01908ea049c010800d125202140aa80e90376486423380550bed008601081dd048d008600c8045004210c200dc4cb027e076400385070b89006600c801b006a18740128455027e04940f34025803600640038025027e076400a800d03f208e41cb803b00ea4e8cb008120804b00d430e86290cca00341ce8025007e06fc0fb867f016606b41c68e251bc2513c2b28341029604443e886f50ee100961ce80350c3a18a4006868d035a08e41c68687289e009472a40358032006c09f8015000e05ac01a82390a621134985827b002e002c267929e807f06b4722403b88763c940f88208806b006c00c81d9000e04941ce81470201006e00c801b0d1a012401a803b1c66118c70b868d0092001c2d085791caa4c2c94a8024807711a41f091b927d648d439a9499246500d600d868d00921a1c01a83e1246a55847ec40358d1a01243438e552ac2009639a8e528037003400d8e331c8a009400d816b1c89009633f86790cfa19ec6f08e511c4a04141a084f30aca036200dc019001a006c911803512523e2c0a491eb03ee48d43c3867f1682438200dc01b004a00d60df803a804b0064003802500fa17da012c01912520e7200dc4650032001c0ba801b020242241b1401b88ca05d40248019001a0b9c02481e50af215bc9bd934f24be134475790a5282e00fc00d4019803200d439c80250e8238fa012d61503ca0554093905a8033003401280a51c7e48fc23091f7009a49440d184d909b6505c00c8eab21d6052c3e6931f044a09e484d404d9c7e11848fb8029026a14c201fd0ef0c920a4c11f4025807e00a403d80a1004a07dc928403f837e47da010c00703b2051a006d017001a4074010809f2016149c0ec8324801b027c80580210a4e405c00381d9001a3ffc22c81471fe9003680b8007013e402c0108527002a02c423d806f1372529c813800d04f6032c01f4021a02e027c80580df0172407400381d9027e12440808dc3073a06e47f2804f1f7a0c7c02682ff011e0082027c0070202027c80580df09220e740278ff5002a017417f80ed28960a0ca768e63044a1f6a076c09f2016037c2488dc308ee3ffc02d804f1fea00c416687c680bb037c04f900b0922370c05c901d03a203a4003810103723f941ce84771ffe013c7fa8d791aee0bec190805d20521efc3e3873526b620b4b2293272b6612942f1854925761534a1c40df813e071480540b9813e402c00a8531013e402c2479016813f027c7fa80b901be03b47ff845f202e370ca0a902904c607dc7f28737205503b606f80b9013e05247fa40b9813e3fd4287804f02d9027e287842101be03b4258811d068a370c01880f708fa3ffc02d80b9018652148138fbd0efe095408c8fc901ea0acc04f411d81be10842878465023a3eb46e140b980b603b425880b881bf037c80e40ed8a1e05b408f84210a1e056c0768fad0239056e7ed849502b5047e6e1846500623f6c372902501ee047c0adc6e72039047e23e8fff2176144481340f78a1e05b2027c0070916120c02781f50201013e244901d08e23ffc33584832016001c6e1839d009e047c2588127046a058476681bb01ee083c0978121a6f24a7a07bc0f72015047e21b865b01ef1b8481240b19b8602c423490171fea03dc08f839d024102c629384770162074a07bc477024a11a47fa40b18162402c06fc6e71fb502c66e180b108d2405c0928ff4816311dc80b408fa1163624813803f8daa4092012c565202d003e041812902b6058411c8061001e02bc00b83072bd2133c2e28571007e0094047925f0b320c3201fd0790d7e0ed2012c71f0252056c0308083016208e40b085930a860c1c01f955d2bd25a1403684df030e51bc15980df1e4a496480e802503e21aac52840df8dc603da012d1cd24ba4074877864b004902c6513800701be053c0f2800707ee0cac4ce942d058e055c058818d265500f601e81e1010500f6014808304c20df4050803d03ee04044d0859917020f5407789ba807b00a41be8083000a098c1bd80290142) (q (ReplayFast.packedGroup 6 0x10ec55c8a83022e003c3648f1d02fe3c62014c0d307ea070419591ed13d24032013c00107f200a45278a3914760f6c013946f269a28f40008a3b148e17dc36488bf05b602d2014c001004e0fe4a3780d3000e0fc419586f0804f034c15680010a4e0fe4a3781270962293c51d8a3914920f6c35885d111be23fc46188c510c61f7414f8fa9014214ec4b985571dc64b74ad9401987da0062012c5271cbd00862938a2c803f0f6c16e401d874a0b1200cc24307a612fc1c382ed10d2563c0c74015800201bcaae401387d20e6c990400f8002296400080f915050026004814703ca04ec04b40098376051a002c129253d000e0bd80018002000c00a8129053e00640048005064e0c5c1e98017012611ac09681091e5e034c2a3806105de1d5c060400980320dba002c0150006015c03b4001802a003c096812f016e0024002811b00ea00940f5802d00fa08840008013002a003c096812f016e002400294950822000c00c8129053e034c1f880c902b20544360834b177e198402b831d0181006600a800f049100061108009000a00b4000826b002a003c096812f016e0024002949502a21b0472381ad203d00060018015001e04b409780b70012001408d807500023f84a4a947b025203940a2829f02a21b0408a8019035a02b40e74019800636fc7e38fd5006203f2009c015001e04b409780b700120014a4a802d002601f420c83f10442039400f81510d8213f2009c015001e04b409780b7001200147f0947b0006099434a801304425172009c00f002a04b409780b700120014a4a947b0006559c56180d30ec604a4b12829f0e65001600a800f025e04b40048003005a042401383ed003a004c0e8802111ba10740cd82f30fce006400286950486574c4a482650766227ca2e82f50659008600e8027002a003c010812c8027009c4a4801d004e0054007812d005a0e24009807c80430e244a4401d8052009c016802f0486574c00e8015001e04b4084800300fa3ccc0108015025e011c028818104d100be1c38026804339f4488401d8052009c00a800f025a042400181d1005e00640108259003900860138003070e015a00cc00f00420062017c3ed25e64bd418783b9049900a60138355019d009e016802705d60054007812d021200a400f8327073100a60168327032d007e016807d001e0024001801f03a211f40ce80011b8202a40d686df1f95007e009801e804f0054001802703ca074416c4027802a003c09680cf112600962a98021802a083c097401d87da194416983b904fe0d1c1b54019802a154a009c015025a147c09740098376000c00a8129041a07cc08180dd015604b408389b119d228d406d80568003000c05580010012005471340018012004c00780151b76006400a836d1c6600040104019804200546fd800303a200546dd81a71b5604b46f4942d289a38bc00c8109044203a400881630901006600880248027000c00980ab002a00841d58058802700240098019002a000c24a812f0006001412f8015092a09646ec802d00fa0054001849509121d440b980671c1237a40e8812d016e01c446e8dab003a1f3497480f509ee0cd41598e2d2be23cbc67f87130c76015a00ec64f10d64c7ca4885188033000c01680150156055c013812e8013004c016801500fe00a400c803b025e002400e8157004f537c025401d8006074412c825f002a01fc097812d11ba00e433b821100e20314079805b000600b4b379485004e1e043bf833502324d6c0cf80f5088a11b409885e30eda129c13a81df10b6142407e8364801300ec014801d0026016c00180150012122412f81732cde096401a4009803a005400c803b03663cc47e7807f025e00a4009805b0006083c0049005063e00ba01dc01d002a4004014801500fe06ac0098003007600fc0938499025d00fe001802d002a07bc14f819c807700540cc83350076097cb37403b802a4354013c05b004e000a01cc1b31e9100d600194850f024c7c00a8fcf1fd23f0c07d80c3289603f480284b1050602348034029805a01f40dc8015003a3f7403f8015025a04bc46e8138804f0d5c97440218352000a00ec1ad003300b403e4013802a003c70c802d025a04bc03e81ad03663fdc46e8f74801f02ac001c013001e00a40a08003003200541bb856f0b8a007427a80bf0071007600a80290026003c0018c010c4e0ddc0489047028220c400c801d13960084073899d019e070a010c0150006300431380210c3a1af2010c0130122000c8238015262e154a009c003003200a40168015025204bc09680e5016e037403a802703222762001c021000605fc0b5803b157a005401a8263002500d60208169008200d4048809d081a00a40a0803b000605ac313817f03ee0064016803e806b00b403e8021002a00d409740418052000c0b5803b157a189c0bf81f7005a01f400c81f9065653540a083af02a200ac04e8091049e00fe67480d1053207a201dc00302fe07dc010801501ca031ca6a80a6806b00d40964039817604aa001c003005200540108157001e0504048809d038e00b415d86c3031e242c140810e800700a400a802102ae003c0a08091005a01f40328087035e00e415d86c3289a01a40018053263607cc0124035836e06e40d781b500be23746d4811301fd009619385208043008400a87268043) (ReplayFast.packedGroup 5 0x1c00f8045294e02840578007297626843a98018804b001c00d801f008a1fc441d848d004351ac544401f81a6529c041832b07ee081401e401b81a649dc003800907f2006c00f87b707ea048c070401f81a6000400483f9000e49dc00d81ab00e60ca40a3401b81a65854010400381a649dc003800907f2000c0b3801b003e00860108025014600040be40258002034c0938655018e0904a37933f006d0086314816a803f034c003800302ce006c09381ab00e6132c2e2813d0a8e18840b787f08037000c0b380070036160c00f81f70105007e06981270b8a132c0ac401b800201ac00181670036020c0228205015d006e000817f0192080a001c00101a649dc003800903060b8c00d8003045a01ac057955d008a007455783bd0002002493b818305c6001c323401d8002002493b818305c6001c0fb864680070004004800724ee060c171801b0002002493b818305c6001c1c5863902d64d3c21a827d0005006e0698127267201e48438581208e39f4a6a801b0086171426580e280370004116954e8033034c17e800c80270a8c003c0010012004c1a9818305c60b1c00393870032006c51f8a4f012a28f200dc001000e0fe41cc8717270e060c17183812209006600080d307ee001c36294e106a612eca168a4303160434099863101d600840b780250952241410040138002002493b818305c6001c0098019146e299c529838107b614dc06640198002004c003800907f249dc0c182e303b607fc5238a4f147602d401386c9003e06c400e40138002001c00483f924ee060c171801307ba07fc527934d149228f429b82c30362050c00c83a30141004e0008007001249dc0c183c105c628dc5338381019a4c842e885370e3e0ce41d28a5722b2572c125400f83fe293a004c0d30002003c00983f1003639f40d08ab9005e10ec195846700122aec93b868f0306487c35888b124350026017800f0026006c0c485ab029e06540148439001100be10f801b81a60004050800f0026006c1f88ab90546034c21d832b0f6e0ada00dc00101a602840078013024e001c520801b15722aec34781a10e8e17444678a9505da0e1c16d83d314b254540ed814302a60c64209401b801e004c00080d30c5e068439587990c52001c52080a10da645647a18a948027034c14e872f05be0f94093831104a2149c226832b0036020a007c01100022a940168a41001e02840b2872303422aec1bc8012801f087c000802d0362000421d8abb0d1e06842e880f107090026069812702b2003c1fa832b00120532016c001065100a600080d314b210ec00783f5038200a4195815f23da0ccc214400f8002))) (q (ReplayFast.packedGroup 4 0x3c52b8aad058e018c549400f81a6000400181930046230436387630e3e4e1439f80cd15164e1c0fe822f025253aa003c001002a0f64001800902020e040c98185000a0f0c19c800d03060b840ff800f017a1c2c009838507a21a3421d80070592558c04d824f04ee261c11583f528a6035c04c89e6800f000400180090202064c0c280050672001a00ac0010006064c3578004802700040458a7e801f0d4c066400d8002000c0048101070218ac0c9400580120012005c0c500650026000834c800b000c08081ff0002299c0008005000f0d4c0c140058002000c0c9828305c61acc36082c70e2e4e1c8a7400381a6004c0008003069a0022001c001001a49dc00c8183000e000c03d800500e606ac26c802b0d62002a002c001000a003493b818300161ac401588eb04fa526a005c001001a001c00c800300f6293c21d8e35035a4032002c001001a49dc00c8183000e000c03d800907f20e4c07081c126160ccc00b800b278a001426f802b0d62003c533400d800200640019277000e08b4006806f08ea00540bb82b12a5d003600080030032003493b800907f2001c03d83711076011401087f0801b000400c822d000e000c0e0820b0b1e007402280af2d0a0914006875305a9006600080030012006c012834d0002002493b818305c6) (q (ReplayFast.packedGroup 3 0x2400080a1000604042f1800503260d4ca1682c7285e12ec5378a9501e60cdc08594d10e3e1b1c064400b8002000c0c980050342174c3578845117a4e3c0058992801300040028a5903b6000c55c80070142064c0d085d30e8e129418a8aba800f00040018193000a06842e986af15722aec347874911862314431884b000e4e3c0e880c500661b0492183170e2d001e00080030326174c357808104a50016000800700060024080800505c6060c006835303fe295a006c001000600141718183001204041a8835303fe0b22002c001000e000c00481010702064c00283c313f6003446183d7074a0f741ed87f70eee) (ReplayFast.packedGroup 0 0x2200040028ab90342001c016800b25d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40250 : (runProg 6 (evenMask 217) (s40250,get4 s40250 0) p40250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h60 h64 h78 h80 h84 h88 h103 h106 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s40250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7370 u44 44),(R u1 Z3 1)⟩,⟨(R u16 Z784 16),(R Z4591 u103 103),Z7787,(R u16 Z784 16)⟩,⟨Z1639,(R Z5429 u126 126),Z1639,Z1639⟩,⟨Z2472,Z6834,Z2472,Z2472⟩⟩,⟨⟨Z150,Z3756,Z7537,Z150⟩,⟨Z1091,(R Z4814 u8 8),Z1091,Z1091⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R u113 Z2612 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4030 u8 8),(R Z7638 u88 88),(R Z325 u8 8)⟩,⟨Z1321,(R Z4935 u126 126),Z1321,Z1321⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2934 113),Z7129,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z4327,Z7710,Z544⟩,⟨(R u60 Z1432 60),Z5208,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2230,Z6609,Z2230,Z2230⟩,⟨Z3352,Z7266,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,Z7389,(R u65 Z30 65)⟩,⟨(R Z904 u20 20),(R Z4655 u106 106),Z7806,(R Z904 u20 20)⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6853,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3837,Z7554,(R u84 Z181 84)⟩,⟨Z1131,(R Z4833 u8 8),Z1131,Z1131⟩,⟨Z1870,(R Z5566 u106 106),Z1870,Z1870⟩,⟨(R u113 Z2713 113),Z7011,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,Z4077,(R Z7655 u88 88),Z386⟩,⟨Z1349,Z4970,Z1349,Z1349⟩,⟨(R u56 Z2044 56),(R (R Z5725 u103 103) u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3002 60),(R Z7156 u44 44),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z563,(R Z4392 u103 103),(R Z7734 u44 44),Z563⟩,⟨(R u29 Z1471 29),Z5230,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6750,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3385,Z7285,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R Z7501 u88 88),(R u65 Z63 65)⟩,⟨Z962,(R Z4740 u8 8),(R Z7823 u44 44),Z962⟩,⟨Z1783,(R Z5479 u126 126),Z1783,Z1783⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7583,(R u65 Z239 65)⟩,⟨Z1167,(R (R Z4857 u8 8) u126 126),Z1167,Z1167⟩,⟨Z1946,(R Z5606 u126 126),Z1946,Z1946⟩,⟨(R (R Z2784 u120 120) u126 126),Z7055,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4114 u126 126),(R (R (R Z7672 u44 44) u64 64) u88 88),(R Z455 u77 77)⟩,⟨Z1380,Z4992,Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R Z5769 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7207,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z595,(R Z4464 u126 126),(R Z7751 u44 44),Z595⟩,⟨(R u29 Z1502 29),Z5259,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6775,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3489,Z7322,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,Z7517,(R u1 Z101 1)⟩,⟨(R u84 Z1031 84),(R (R Z4777 u8 8) u106 106),Z7843,(R u84 Z1031 84)⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R Z6925 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,(R Z4002 u8 8),(R Z7611 u64 64),Z286⟩,⟨(R u56 Z1210 56),(R (R Z4884 u8 8) u106 106),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1967,(R Z5633 u106 106),Z1967,Z1967⟩,⟨(R u56 Z2852 56),Z7092,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z518,(R Z4223 u103 103),(R Z7690 u44 44),Z518⟩,⟨Z1407,(R Z5019 u126 126),Z1407,Z1407⟩,⟨Z2204,(R (R Z5830 u103 103) u126 126),Z2204,Z2204⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7241 u44 44),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u78 Z714 78),Z4531,Z7770,(R u78 Z714 78)⟩,⟨(R u29 Z1565 29),(R Z5283 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R Z6817 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3534,Z7349,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7374,(R u1 Z18 1)⟩,⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4602,(R Z7793 u64 64),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R Z1655 u80 80),(R Z5435 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2482,Z6840,Z2482,Z2482⟩⟩,⟨⟨(R Z165 u20 20),Z3761,Z7541,(R Z165 u20 20)⟩,⟨Z1102,(R (R Z4818 u8 8) u103 103),Z1102,Z1102⟩,⟨Z1858,Z5545,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6987,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,(R (R Z4043 u8 8) u126 126),(R (R Z7642 u64 64) u88 88),Z332⟩,⟨Z1328,Z4955,Z1328,Z1328⟩,⟨Z2001,(R Z5700 u126 126),Z2001,Z2001⟩,⟨Z2956,Z7140,Z2956,Z2956⟩⟩,⟨⟨Z548,Z4336,(R Z7714 u44 44),Z548⟩,⟨Z1442,Z5213,Z1442,Z1442⟩,⟨Z2236,Z6681,Z2236,Z2236⟩,⟨Z3359,Z7270,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7396 u64 64),Z35⟩,⟨Z908,(R (R Z4668 u106 106) u126 126),Z7810,Z908⟩,⟨Z1736,Z5459,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6857,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3855,Z7558,Z185⟩,⟨(R Z1143 u88 88),(R Z4840 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5575 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z7017 u44 44),Z2734,Z2734⟩⟩,⟨⟨(R Z402 u88 88),Z4081,(R (R Z7660 u44 44) u88 88),(R Z402 u88 88)⟩,⟨Z1354,Z4974,Z1354,Z1354⟩,⟨Z2069,(R Z5732 u106 106),Z2069,Z2069⟩,⟨(R u127 Z3037 127),Z7165,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z567,(R Z4415 u126 126),Z7739,Z567⟩,⟨(R u29 Z1477 29),Z5238,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6755,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3422,Z7307,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R (R Z7505 u44 44) u88 88),(R u65 Z67 65)⟩,⟨(R u84 Z970 84),(R (R Z4744 u8 8) u106 106),(R Z7827 u44 44),(R u84 Z970 84)⟩,⟨Z1799,(R Z5488 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z6875,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3879,Z7592,(R (R Z269 u8 8) u14 14)⟩,⟨Z1187,(R Z4862 u8 8),Z1187,Z1187⟩,⟨Z1950,Z5611,Z1950,Z1950⟩,⟨(R u56 Z2797 56),Z7063,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z480 u14 14),Z4195,(R Z7676 u88 88),(R Z480 u14 14)⟩,⟨Z1389,(R Z5000 u126 126),Z1389,Z1389⟩,⟨Z2144,(R Z5781 u126 126),Z2144,Z2144⟩,⟨(R Z3179 u64 64),Z7219,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z605,(R Z4506 u126 126),Z7756,Z605⟩,⟨(R u29 Z1509 29),Z5263,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6797,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3496,(R Z7331 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R Z7524 u44 44),(R u65 Z115 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4799 u8 8),(R Z7847 u64 64),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨(R u49 Z2577 49),Z6949,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4008 u8 8),(R Z7615 u44 44),(R u78 Z290 78)⟩,⟨(R u29 Z1255 29),(R (R Z4896 u8 8) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5654,Z1972,Z1972⟩,⟨(R (R u56 Z2861 56) u64 64),Z7099,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z528,Z4232,Z7694,Z528⟩,⟨Z1411,Z5024,Z1411,Z1411⟩,⟨(R Z2211 u44 44),(R Z5983 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3317,Z7249,Z3317,Z3317⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4546 u126 126),Z7774,(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1582 93),(R Z5292 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R Z6821 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3542,Z7354,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7379 u44 44),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4615 u126 126),(R Z7798 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5441 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2486 u80 80),Z6844,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u84 Z173 84),Z3767,(R Z7545 u64 64),(R u84 Z173 84)⟩,⟨Z1111,(R (R Z4824 u8 8) u126 126),Z1111,Z1111⟩,⟨Z1862,(R Z5552 u106 106),Z1862,Z1862⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6996,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z347,Z4056,(R Z7646 u88 88),Z347⟩,⟨Z1332,(R Z4959 u106 106),Z1332,Z1332⟩,⟨Z2031,Z5711,Z2031,Z2031⟩,⟨Z2965,Z7147,Z2965,Z2965⟩⟩,⟨⟨Z555,Z4350,(R Z7722 u64 64),Z555⟩,⟨(R u84 Z1450 84),Z5217,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2240,Z6726,Z2240,Z2240⟩,⟨Z3370,(R Z7274 u44 44),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7491,(R u1 Z39 1)⟩,⟨(R u84 Z923 84),(R Z4702 u126 126),(R Z7814 u64 64),(R u84 Z923 84)⟩,⟨(R Z1760 u106 106),(R Z5466 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2516 113),Z6861,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3861,(R Z7565 u64 64),Z194⟩,⟨(R Z1147 u88 88),(R Z4844 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨(R u56 Z2749 56),Z7027,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z406,(R Z4091 u103 103),(R Z7664 u88 88),Z406⟩,⟨Z1358,Z4981,Z1358,Z1358⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5741 u126 126),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u127 Z3044 127),Z7180,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z573,Z4431,Z7743,Z573⟩,⟨(R u93 Z1485 93),(R Z5245 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6760,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3463,Z7311,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7509 u88 88),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),(R Z4769 u8 8),(R (R Z7832 u44 44) u64 64),(R u84 Z1017 84)⟩,⟨(R Z1814 u103 103),(R Z5497 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),(R Z6880 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z275 78),(R Z3982 u8 8),Z7600,(R u78 Z275 78)⟩,⟨(R Z1195 u88 88),(R (R Z4869 u8 8) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,(R Z5618 u106 106),Z1956,Z1956⟩,⟨(R u127 Z2831 127),(R Z7083 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z488,Z4211,(R Z7680 u88 88),Z488⟩,⟨Z1394,(R Z5005 u106 106),Z1394,Z1394⟩,⟨Z2156,(R Z5797 u106 106),Z2156,Z2156⟩,⟨Z3183,(R Z7229 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z612 u80 80),Z4516,Z7760,(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5270 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6802,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3503,(R (R Z7336 u44 44) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,Z7529,(R u65 Z125 65)⟩,⟨Z1042,(R Z4803 u8 8),Z1042,Z1042⟩,⟨Z1846,Z5526,Z1846,Z1846⟩,⟨(R u49 Z2588 49),Z6953,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,(R Z4016 u8 8),Z7623,Z296⟩,⟨(R u93 Z1287 93),Z4925,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5667,Z1976,Z1976⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7111 u44 44) u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z534,(R Z4247 u126 126),Z7699,Z534⟩,⟨Z1416,(R Z5031 u103 103),Z1416,Z1416⟩,⟨Z2218,Z6089,Z2218,Z2218⟩,⟨Z3324,Z7254,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z729 16),Z4556,(R Z7778 u44 44),(R u16 Z729 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5301 u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2421 109),(R Z6825 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3550,Z7359,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7383,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4631 u103 103),(R (R Z7802 u44 44) u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6848,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3827,(R Z7550 u44 44),(R u84 Z177 84)⟩,⟨Z1119,(R Z4829 u8 8),Z1119,Z1119⟩,⟨Z1866,(R (R Z5559 u103 103) u106 106),Z1866,Z1866⟩,⟨(R (R Z2675 u120 120) u124 124),Z7006,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4065,(R (R Z7651 u64 64) u88 88),(R Z351 u103 103)⟩,⟨Z1341,Z4966,Z1341,Z1341⟩,⟨(R u56 Z2036 56),(R Z5718 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7152 u44 44),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z559,(R Z4363 u126 126),(R Z7726 u64 64),Z559⟩,⟨(R Z1462 u124 124),Z5225,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2277,(R Z6741 u44 44),Z2277,Z2277⟩,⟨Z3376,Z7281,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7495,(R u1 Z43 1)⟩,⟨Z936,(R Z4736 u8 8),(R Z7819 u44 44),Z936⟩,⟨Z1765,(R Z5473 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2520 113),(R Z6865 u44 44),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7573 u88 88),(R u65 Z226 65)⟩,⟨Z1155,(R (R Z4851 u8 8) u103 103),Z1155,Z1155⟩,⟨Z1937,(R Z5600 u103 103),Z1937,Z1937⟩,⟨Z2779,(R Z7033 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z4102,(R (R Z7668 u44 44) u88 88),(R u65 Z441 65)⟩,⟨Z1369,Z4985,Z1369,Z1369⟩,⟨Z2083,(R Z5759 u126 126),Z2083,Z2083⟩,⟨(R u60 Z3061 60),Z7202,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4451,(R Z7747 u64 64),(R u16 Z582 16)⟩,⟨(R u93 Z1493 93),(R Z5251 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6770,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3469,Z7315,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,Z7513,(R u1 Z91 1)⟩,⟨(R u84 Z1024 84),(R Z4773 u8 8),(R Z7836 u64 64),(R u84 Z1024 84)⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨(R u113 Z2553 113),(R Z6894 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z3991 u8 8),Z7607,(R u78 Z282 78)⟩,⟨(R Z1199 u88 88),(R (R (R Z4876 u8 8) u103 103) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,(R Z5626 u103 103),Z1962,Z1962⟩,⟨(R u56 Z2844 56),Z7087,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z499,Z4216,(R Z7685 u88 88),Z499⟩,⟨Z1401,Z5012,Z1401,Z1401⟩,⟨(R Z2160 u44 44),(R Z5809 u126 126),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7233 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4523 u103 103),(R Z7765 u64 64),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5277 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6810,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3528,(R Z7341 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z7533,(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R Z4807 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5533,Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6968,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,(R (R Z4024 u8 8) u106 106),(R Z7633 u88 88),Z320⟩,⟨Z1304,(R Z4929 u103 103),Z1304,Z1304⟩,⟨Z1989,Z5674,Z1989,Z1989⟩,⟨Z2916,(R Z7121 u44 44),Z2916,Z2916⟩⟩,⟨⟨Z539,Z4319,Z7706,Z539⟩,⟨(R u60 Z1423 60),(R (R Z5040 u106 106) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2223,(R Z6291 u64 64),Z2223,Z2223⟩,⟨Z3335,Z7259,Z3335,Z3335⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4560 u103 103),Z7782,(R (R Z772 u77 77) u80 80)⟩,⟨Z1606,Z5422,Z1606,Z1606⟩,⟨(R (R Z2456 u44 44) u64 64),Z6830,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3569,(R Z7363 u44 44),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,Z7371,(R u1 Z4 1)⟩,⟨(R u16 Z787 16),(R Z4592 u103 103),Z7788,(R u16 Z787 16)⟩,⟨Z1645,Z5432,Z1645,Z1645⟩,⟨Z2473,Z6835,Z2473,Z2473⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3758,(R Z7538 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨Z1095,(R Z4815 u8 8),Z1095,Z1095⟩,⟨Z1855,(R Z5540 u126 126),Z1855,Z1855⟩,⟨(R u113 Z2613 113),(R Z6977 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,(R Z4031 u8 8),(R Z7639 u88 88),Z328⟩,⟨Z1322,Z4952,Z1322,Z1322⟩,⟨Z1998,(R (R Z5685 u103 103) u126 126),Z1998,Z1998⟩,⟨(R u113 Z2939 113),(R Z7130 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,Z4328,(R Z7711 u64 64),Z545⟩,⟨(R Z1434 u20 20),Z5209,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2231,Z6611,Z2231,Z2231⟩,⟨Z3353,Z7267,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7390,(R u65 Z31 65)⟩,⟨(R Z905 u20 20),(R Z4656 u106 106),(R Z7807 u64 64),(R Z905 u20 20)⟩,⟨Z1723,(R Z5456 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6854,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z182,Z3850,Z7555,Z182⟩,⟨Z1139,(R (R Z4836 u8 8) u126 126),Z1139,Z1139⟩,⟨Z1871,(R Z5567 u106 106),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7012,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z4078,(R Z7656 u88 88),Z392⟩,⟨Z1350,(R Z4971 u103 103),Z1350,Z1350⟩,⟨(R u56 Z2047 56),(R Z5726 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3009 60),Z7158,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z564,(R Z4395 u106 106),Z7735,Z564⟩,⟨(R u29 Z1472 29),(R Z5233 u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2293 u124 124),Z6751,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3386,(R Z7286 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R Z7502 u88 88),(R u65 Z64 65)⟩,⟨(R u84 Z967 84),(R Z4741 u8 8),(R Z7824 u44 44),(R u84 Z967 84)⟩,⟨Z1788,(R Z5482 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2526 49),Z6872,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3876,(R Z7587 u64 64),(R Z244 u77 77)⟩,⟨Z1170,(R Z4859 u8 8),Z1170,Z1170⟩,⟨Z1947,Z5608,Z1947,Z1947⟩,⟨(R Z2785 u126 126),Z7058,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,(R Z4115 u126 126),(R Z7673 u88 88),Z459⟩,⟨Z1381,Z4993,Z1381,Z1381⟩,⟨(R u109 Z2122 109),(R (R Z5772 u106 106) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7208 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z599,Z4479,(R Z7752 u44 44),Z599⟩,⟨(R u29 Z1504 29),(R Z5260 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),(R Z6778 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,Z7324,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R Z7521 u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z1035 84),(R Z4778 u8 8),Z7844,(R u84 Z1035 84)⟩,⟨Z1828,Z5516,Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R Z6931 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4005 u8 8),(R Z7612 u44 44),(R u78 Z287 78)⟩,⟨(R u56 Z1216 56),(R (R (R Z4887 u8 8) u106 106) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1968,(R Z5641 u126 126),Z1968,Z1968⟩,⟨(R u56 Z2853 56),Z7093,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z519,(R Z4224 u103 103),Z7691,Z519⟩,⟨Z1408,(R Z5021 u103 103),Z1408,Z1408⟩,⟨Z2205,(R (R Z5845 u106 106) u126 126),Z2205,Z2205⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7243,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4534,Z7771,(R u78 Z715 78)⟩,⟨(R u29 Z1567 29),(R (R Z5285 u103 103) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),(R Z6818 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3536,Z7350,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,(R Z7376 u64 64),(R u65 Z19 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4603,(R Z7795 u64 64),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5436 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),(R Z6841 u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3762,Z7542,(R (R Z166 u8 8) u20 20)⟩,⟨Z1106,(R (R Z4819 u8 8) u106 106),Z1106,Z1106⟩,⟨Z1859,Z5546,Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6989,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,(R (R Z4044 u8 8) u126 126),(R Z7643 u88 88),Z334⟩,⟨Z1329,Z4956,Z1329,Z1329⟩,⟨Z2002,Z5708,Z2002,Z2002⟩,⟨(R u60 Z2958 60),(R Z7144 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z550,(R Z4339 u103 103),(R Z7715 u44 44),Z550⟩,⟨(R u84 Z1444 84),(R Z5214 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2237,Z6683,Z2237,Z2237⟩,⟨Z3361,(R Z7271 u64 64),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7397 u64 64),(R u1 Z36 1)⟩,⟨(R u84 Z920 84),Z4675,(R Z7811 u64 64),(R u84 Z920 84)⟩,⟨Z1737,(R Z5462 u126 126),Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3858,Z7559,(R u84 Z186 84)⟩,⟨(R Z1144 u88 88),(R (R Z4841 u8 8) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5579 u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2738 56),(R (R Z7021 u44 44) u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4084,(R Z7661 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1355,(R Z4977 u126 126),Z1355,Z1355⟩,⟨Z2071,(R Z5733 u106 106),Z2071,Z2071⟩,⟨(R u127 Z3038 127),(R Z7166 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z568,Z4426,(R Z7740 u64 64),Z568⟩,⟨(R u29 Z1479 29),(R Z5239 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2299 45),Z6756,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3427,(R Z7308 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R Z7506 u88 88),(R u65 Z68 65)⟩,⟨Z979,(R Z4745 u8 8),(R (R Z7829 u44 44) u64 64),Z979⟩,⟨Z1800,(R Z5489 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2530 49),Z6876,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3881,(R Z7596 u64 64),(R Z270 u8 8)⟩,⟨Z1190,(R Z4863 u8 8),Z1190,Z1190⟩,⟨Z1951,Z5612,Z1951,Z1951⟩,⟨Z2803,Z7064,Z2803,Z2803⟩⟩,⟨⟨Z483,Z4196,(R (R Z7677 u64 64) u88 88),Z483⟩,⟨Z1390,Z5002,Z1390,Z1390⟩,⟨Z2145,(R Z5791 u103 103),Z2145,Z2145⟩,⟨(R Z3180 u64 64),Z7222,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z606,(R Z4507 u126 126),Z7757,Z606⟩,⟨(R u93 Z1527 93),(R Z5266 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6798,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,(R Z7332 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z7525,(R u65 Z116 65)⟩,⟨(R u84 Z1039 84),(R Z4800 u8 8),(R Z7848 u64 64),(R u84 Z1039 84)⟩,⟨Z1837,Z5523,Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z6950,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4010 u8 8),(R (R Z7617 u44 44) u64 64),(R u78 Z291 78)⟩,⟨(R u29 Z1261 29),Z4922,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,Z5658,Z1973,Z1973⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7100 u44 44),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z529,Z4234,(R Z7696 u64 64),Z529⟩,⟨Z1412,(R Z5027 u126 126),Z1412,Z1412⟩,⟨(R Z2212 u44 44),Z5997,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R Z7250 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4547 u126 126),(R Z7775 u64 64),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5293 u106 106),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6822 u44 44) u88 88),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3543,(R Z7355 u44 44),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7380 u44 44),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4616 u126 126),(R Z7799 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5444,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),Z6845,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z174,Z3774,(R Z7546 u44 44),Z174⟩,⟨Z1114,(R Z4826 u8 8),Z1114,Z1114⟩,⟨Z1863,Z5553,Z1863,Z1863⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7001,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4062,(R Z7647 u88 88),(R Z348 u103 103)⟩,⟨Z1333,Z4960,Z1333,Z1333⟩,⟨Z2032,Z5712,Z2032,Z2032⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7148,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4351,Z7723,Z556⟩,⟨Z1451,(R Z5220 u126 126),Z1451,Z1451⟩,⟨Z2241,Z6731,Z2241,Z2241⟩,⟨Z3372,(R Z7275 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7492,(R u1 Z40 1)⟩,⟨(R u84 Z924 84),(R Z4703 u126 126),(R Z7816 u64 64),(R u84 Z924 84)⟩,⟨Z1761,Z5467,Z1761,Z1761⟩,⟨(R u113 Z2517 113),(R Z6862 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3862,(R Z7567 u88 88),(R u1 Z195 1)⟩,⟨Z1148,(R (R Z4847 u8 8) u126 126),Z1148,Z1148⟩,⟨Z1925,(R Z5596 u126 126),Z1925,Z1925⟩,⟨(R u56 Z2750 56),Z7028,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4095 u106 106),(R Z7665 u88 88),(R u1 Z408 1)⟩,⟨Z1359,Z4982,Z1359,Z1359⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5745 u126 126),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3049 u124 124),(R Z7181 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4435,Z7744,(R u16 Z576 16)⟩,⟨(R u93 Z1486 93),Z5248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R Z6763 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3464,Z7312,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3682,(R Z7510 u88 88),Z88⟩,⟨(R u84 Z1018 84),(R Z4770 u8 8),Z7833,(R u84 Z1018 84)⟩,⟨Z1815,(R Z5501 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R Z6882 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z276,(R Z3983 u8 8),(R Z7604 u64 64),Z276⟩,⟨(R Z1196 u88 88),(R Z4870 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z5619,Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),Z7084,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u78 Z491 78),Z4212,(R (R Z7681 u64 64) u88 88),(R u78 Z491 78)⟩,⟨Z1395,Z5006,Z1395,Z1395⟩,⟨(R Z2157 u44 44),(R (R Z5800 u106 106) u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3242 127),(R Z7230 u88 88),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4518,Z7761,(R Z613 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5271,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2337 45),Z6803,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3505,(R Z7337 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R Z7530 u64 64),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z4804 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5527,Z1847,Z1847⟩,⟨(R u49 Z2589 49),Z6956,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,(R (R Z4019 u8 8) u103 103),Z7624,Z300⟩,⟨(R u93 Z1292 93),Z4926,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1983,(R Z5670 u126 126),Z1983,Z1983⟩,⟨Z2893,(R Z7115 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z536,(R Z4248 u126 126),Z7700,Z536⟩,⟨(R u60 Z1417 60),(R (R Z5034 u103 103) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2219,Z6223,Z2219,Z2219⟩,⟨Z3328,(R Z7256 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z750,(R Z4557 u103 103),(R Z7779 u44 44),Z750⟩,⟨(R u93 Z1593 93),(R Z5305 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6826 u88 88),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3563,Z7360,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7386,(R u65 Z27 65)⟩,⟨Z883,(R Z4632 u103 103),Z7803,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5449,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6849 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3828,(R (R Z7551 u44 44) u64 64),Z178⟩,⟨Z1121,(R (R Z4830 u8 8) u103 103),Z1121,Z1121⟩,⟨Z1867,(R Z5560 u103 103),Z1867,Z1867⟩,⟨Z2681,(R Z7008 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z352 u103 103),Z4070,(R Z7652 u88 88),(R Z352 u103 103)⟩,⟨Z1343,Z4967,Z1343,Z1343⟩,⟨(R u56 Z2038 56),Z5719,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7153 u44 44),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z560,(R Z4364 u126 126),(R Z7729 u64 64),Z560⟩,⟨(R u29 Z1468 29),Z5226,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2286,Z6743,Z2286,Z2286⟩,⟨Z3378,(R Z7282 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,Z7496,(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R Z4737 u8 8),(R Z7820 u44 44),(R Z957 u20 20)⟩,⟨Z1770,(R Z5474 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z6866 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7575 u88 88),(R u65 Z227 65)⟩,⟨Z1158,(R (R Z4852 u8 8) u106 106),Z1158,Z1158⟩,⟨Z1940,(R Z5601 u106 106),Z1940,Z1940⟩,⟨(R (R Z2781 u120 120) u126 126),Z7039,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4103,(R (R Z7669 u44 44) u88 88),(R u65 Z446 65)⟩,⟨Z1370,Z4986,Z1370,Z1370⟩,⟨(R u45 Z2084 45),(R Z5762 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3067 60),(R Z7203 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z589 u44 44),Z4452,(R Z7748 u44 44),(R Z589 u44 44)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5253,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2314 109),Z6771,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3471,Z7317,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,Z7514,(R u1 Z92 1)⟩,⟨(R u84 Z1025 84),(R Z4774 u8 8),(R Z7839 u64 64),(R u84 Z1025 84)⟩,⟨Z1821,Z5512,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6898,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,(R Z3992 u8 8),Z7608,Z283⟩,⟨Z1200,(R (R Z4878 u8 8) u103 103),Z1200,Z1200⟩,⟨Z1963,(R Z5627 u103 103),Z1963,Z1963⟩,⟨(R u56 Z2846 56),(R Z7088 u44 44),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u78 Z502 78),Z4217,(R (R Z7686 u64 64) u88 88),(R u78 Z502 78)⟩,⟨Z1402,(R Z5013 u103 103),Z1402,Z1402⟩,⟨Z2161,(R (R Z5817 u103 103) u106 106),Z2161,Z2161⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7234 u88 88),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4524 u103 103),(R Z7767 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5278 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R Z6811 u44 44),Z2382,Z2382⟩,⟨Z3530,(R (R Z7342 u64 64) u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7534,(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R Z4808 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z5534 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R Z6970 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4027 u8 8),(R Z7635 u88 88),(R Z321 u8 8)⟩,⟨Z1307,(R Z4930 u106 106),Z1307,Z1307⟩,⟨Z1990,Z5675,Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z7123,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,Z4322,Z7707,Z541⟩,⟨Z1425,Z5042,Z1425,Z1425⟩,⟨Z2224,(R Z6473 u88 88),Z2224,Z2224⟩,⟨Z3339,Z7260,Z3339,Z3339⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4572,Z7784,(R (R Z773 u77 77) u80 80)⟩,⟨(R u16 Z1618 16),(R Z5424 u106 106),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2466,Z6831,Z2466,Z2466⟩,⟨Z3570,Z7364,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,Z7372,(R u1 Z8 1)⟩,⟨(R u16 Z796 16),(R Z4595 u106 106),Z7789,(R u16 Z796 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5433,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2475,(R Z6838 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R Z163 u8 8),Z3759,(R Z7539 u44 44),(R Z163 u8 8)⟩,⟨Z1096,(R Z4816 u8 8),Z1096,Z1096⟩,⟨Z1856,Z5542,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z6979 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,(R Z4032 u8 8),(R Z7640 u88 88),Z329⟩,⟨Z1323,Z4953,Z1323,Z1323⟩,⟨Z1999,(R Z5688 u106 106),Z1999,Z1999⟩,⟨(R Z2942 u125 125),Z7132,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z546,Z4331,(R Z7712 u44 44),Z546⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨Z2232,Z6677,Z2232,Z2232⟩,⟨Z3355,Z7268,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7391 u64 64),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R (R Z4666 u106 106) u126 126),Z7808,(R Z906 u20 20)⟩,⟨Z1729,(R Z5457 u106 106),Z1729,Z1729⟩,⟨(R u113 Z2510 113),(R Z6855 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3852,(R Z7556 u64 64),(R u84 Z183 84)⟩,⟨Z1140,(R Z4838 u8 8),Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R (R Z5570 u106 106) u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),Z7013,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4079,(R Z7657 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1352,(R Z4972 u106 106),Z1352,Z1352⟩,⟨(R Z2052 u8 8),(R Z5727 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3015,(R Z7162 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z565,Z4403,Z7736,Z565⟩,⟨(R u29 Z1473 29),Z5236,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6752 u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3413,(R Z7289 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R Z7503 u88 88),(R u65 Z65 65)⟩,⟨(R u84 Z968 84),(R Z4742 u8 8),(R Z7825 u44 44),(R u84 Z968 84)⟩,⟨Z1789,(R Z5483 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2527 49),(R Z6873 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3877,Z7589,Z247⟩,⟨Z1172,(R (R Z4860 u8 8) u103 103),Z1172,Z1172⟩,⟨Z1948,(R Z5609 u103 103),Z1948,Z1948⟩,⟨(R (R Z2786 u120 120) u126 126),Z7060,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z475,(R Z4116 u126 126),(R Z7674 u88 88),Z475⟩,⟨Z1382,(R Z4995 u106 106),Z1382,Z1382⟩,⟨(R u109 Z2128 109),Z5774,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7209,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z600,(R Z4487 u106 106),(R (R Z7753 u44 44) u64 64),Z600⟩,⟨(R u29 Z1505 29),(R Z5261 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6793,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3493,(R Z7325 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3712,Z7522,(R u1 Z103 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4779 u8 8),(R Z7845 u64 64),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1830,(R Z5519 u126 126),Z1830,Z1830⟩,⟨Z2575,(R Z6947 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z288 78),(R Z4006 u8 8),(R Z7613 u44 44),(R u78 Z288 78)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4889 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1969,(R Z5645 u126 126),Z1969,Z1969⟩,⟨(R u56 Z2856 56),(R Z7094 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z522,(R Z4227 u106 106),Z7692,Z522⟩,⟨Z1409,(R Z5022 u106 106),Z1409,Z1409⟩,⟨Z2209,(R Z5855 u126 126),Z2209,Z2209⟩,⟨(R u127 Z3300 127),(R Z7247 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4535,Z7772,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1580 93),(R Z5286 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R Z6819 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3538,(R Z7352 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7377 u44 44),(R u65 Z20 65)⟩,⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4604,(R Z7796 u64 64),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5437,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6842,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3763,Z7543,(R (R Z167 u8 8) u20 20)⟩,⟨Z1107,(R Z4820 u8 8),Z1107,Z1107⟩,⟨Z1860,(R Z5549 u126 126),Z1860,Z1860⟩,⟨Z2628,(R Z6991 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z340,Z4054,(R Z7644 u88 88),Z340⟩,⟨Z1330,Z4957,Z1330,Z1330⟩,⟨Z2003,(R Z5709 u103 103),Z2003,Z2003⟩,⟨(R u60 Z2959 60),(R Z7145 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z551,(R Z4343 u106 106),Z7718,Z551⟩,⟨Z1445,(R Z5215 u106 106),Z1445,Z1445⟩,⟨Z2238,Z6723,Z2238,Z2238⟩,⟨Z3365,(R Z7272 u44 44),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7489 u88 88),(R u1 Z37 1)⟩,⟨(R u84 Z921 84),Z4676,Z7812,(R u84 Z921 84)⟩,⟨Z1751,Z5464,Z1751,Z1751⟩,⟨(R u113 Z2514 113),Z6859,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3859,(R Z7560 u64 64),(R u84 Z187 84)⟩,⟨(R Z1145 u88 88),(R (R Z4842 u8 8) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),Z5587,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2745 56),Z7022,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4086,(R Z7662 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1356,Z4979,Z1356,Z1356⟩,⟨Z2074,(R (R Z5736 u106 106) u126 126),Z2074,Z2074⟩,⟨(R u127 Z3042 127),Z7168,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4427,(R Z7741 u44 44),(R u16 Z570 16)⟩,⟨(R u29 Z1483 29),(R Z5240 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),(R Z6757 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3437,Z7309,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R Z7507 u88 88),(R u65 Z69 65)⟩,⟨Z980,(R Z4746 u8 8),(R Z7830 u44 44),Z980⟩,⟨(R Z1812 u103 103),(R (R Z5492 u106 106) u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6877 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z3974 u8 8),Z7597,(R (R Z271 u8 8) u14 14)⟩,⟨Z1192,(R (R Z4866 u8 8) u126 126),Z1192,Z1192⟩,⟨Z1953,(R Z5615 u126 126),Z1953,Z1953⟩,⟨Z2806,(R Z7067 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z484 u14 14),Z4203,(R Z7678 u88 88),(R Z484 u14 14)⟩,⟨Z1391,Z5003,Z1391,Z1391⟩,⟨Z2153,(R (R Z5794 u103 103) u126 126),Z2153,Z2153⟩,⟨(R Z3181 u64 64),(R Z7227 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z607,Z4514,(R Z7758 u64 64),Z607⟩,⟨(R u93 Z1528 93),Z5268,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),(R Z6799 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3500,(R Z7334 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,Z7526,(R u65 Z117 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4801 u8 8),(R Z7850 u64 64),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1839 u44 44),(R Z5524 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2579 49),Z6951,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,(R Z4012 u8 8),Z7618,Z292⟩,⟨(R u93 Z1281 93),Z4923,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,(R Z5661 u126 126),Z1974,Z1974⟩,⟨(R (R u56 Z2864 56) u64 64),Z7102,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z531,Z4235,Z7697,Z531⟩,⟨Z1413,(R (R Z5029 u103 103) u106 106),Z1413,Z1413⟩,⟨(R Z2214 u44 44),Z5999,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3320,Z7251,Z3320,Z3320⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4548 u126 126),(R Z7776 u44 44),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1590 93),(R (R Z5296 u106 106) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R Z6823 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3546,Z7356,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7381 u44 44),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4623 u103 103) u106 106),(R Z7800 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5445,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6846,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3823,(R Z7547 u44 44),(R u84 Z175 84)⟩,⟨Z1117,(R Z4827 u8 8),Z1117,Z1117⟩,⟨Z1864,Z5554,Z1864,Z1864⟩,⟨(R u84 Z2664 84),(R Z7002 u44 44),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z349 u103 103),Z4063,(R Z7648 u88 88),(R Z349 u103 103)⟩,⟨Z1335,Z4961,Z1335,Z1335⟩,⟨(R u56 Z2033 56),(R Z5715 u126 126),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7149,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z557,Z4352,Z7724,Z557⟩,⟨(R u84 Z1453 84),Z5222,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2273,Z6734,Z2273,Z2273⟩,⟨Z3373,(R Z7276 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7493,(R u1 Z41 1)⟩,⟨Z926,(R Z4704 u126 126),(R Z7817 u64 64),Z926⟩,⟨(R Z1762 u106 106),Z5468,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2518 113),(R Z6863 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z218,Z3863,(R Z7570 u88 88),Z218⟩,⟨Z1149,(R Z4849 u8 8),Z1149,Z1149⟩,⟨Z1930,Z5598,Z1930,Z1930⟩,⟨Z2754,Z7029,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u106 106),(R (R Z7666 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1360,(R Z4983 u103 103),Z1360,Z1360⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5753 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 Z3054 60),Z7183,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4442 u106 106),Z7745,(R u16 Z577 16)⟩,⟨(R u93 Z1489 93),Z5249,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2308 45),Z6765,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3465,(R Z7313 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R (R Z7511 u64 64) u88 88),(R u1 Z89 1)⟩,⟨(R u84 Z1019 84),(R Z4771 u8 8),Z7834,(R u84 Z1019 84)⟩,⟨(R Z1817 u103 103),Z5509,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),(R Z6883 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z277,(R Z3984 u8 8),(R Z7605 u44 44),Z277⟩,⟨(R Z1197 u88 88),(R Z4871 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,Z5620,Z1960,Z1960⟩,⟨(R u56 Z2841 56),Z7085,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u78 Z496 78),Z4214,(R Z7683 u88 88),(R u78 Z496 78)⟩,⟨Z1396,Z5007,Z1396,Z1396⟩,⟨(R Z2158 u44 44),Z5802,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3245 127),(R (R Z7231 u44 44) u88 88),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4519,(R Z7762 u64 64),(R Z614 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5272,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2357 109),(R Z6805 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,(R Z7338 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,Z7531,(R u65 Z127 65)⟩,⟨(R u29 Z1056 29),(R (R Z4805 u8 8) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1848,(R Z5530 u126 126),Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R Z6958 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,(R (R Z4020 u8 8) u103 103),Z7625,Z314⟩,⟨(R u93 Z1293 93),Z4927,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1984,(R Z5672 u103 103),Z1984,Z1984⟩,⟨(R u49 Z2895 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z537,Z4314,(R Z7704 u64 64),Z537⟩,⟨Z1419,(R Z5036 u106 106),Z1419,Z1419⟩,⟨Z2220,Z6283,Z2220,Z2220⟩,⟨Z3331,Z7257,Z3331,Z3331⟩⟩,⟨⟨Z767,(R Z4558 u103 103),(R Z7780 u44 44),Z767⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5418,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2435,(R (R Z6828 u64 64) u88 88),Z2435,Z2435⟩,⟨Z3564,(R Z7361 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨Z900,(R (R Z4643 u103 103) u126 126),Z7804,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5452 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6850,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3829,Z7552,(R u84 Z179 84)⟩,⟨Z1127,(R (R Z4831 u8 8) u106 106),Z1127,Z1127⟩,⟨Z1868,(R Z5561 u103 103),Z1868,Z1868⟩,⟨(R u49 Z2682 49),(R Z7009 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z4071,(R (R Z7653 u44 44) u88 88),Z380⟩,⟨Z1345,Z4968,Z1345,Z1345⟩,⟨Z2041,Z5720,Z2041,Z2041⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7154 u44 44),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z561,Z4378,(R Z7731 u64 64),Z561⟩,⟨(R u29 Z1469 29),(R Z5227 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6745,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3382,Z7283,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,Z7498,(R u1 Z45 1)⟩,⟨(R Z959 u20 20),(R Z4738 u8 8),(R Z7821 u44 44),(R Z959 u20 20)⟩,⟨Z1771,Z5475,Z1771,Z1771⟩,⟨Z2522,(R Z6867 u44 44),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7576 u88 88),(R u65 Z232 65)⟩,⟨Z1160,(R Z4853 u8 8),Z1160,Z1160⟩,⟨Z1943,Z5602,Z1943,Z1943⟩,⟨(R (R Z2782 u120 120) u126 126),Z7048,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4104,(R (R Z7670 u44 44) u88 88),(R u65 Z447 65)⟩,⟨Z1374,(R Z4989 u126 126),Z1374,Z1374⟩,⟨(R u45 Z2089 45),(R Z5763 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7205,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z593,(R Z4462 u126 126),(R Z7749 u44 44),Z593⟩,⟨Z1500,(R Z5256 u126 126),Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R Z6772 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3472,(R Z7319 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3689,(R Z7515 u44 44),(R u1 Z99 1)⟩,⟨(R u84 Z1029 84),(R Z4775 u8 8),(R Z7841 u64 64),(R u84 Z1029 84)⟩,⟨Z1822,(R Z5513 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R Z6900 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z284 78),(R Z3998 u8 8),Z7609,(R u78 Z284 78)⟩,⟨Z1203,(R (R (R Z4881 u8 8) u103 103) u126 126),Z1203,Z1203⟩,⟨Z1964,(R (R Z5630 u103 103) u126 126),Z1964,Z1964⟩,⟨(R u56 Z2847 56),Z7089,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z509 u106 106),Z4219,Z7688,(R Z509 u106 106)⟩,⟨Z1403,(R Z5014 u106 106),Z1403,Z1403⟩,⟨(R Z2162 u44 44),(R (R (R Z5821 u103 103) u106 106) u126 126),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7237 u64 64) u88 88),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4527 u106 106),(R Z7768 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1556 29),Z5279,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6813,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3531,Z7345,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3738,Z7535,Z139⟩,⟨(R u93 Z1082 93),(R (R Z4811 u8 8) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R Z5535 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z6973 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4028 u8 8),(R (R Z7636 u44 44) u88 88),(R Z322 u8 8)⟩,⟨Z1309,Z4931,Z1309,Z1309⟩,⟨Z1994,(R Z5678 u126 126),Z1994,Z1994⟩,⟨(R u113 Z2928 113),Z7125,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4323,Z7708,Z542⟩,⟨(R u60 Z1426 60),(R Z5045 u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,(R Z6475 u88 88),Z2225,Z2225⟩,⟨Z3341,(R Z7264 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4583 u126 126),Z7785,(R (R Z774 u77 77) u80 80)⟩,⟨(R u16 Z1623 16),Z5425,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2467,(R Z6832 u44 44),Z2467,Z2467⟩,⟨Z3572,Z7365,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z7373,(R u1 Z12 1)⟩,⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4599,(R Z7790 u64 64),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1654 u88 88),Z5434,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2478,Z6839,Z2478,Z2478⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3760,Z7540,(R (R Z164 u8 8) u20 20)⟩,⟨Z1101,(R Z4817 u8 8),Z1101,Z1101⟩,⟨Z1857,(R Z5544 u106 106),Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z331,(R (R Z4042 u8 8) u126 126),(R Z7641 u88 88),Z331⟩,⟨Z1327,Z4954,Z1327,Z1327⟩,⟨Z2000,Z5693,Z2000,Z2000⟩,⟨Z2946,(R Z7138 u44 44),Z2946,Z2946⟩⟩,⟨⟨Z547,Z4334,(R Z7713 u44 44),Z547⟩,⟨(R u84 Z1441 84),Z5212,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2235,Z6679,Z2235,Z2235⟩,⟨Z3357,Z7269,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7394 u64 64),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R (R Z4667 u106 106) u126 126),Z7809,(R Z907 u20 20)⟩,⟨Z1735,Z5458,Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z6856 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3854,Z7557,(R u84 Z184 84)⟩,⟨(R Z1142 u88 88),(R Z4839 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1886 45),Z5572,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2726 113),(R Z7016 u44 44),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4080,(R (R Z7659 u64 64) u88 88),(R Z401 u80 80)⟩,⟨Z1353,Z4973,Z1353,Z1353⟩,⟨Z2067,(R (R Z5730 u103 103) u126 126),Z2067,Z2067⟩,⟨(R Z3025 u63 63),Z7163,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u16 Z566 16),Z4404,Z7738,(R u16 Z566 16)⟩,⟨(R u29 Z1474 29),Z5237,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6754,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,(R Z7291 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R Z7504 u88 88),(R u65 Z66 65)⟩,⟨(R u84 Z969 84),(R (R Z4743 u8 8) u103 103),(R (R Z7826 u44 44) u64 64),(R u84 Z969 84)⟩,⟨Z1791,(R (R Z5486 u103 103) u126 126),Z1791,Z1791⟩,⟨(R u49 Z2528 49),Z6874,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3878,(R Z7590 u44 44),(R (R Z268 u8 8) u14 14)⟩,⟨Z1186,(R (R Z4861 u8 8) u106 106),Z1186,Z1186⟩,⟨Z1949,(R Z5610 u106 106),Z1949,Z1949⟩,⟨Z2787,(R Z7061 u44 44),Z2787,Z2787⟩⟩,⟨⟨Z479,Z4194,(R Z7675 u88 88),Z479⟩,⟨Z1383,Z4997,Z1383,Z1383⟩,⟨(R Z2133 u106 106),(R Z5777 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7210,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z601,Z4496,Z7754,Z601⟩,⟨(R u29 Z1507 29),Z5262,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R Z6794 u88 88),Z2329,Z2329⟩,⟨Z3495,Z7327,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,Z7523,(R u1 Z104 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4782 u8 8) u126 126),Z7846,(R (R u84 Z1037 84) u88 88)⟩,⟨Z1831,Z5521,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6948,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z289,(R Z4007 u8 8),(R Z7614 u44 44),Z289⟩,⟨Z1254,(R (R Z4892 u8 8) u126 126),Z1254,Z1254⟩,⟨Z1971,Z5653,Z1971,Z1971⟩,⟨(R u56 Z2859 56),Z7097,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z525,(R Z4228 u106 106),Z7693,Z525⟩,⟨Z1410,Z5023,Z1410,Z1410⟩,⟨(R Z2210 u44 44),(R Z5981 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7248,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4536,Z7773,(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5290 u103 103) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),(R Z6820 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3540,Z7353,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7378 u44 44),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4614 u126 126),(R Z7797 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5438,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),Z6843,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z172,Z3764,Z7544,Z172⟩,⟨Z1108,(R Z4821 u8 8),Z1108,Z1108⟩,⟨Z1861,(R Z5551 u103 103),Z1861,Z1861⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6994 u44 44),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z343,Z4055,(R (R Z7645 u44 44) u88 88),Z343⟩,⟨Z1331,(R Z4958 u103 103),Z1331,Z1331⟩,⟨Z2030,(R Z5710 u106 106),Z2030,Z2030⟩,⟨(R u60 Z2962 60),Z7146,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z554,Z4346,Z7719,Z554⟩,⟨(R u84 Z1447 84),Z5216,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2239,(R Z6724 u44 44),Z2239,Z2239⟩,⟨Z3366,(R Z7273 u44 44),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7490,(R u1 Z38 1)⟩,⟨(R u84 Z922 84),(R Z4687 u126 126),Z7813,(R u84 Z922 84)⟩,⟨(R Z1759 u106 106),(R Z5465 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2515 113),Z6860,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3860,(R Z7563 u64 64),Z189⟩,⟨Z1146,(R Z4843 u8 8),Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z5588,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2748 56),(R Z7026 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4088,(R Z7663 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1357,Z4980,Z1357,Z1357⟩,⟨(R (R Z2077 u103 103) u120 120),Z5738,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 Z3043 127),Z7174,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u16 Z571 16),Z4428,Z7742,(R u16 Z571 16)⟩,⟨(R u93 Z1484 93),Z5241,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6759,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3460,Z7310,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,(R Z7508 u88 88),(R u65 Z70 65)⟩,⟨Z988,(R (R Z4749 u8 8) u126 126),(R (R Z7831 u44 44) u64 64),Z988⟩,⟨(R Z1813 u103 103),Z5494,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6878,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z3976 u8 8),(R Z7598 u44 44),(R (R Z273 u8 8) u14 14)⟩,⟨Z1193,(R (R Z4868 u8 8) u103 103),Z1193,Z1193⟩,⟨Z1954,(R Z5617 u103 103),Z1954,Z1954⟩,⟨(R u127 Z2828 127),Z7082,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4210,(R Z7679 u88 88),(R u78 Z486 78)⟩,⟨Z1392,(R Z5004 u103 103),Z1392,Z1392⟩,⟨Z2154,(R Z5796 u106 106),Z2154,Z2154⟩,⟨(R Z3182 u64 64),(R Z7228 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z611,Z4515,Z7759,Z611⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5269 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2334 45),Z6801,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3501,(R Z7335 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7527,(R u65 Z118 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4802 u8 8),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1843 u44 44),(R Z5525 u106 106),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2587 49),(R Z6952 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4015 u8 8),(R Z7622 u64 64),(R u78 Z293 78)⟩,⟨(R u93 Z1286 93),Z4924,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R Z5664 u103 103),Z1975,Z1975⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7110 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z533,Z4236,(R Z7698 u44 44),Z533⟩,⟨Z1414,(R Z5030 u103 103),Z1414,Z1414⟩,⟨Z2217,Z6017,Z2217,Z2217⟩,⟨Z3323,Z7252,Z3323,Z3323⟩⟩,⟨⟨Z724,Z4555,(R Z7777 u44 44),Z724⟩,⟨(R u93 Z1591 93),Z5298,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6824 u88 88),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3547,Z7357,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7382 u44 44) u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4627 u103 103),(R Z7801 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6847 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z176,Z3826,(R Z7548 u44 44),Z176⟩,⟨Z1118,(R Z4828 u8 8),Z1118,Z1118⟩,⟨Z1865,(R Z5557 u126 126),Z1865,Z1865⟩,⟨(R u84 Z2670 84),Z7004,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z350 u103 103),Z4064,(R Z7649 u88 88),(R Z350 u103 103)⟩,⟨Z1336,(R Z4964 u126 126),Z1336,Z1336⟩,⟨Z2035,(R Z5717 u103 103),Z2035,Z2035⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7151 u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z558,(R Z4362 u126 126),Z7725,Z558⟩,⟨(R u84 Z1456 84),Z5224,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2275,Z6735,Z2275,Z2275⟩,⟨Z3375,Z7278,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7494 u44 44),(R u1 Z42 1)⟩,⟨Z934,(R Z4734 u8 8),(R Z7818 u44 44),Z934⟩,⟨(R Z1763 u106 106),(R Z5471 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2519 113),(R Z6864 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R (R Z7571 u44 44) u88 88),(R u65 Z221 65)⟩,⟨Z1154,(R Z4850 u8 8),Z1154,Z1154⟩,⟨Z1936,Z5599,Z1936,Z1936⟩,⟨Z2770,(R Z7030 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4099,(R (R Z7667 u44 44) u88 88),(R u65 Z440 65)⟩,⟨Z1368,(R Z4984 u106 106),Z1368,Z1368⟩,⟨(R Z2082 u120 120),Z5756,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 Z3056 60),(R Z7187 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z579,(R Z4443 u106 106),Z7746,Z579⟩,⟨(R u93 Z1490 93),(R Z5250 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z6769,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3467,Z7314,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,Z7512,(R u1 Z90 1)⟩,⟨(R u84 Z1023 84),(R Z4772 u8 8),Z7835,(R u84 Z1023 84)⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6887,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z3990 u8 8),Z7606,(R u78 Z281 78)⟩,⟨(R Z1198 u88 88),(R (R Z4874 u8 8) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,(R Z5623 u126 126),Z1961,Z1961⟩,⟨(R u56 Z2843 56),Z7086,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u78 Z497 78),Z4215,(R (R Z7684 u64 64) u88 88),(R u78 Z497 78)⟩,⟨Z1400,(R Z5010 u126 126),Z1400,Z1400⟩,⟨(R Z2159 u44 44),(R Z5805 u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3246 127),(R Z7232 u88 88),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4520,Z7763,(R Z616 u80 80)⟩,⟨Z1553,(R Z5275 u126 126),Z1553,Z1553⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6806 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3527,(R Z7340 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z7532 u44 44),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R (R Z4806 u8 8) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,Z5532,Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R Z6964 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z318,(R (R Z4023 u8 8) u106 106),(R Z7626 u64 64),Z318⟩,⟨(R u93 Z1299 93),Z4928,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1987,(R Z5673 u106 106),Z1987,Z1987⟩,⟨(R u49 Z2907 49),Z7120,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z538,Z4318,(R Z7705 u44 44),Z538⟩,⟨(R u60 Z1420 60),(R Z5037 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2222,(R Z6289 u64 64),Z2222,Z2222⟩,⟨Z3333,(R Z7258 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4559 u103 103),(R (R Z7781 u44 44) u64 64),(R (R Z771 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5420,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u16 Z2450 16),Z6829,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3566,Z7362,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,Z7388,(R u65 Z29 65)⟩,⟨Z901,(R Z4651 u106 106),Z7805,Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6851,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z180,Z3830,Z7553,Z180⟩,⟨Z1128,(R Z4832 u8 8),Z1128,Z1128⟩,⟨Z1869,(R (R Z5564 u103 103) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2708 113),Z7010,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z4075,(R Z7654 u88 88),Z383⟩,⟨Z1347,Z4969,Z1347,Z1347⟩,⟨(R u56 Z2042 56),(R Z5723 u126 126),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2999,(R Z7155 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z562,Z4379,Z7733,Z562⟩,⟨(R u29 Z1470 29),(R Z5228 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6747 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3384,Z7284,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R Z7500 u64 64),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),(R Z4739 u8 8),(R (R Z7822 u44 44) u64 64),(R Z960 u20 20)⟩,⟨Z1773,Z5476,Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,Z7580,(R u65 Z233 65)⟩,⟨Z1165,(R Z4854 u8 8),Z1165,Z1165⟩,⟨Z1945,Z5603,Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z7054,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4113 u126 126),(R (R Z7671 u44 44) u88 88),(R u65 Z452 65)⟩,⟨Z1377,Z4991,Z1377,Z1377⟩,⟨(R u45 Z2090 45),(R (R Z5766 u103 103) u126 126),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7206,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z594,(R Z4463 u126 126),(R Z7750 u44 44),Z594⟩,⟨(R u29 Z1501 29),Z5258,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6774,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3488,(R Z7320 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,Z7516,(R u1 Z100 1)⟩,⟨(R u84 Z1030 84),(R (R Z4776 u8 8) u103 103),(R Z7842 u64 64),(R u84 Z1030 84)⟩,⟨Z1824,(R Z5514 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6918,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,(R Z3999 u8 8),Z7610,Z285⟩,⟨(R u56 Z1205 56),(R (R Z4883 u8 8) u106 106),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1966,(R Z5632 u106 106),Z1966,Z1966⟩,⟨(R u56 Z2850 56),Z7091,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z512,Z4220,Z7689,Z512⟩,⟨Z1406,Z5016,Z1406,Z1406⟩,⟨Z2189,(R (R Z5826 u103 103) u126 126),Z2189,Z2189⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7240,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4528 u106 106),(R Z7769 u44 44),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),Z5280,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),Z6815,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3533,(R Z7346 u44 44),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7536,Z141⟩,⟨(R u93 Z1083 93),(R Z4813 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,Z5536,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6974 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4029 u8 8),(R Z7637 u88 88),(R Z323 u8 8)⟩,⟨Z1316,Z4932,Z1316,Z1316⟩,⟨Z1995,(R Z5681 u103 103),Z1995,Z1995⟩,⟨(R u113 Z2933 113),(R Z7127 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,Z4326,Z7709,Z543⟩,⟨(R u60 Z1429 60),(R Z5049 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z6589,Z2229,Z2229⟩,⟨Z3351,(R Z7265 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z783 16),(R Z4584 u126 126),(R Z7786 u64 64),(R u16 Z783 16)⟩,⟨(R Z1628 u64 64),Z5426,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2469,Z6833,Z2469,Z2469⟩,⟨Z3574,(R Z7369 u64 64),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40250 ok40250)
