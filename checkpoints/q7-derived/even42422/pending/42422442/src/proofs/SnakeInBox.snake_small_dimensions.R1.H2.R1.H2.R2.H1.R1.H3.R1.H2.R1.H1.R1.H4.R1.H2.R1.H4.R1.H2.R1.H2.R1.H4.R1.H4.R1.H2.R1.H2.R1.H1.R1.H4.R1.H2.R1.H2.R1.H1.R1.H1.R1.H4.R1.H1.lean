import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s32996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 9002947965552190685254) (lf 57349)) (node (lf 8486322024707295297670) (lf 1008889885857480728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 7674674278363839266836) (lf 16577847527) (lf 16577847527))) (node (node (lf 13423018116) (lf 864780748853870616) (lf 13423018116) (lf 13423018116)) (node (lf 105564995961004) (lf 7084333436405832597532) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 138002668584992) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 1107976775717404704) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 1008913531800387648) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 14227767336) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272597) (lf 1130538759688732742) (lf 6510272597) (lf 6510272597)) (node (lf 9445881521099733975230) (lf 7305739405685070168100) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143888187405) (lf 327696) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 8264961099116549947444) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600452128) (lf 8781587004781436207116) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 936856486444400708) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3457393) (lf 9076870070726705397868) (lf 1597575)) (node (lf 1417261) (lf 9371729699350954491928) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1130533258238197772) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 1044917583901622294) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 963856087936163868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93089501971846011145191444) (lf 100066027552796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 1130533259848810532) (lf 123709085556937) (lf 123709085556937)) (node (lf 65427854778423) (lf 1107986671322202144) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 117110136348821) (lf 963886881576763476) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719513) (lf 9371756731943835041836) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 140754334580840) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 1153030367264423972) (lf 3326211) (lf 3326211))) (node (node (lf 14899724430) (lf 819754091852234768) (lf 14899724430) (lf 14899724430)) (node (lf 1441187618913452064) (lf 116560312827956) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1876163) (lf 7674584203072756809742) (lf 1876163) (lf 1876163)) (node (lf 3277113) (lf 1098992670099800144) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 9371810764144247308312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1107982275423682582) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 117660831105064) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759956) (lf 8265096193911231774748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 138001864065092) (lf 5704818709) (lf 5704818709)) (node (lf 17249001717) (lf 1071971067906097184) (lf 17249001717) (lf 17249001717))) (node (node (lf 10268893331) (lf 83565568262160) (lf 10268893331) (lf 10268893331)) (node (lf 1564861) (lf 7896161321232462676012) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 747674506507845644) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 1044931881714122790) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 1144019866924613648) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9371900852629469298742) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 9076861011850404134926) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 9002893914660080746552) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 109955995164688) (lf 1237127) (lf 1237127)) (node (lf 131403519221931) (lf 810733698323644444) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707800064226900869260) (lf 1130504671606538262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 1153056754604359702) (lf 7449976937) (lf 7449976937))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 12080021544) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986667591) (lf 1130537659237564472) (lf 7986667591) (lf 7986667591)) (node (lf 1040507) (lf 792724804888477732) (lf 1040507) (lf 1040507))) (node (node (lf 31337759301653) (lf 864776894657298448) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 7822284274044454305838) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 882802293383659532) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 8560226090190170095654) (lf 3211553) (lf 3211553))) (node (node (lf 1026919682161262724) (lf 1144037459110920208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 8707601874500905631764) (lf 16443547813) (lf 16443547813)) (node (lf 3408215) (lf 7674737355146901635140) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 9003056051943247773766) (lf 155655)) (node (lf 57728185999397) (lf 7084324427007554584600) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436416071) (lf 123159530176596) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 8560172037099036901396) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 1008913529116033048) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 138005084799008) (lf 663625) (lf 663625)) (node (lf 13724904574675183108148) (lf 108863462883360) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 1144019869408149568) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772715033) (lf 15033172008) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510272537) (lf 1130533262801600592) (lf 6510272537) (lf 6510272537)) (node (lf 17249067201) (lf 1153022670682914852) (lf 17249067201) (lf 17249067201))) (node (node (lf 85837127663780156267462668) (lf 900814488306286608) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 8265006135112823734324) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 6051198666989325418510) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408175) (lf 1107993272284790852) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856059404) (lf 8264952076524132401176) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747652) (lf 1130485979371716622) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 140747554947094) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 10940022812) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025331) (lf 7822284264148849655836) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 140754334023716) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798732086115580952630) (lf 1044942872669356064) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7822230220957885309074) (lf 14362632278) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 1007711) (lf 140754334613612) (lf 1007711) (lf 1007711)) (node (lf 3514795) (lf 9002947946860493013028) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777241) (lf 12080021520) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197728433) (lf 9371954894725486215220) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892547) (lf 9002749776382260445198) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1071984266475061352) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 8265060162915189489688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 1130512368053829652) (lf 114912724082885) (lf 114912724082885)) (node (lf 1040495) (lf 1153022669743390742) (lf 1040495) (lf 1040495))) (node (node (lf 95667109314694) (lf 139648916504616) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 138004548419692) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001657) (lf 1071984262045827104) (lf 17249001657) (lf 17249001657))) (node (node (lf 12282175639) (lf 819738698689216528) (lf 12282175639) (lf 12282175639)) (node (lf 1564851) (lf 117659287601196) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1071933684510359564) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 1107982276497424422) (lf 3326229) (lf 3326229))) (node (node (lf 1351717) (lf 13422362640) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 96766955618324) (lf 7315693605) (lf 7315693605)) (node (lf 3260743) (lf 8707755016679445807160) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 117660831105040) (lf 11208351879) (lf 11208351879)) (node (lf 131404458762415) (lf 954848888546983964) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747527) (lf 1130531059885998102) (lf 7449747527) (lf 7449747527)) (node (lf 202317522370664) (lf 891802890870751264) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14161436819) (lf 1008905283517022260) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1008906378532012072) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 1130517868833275972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 8781397866791225835556) (lf 2089087) (lf 2089087))) (node (node (lf 31338296188949) (lf 963856087935844368) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953559197) (lf 7896107279136445759534) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 1062946278478807052) (lf 8523620447) (lf 8523620447)) (node (lf 3260709) (lf 1153052357631524902) (lf 3260709) (lf 3260709))) (node (node (lf 30239321546759) (lf 6420169582758764707864) (lf 30239321546759) (lf 30239321546759)) (node (lf 8412670172895966150788) (lf 7896161336625625464904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 7305658332095684329492) (lf 7986815079) (lf 7986815079)) (node (lf 3227993) (lf 8560226106682844512324) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 8707908152260916215888) (lf 1106053)) (node (lf 3154485291) (lf 94568200896536) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 139653010145376) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274537) (lf 9002947938064399990804) (lf 7047274537) (lf 7047274537))) (node (node (lf 909820592747806859) (lf 1144003925751349272) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12282388627) (lf 7822230220953321111580) (lf 12282388627) (lf 12282388627)) (node (lf 663569) (lf 17181925408) (lf 663569) (lf 663569)) (node (lf 16443547861) (lf 130853695766560) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657349) (lf 13423370312) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 7822203208151649861676) (lf 35737953443865) (lf 35737953443865)) (node (lf 5704851481) (lf 1130537660848177232) (lf 5704851481) (lf 5704851481)) (node (lf 3162371) (lf 8781532974780047196196) (lf 3162371) (lf 3162371))) (node (node (lf 120958896808084) (lf 1144008871808172048) (lf 120958896808084) (lf 120958896808084)) (node (lf 17114325167) (lf 7896107282434980642868) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652176) (lf 828740400520101902) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375413) (lf 1062958375522631750) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 8264961083723387158552) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 1130512367651176462) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 8781388851895389683734) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552966797) (lf 98966985670696) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447573) (lf 9371810766343270563868) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 1130512369261789222) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 140750642249760) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 7822284272944942678060) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 1130538762775740532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260685) (lf 9003074047650059616292) (lf 3260685) (lf 3260685))) (node (node (lf 35736342700049) (lf 954863182198259728) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231151800) (lf 105565330604086) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 882802293517877262) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 1108015262517346412) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 116558433779736) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 1130534358286712852) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 7674737329858134196246) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44532435656717) (lf 963877534184423468) (lf 44532435656717) (lf 44532435656717)) (node (lf 65424767508503) (lf 954857684640038952) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 138005219508342) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580601) (lf 1108015258624950304) (lf 16443580601) (lf 16443580601))) (node (node (lf 118209782161559) (lf 1008889885857349648) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 8264952088618760306734) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 6789140486433576091660) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 7305793449980110340134) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 13690830864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 9371864829330008408128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1044916484389994516) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 8707800052675719594040) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 1597456) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 6641602571436743295004) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449665551) (lf 1130538756467507222) (lf 7449665551) (lf 7449665551)) (node (lf 7986913395) (lf 1107975676205760544) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 864791188510081078) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 918844280247222312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1130537660042870852) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884496544365527102) (lf 936845490522816548) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330428900450345598996) (lf 94560953106448) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864795044384964764) (lf 8265096203806836424750) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 8707691942095406694412) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 936849889374634040) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120682653817520134) (lf 7379400274593406222360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 9371909869724328706120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 936845489449074708) (lf 7449927719) (lf 7449927719)) (node (lf 3359067) (lf 9076734940747651481668) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1153051260938453072) (lf 1597573)) (node (lf 15772000427) (lf 7822203197156533583896) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1130504670935449612) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 738672804677025814) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957921293) (lf 864780749122306076) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638464533) (lf 7084369465202851627036) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 1130511269615927332) (lf 5436448785) (lf 5436448785)) (node (lf 1103514964915290292) (lf 882806686598234144) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235077) (lf 13690830915) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511056563710483300376) (lf 7527082324569524437036) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1549285556453179416) (lf 1130533264412213352) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3260675) (lf 8707755005684329529380) (lf 3260675) (lf 3260675))) (node (node (lf 14966513807) (lf 954858784151683088) (lf 14966513807) (lf 14966513807)) (node (lf 1441187619047702584) (lf 112162266251316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 792723703900438542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 140750777352262) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3309943) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 7822284261949826400280) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1130534357884059662) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 1153012774138593302) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707914) (lf 112163272884264) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915996881045) (lf 8265060165114212745244) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1130537658029604902) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1107994367903711264) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238889312274) (lf 17046986878) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1007679) (lf 109962706092076) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 666609712812425228) (lf 2056413) (lf 2056413)) (node (lf 3408145) (lf 828759099599945766) (lf 3408145) (lf 3408145))) (node (node (lf 10625756950164750401552) (lf 1144014369366392848) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 7305793436785970806798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 140753998577782) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 98966985670672) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 123155503644696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 82471626735638) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 1153035863883120662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1225023081257508878) (lf 13087637548) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 93696104730989123407855654) (lf 900818886352863272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 1130517868027969592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753999134904) (lf 140753461166112) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14429642887) (lf 774704900767711248) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 7822239238048180518958) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 8781388846397831544844) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 8560181054193896308774) (lf 3440925) (lf 3440925))) (node (node (lf 125906229502117) (lf 1144030862041055248) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 9371900858127027437632) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 792723704303091732) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 9076861034940148318264) (lf 3408207) (lf 3408207)))) (node (node (node (lf 109961364422788) (lf 774708756306296856) (lf 109961364422788) (lf 109961364422788)) (node (lf 8781505959233624260750) (lf 7822194192156302082076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407054862) (lf 11812167712) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880275) (lf 936839987327189024) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 13087719478) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 954875276826345512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 1130531063107223622) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304358887615) (lf 1098975077108449316) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416393365) (lf 109955994943504) (lf 12416393365) (lf 12416393365)) (node (lf 8523358271) (lf 123156980039726) (lf 8523358271) (lf 8523358271)) (node (lf 1827031) (lf 8707745985290935238668) (lf 1827031) (lf 1827031)) (node (lf 3457321) (lf 1098979475960266808) (lf 3457321) (lf 3457321))) (node (node (lf 819750800901554310) (lf 9371648634557661675544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963880284776317062) (lf 116561923440716) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 1107982275289464852) (lf 16040927463) (lf 16040927463)) (node (lf 3539291) (lf 1153055658179723332) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 9076734941847163109446) (lf 90117)) (node (lf 31338833174565) (lf 10200875032) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 139651667968076) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 8560117993903508357140) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 900803493190197272) (lf 1006739467) (lf 1006739467)) (node (lf 12886352046) (lf 7527055294175667142684) (lf 12886352046) (lf 12886352046)) (node (lf 663629) (lf 138004279394336) (lf 663629) (lf 663629)) (node (lf 1675403390463279188) (lf 140748628738080) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 83418980840616371656237060) (lf 12886237248) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772813337) (lf 1144030862041055272) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839167561) (lf 140750776918086) (lf 5839167561) (lf 5839167561)) (node (lf 9445881521099197104318) (lf 7674674287159932289060) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85835946946058649289785356) (lf 139646432772112) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953575599) (lf 100067638165556) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 9002947933666353479692) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506477) (lf 1044942877501489220) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204363) (lf 3482023) (lf 9076897092324469669996) (lf 1204363)) (node (lf 59926403915789) (lf 7084360455804573614104) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 1130534357749841932) (lf 14027399365) (lf 14027399365)) (node (lf 15906726059) (lf 1071939182068498454) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 963877533110681628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 9371765730346996776988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027423944) (lf 1130534359360454692) (lf 14027423944) (lf 14027423944)) (node (lf 13798732086116386390102) (lf 140749836845088) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117110136283269) (lf 14228414548) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 1130534364192292972) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 8560226089090658467876) (lf 3350935) (lf 3350935))) (node (node (lf 122058542596238) (lf 864790088797028368) (lf 122058542596238) (lf 122058542596238)) (node (lf 141300197744825) (lf 9371900851529957670964) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 8560027918612425900046) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 1107999869354557520) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 7822320290746845429784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 138000521658388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909419) (lf 140749300744214) (lf 909419) (lf 909419))) (node (node (lf 9961448974183116652550) (lf 123156241842216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 138001998282822) (lf 7852433429) (lf 7852433429)) (node (lf 16577896681) (lf 1098992666072973344) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615582834835) (lf 774702701744422928) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 8265096202707324796972) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 828739301008474124) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 1062946280223637542) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 918844280247222288) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 675621310113693716) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 1153029269094957112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 109964249595920) (lf 1368199) (lf 1368199)) (node (lf 105015240155303) (lf 819740897712603164) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 1130511268676403222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 747687700647411744) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 900819985864507432) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 1130538758749208632) (lf 5839052823) (lf 5839052823)) (node (lf 2089211) (lf 7231871364596804927524) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 900805692213133328) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 8265006131814288850990) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 891809492638416908) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 8707800042780114944038) (lf 3244321) (lf 3244321))) (node (node (lf 8412526040113556504708) (lf 17046683664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 9371954901322555981888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 8781388850795878055956) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3195235) (lf 9076861042636729712710) (lf 548871)) (node (lf 1333096278779019300) (lf 7527046284777389129752) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 57729796874311) (lf 139652204838996) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 8560181044298291658772) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 10939990040) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 9371729701549977747484) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 135247849324571) (lf 5436416017) (lf 5436416017)) (node (lf 1675403389523623988) (lf 114361021104160) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 99516339626131) (lf 1144019866924638272) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 1144037459110920232) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839069209) (lf 1071971067906097179) (lf 5839069209) (lf 5839069209)) (node (lf 141304358772929) (lf 7305793448880598712356) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 103914386137229) (lf 918828887084204048) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 105565196386356) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 6051207674188580175886) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440943) (lf 140750643134532) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856010252) (lf 98966247473176) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 1130493675953225742) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 792723704437309462) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 7896071240443822080028) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 138000521805862) (lf 5839167571) (lf 5839167571)) (node (lf 17114783987) (lf 1071964470836232224) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230218758660702340) (lf 14362001475) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 100067101294636) (lf 12416622745) (lf 12416622745)) (node (lf 778267) (lf 1130537662861443182) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 9076734923155465437220) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732817) (lf 1144013269854748688) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197695665) (lf 139650057355316) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 9076536752677232869390) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 1099005864239333480) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 112160387203096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 1130517865612050452) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 7305793441184017317910) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143082831885) (lf 139651063988264) (lf 18143082831885) (lf 18143082831885)) (node (lf 31339772796967) (lf 9371954881531346681884) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 130853695873134) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577798329) (lf 1108013059601661984) (lf 16577798329) (lf 16577798329))) (node (node (lf 14429659287) (lf 864774695634010128) (lf 14429659287) (lf 14429659287)) (node (lf 1564843) (lf 123156845821996) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1107962482066194444) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 140749300875302) (lf 3162391) (lf 3162391))) (node (node (lf 29140078370853) (lf 954875276826345488) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 7822320312737077985344) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 828743699054985236) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 9002902921859335503928) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 123156241842192) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221903) (lf 1008892084880736284) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436399631) (lf 1130533258909286422) (lf 5436399631) (lf 5436399631)) (node (lf 202317522370640) (lf 936838887815544864) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 945853788350218387) (lf 12080930868) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968418967) (lf 1008911876090232872) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 1130531062973005892) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093884496544902529118) (lf 828759099465728036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214797333) (lf 1008892084880637968) (lf 2214797333) (lf 2214797333)) (node (lf 12685058221) (lf 112161863598126) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 1071953477733564428) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 1153055656166457382) (lf 3309861) (lf 3309861))) (node (node (lf 88858040197222780681601030) (lf 6641530511643681980440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 116561655005256) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 828759098391986196) (lf 7047274567) (lf 7047274567)) (node (lf 3277145) (lf 8707800059272789360708) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 8781713142954398154832) (lf 1138821)) (node (lf 7181033515) (lf 9371720692151699734552) (lf 7181033515) (lf 7181033515)) (node (lf 7047028805) (lf 1130484879725854732) (lf 7047028805) (lf 7047028805)) (node (lf 7047028777) (lf 1153035863748902932) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155085) (lf 89620666974236) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 8264952078723155656732) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1130494776941264932) (lf 5436448841) (lf 5436448841)) (node (lf 16443547829) (lf 134152230699040) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 1144024264971190339) (lf 99516339658901) (lf 99516339658901)) (node (lf 11511056563710617616408) (lf 95669054717996) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510157849) (lf 1130538760359821392) (lf 6510157849) (lf 6510157849)) (node (lf 3187075) (lf 1153029267752779812) (lf 3187075) (lf 3187075))) (node (node (lf 120958896808076) (lf 810743593928343568) (lf 120958896808076) (lf 120958896808076)) (node (lf 2089151) (lf 8265042163909842763828) (lf 2089151) (lf 2089151)) (node (lf 942181) (lf 1071934784021987342) (lf 942181) (lf 942181)) (node (lf 3391797) (lf 1071965574777389126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3211639) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 100065759117336) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 1130517865209397262) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 1153011674626949142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774704907278172292) (lf 100066497314856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973625493) (lf 7822320292945868685340) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1130517866820010022) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 936857579513495584) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832447000599) (lf 15033720928) (lf 47832447000599) (lf 47832447000599)) (node (lf 499755) (lf 105564659515436) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 140754334679156) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 9076861023945032040484) (lf 3162383) (lf 3162383))) (node (node (lf 53328528744465) (lf 963870381587218448) (lf 53328528744465) (lf 53328528744465)) (node (lf 1153027620231151792) (lf 9371810780636921724982) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990851) (lf 1071953477867782158) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 140753327489132) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543626759) (lf 89620398407696) (lf 1543626759) (lf 1543626759)) (node (lf 11142112669538808283150) (lf 8265105198911463276568) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724033677) (lf 1130537656821645332) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 8560181045397803286550) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1224996691971784716) (lf 1008900885470511148) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424633258023) (lf 11543085096) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 17181925552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248886969) (lf 140753326932000) (lf 17248886969) (lf 17248886969))) (node (node (lf 12282159251) (lf 10200743952) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 7305649320498383061004) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 8560172046994641551398) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478608) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 7896161332227578953792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1098959680723746836) (lf 16443580645) (lf 16443580645)) (node (lf 3457357) (lf 8781587028970692018232) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490135175) (lf 139646432993296) (lf 13490135175) (lf 13490135175)) (node (lf 7010555477762724118670) (lf 6715389547731715719196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054918) (lf 140754333909014) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577896691) (lf 140748494503968) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 900819985864613942) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 954873077803057192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1130538759554515012) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457101795695841518534718) (lf 1044931881579905060) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893333) (lf 98959536488464) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 116559910174766) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1153022669072302092) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 1044936280431722552) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952352403462) (lf 7526974227183351070744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 123158724870216) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 1044931880506163220) (lf 7986798663) (lf 7986798663)) (node (lf 3391835) (lf 8707908145663846449220) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1153052360450097232) (lf 1138823)) (node (lf 11745452171) (lf 7895990173451506008088) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 1130512367516958732) (lf 13490512069) (lf 13490512069)) (node (lf 128108541542600) (lf 828744798566613014) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143965709) (lf 918820090991370268) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 7527091322972686172188) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 1130512369127571492) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 936849882931986464) (lf 2023543) (lf 2023543))) (node (node (lf 117110136316053) (lf 13691805772) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288719541) (lf 7822230229749414133804) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054145536024) (lf 1130534363923857512) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3285391) (lf 8781541981979301953572) (lf 3285391) (lf 3285391))) (node (node (lf 12751913102) (lf 1008901980485435408) (lf 12751913102) (lf 12751913102)) (node (lf 11806208975238779568160) (lf 9371864822732938641460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 6789140487533087719438) (lf 1892581) (lf 1892581)) (node (lf 3473719) (lf 1044949474571255888) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3342711) (lf 4630814725) (lf 4630814725)) (node (lf 130304812916909) (lf 7896071238244798824472) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162629) (lf 140754333843470) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833036972) (lf 828759098526203926) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 918828892453707908) (lf 116559171977256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322458773) (lf 112160655638556) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433491) (lf 1130538757541249062) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 140750776483872) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546404981246148614) (lf 17046683715) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 8707529812508821061644) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 882802295128490022) (lf 3457297) (lf 3457297))) (node (node (lf 10625756967207516176400) (lf 918839882200645648) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8560172033800502018062) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7305793459875714990136) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764917767) (lf 100066497314832) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 9371954879332323426328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886822541) (lf 1130493676490096662) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663150) (lf 1153049058022850582) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1225023081257508876) (lf 864786796906020910) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 93696104730989123407855638) (lf 918833285130780712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 1130531062167699512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135256306679992) (lf 1108019656671526944) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14429905047) (lf 783712100156669968) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 8264961095818015064110) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 792724803277864972) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 8781541983078813581350) (lf 3473693) (lf 3473693))) (node (node (lf 125905692565637) (lf 1008923970718318608) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 8265105220901695832128) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 6789140490831622602772) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 1153051259327840312) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13422870660) (lf 783715955561054232) (lf 13422870660) (lf 13422870660)) (node (lf 106114751783085) (lf 94568469331996) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407022094) (lf 138001057775648) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880243) (lf 1044926379994693664) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 954868679756505152) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1008918473160097832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1130533262130511942) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310388959) (lf 1107982276363206692) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101165338640532) (lf 112155286634512) (lf 101165338640532) (lf 101165338640532)) (node (lf 4228309039) (lf 9371954891426951331886) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 8560181039900245147660) (lf 2089183) (lf 2089183)) (node (lf 3375405) (lf 1107986675215024184) (lf 3375405) (lf 3375405))) (node (node (lf 1035927981531652258) (lf 774702701744554008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035937878814244998) (lf 9371900864724097204300) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 140749300727828) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 8560226107782356140102) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 8707908146763358076998) (lf 155653)) (node (lf 57727112241189) (lf 6641602569237720039448) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528773) (lf 117661971955796) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 1153022669609173012) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 963859940656201752) (lf 2885804043) (lf 2885804043)) (node (lf 12886352044) (lf 7822203199355556839452) (lf 12886352044) (lf 12886352044)) (node (lf 5436448785) (lf 138004547862560) (lf 5436448785) (lf 5436448785)) (node (lf 1675403390463279156) (lf 101166881374240) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558569) (lf 14362001448) (lf 35737953558569) (lf 35737953558569)) (node (lf 5839167513) (lf 140754334302278) (lf 5839167513) (lf 5839167513)) (node (lf 9408965512754617893054) (lf 8781478931584518651940) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85837127663781805736280084) (lf 810742494416699408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 7527136372163099492404) (lf 1581247) (lf 1581247)) (node (lf 141302345474257) (lf 8707908114877520871436) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522861) (lf 1062957276011003972) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 11068316684945203691532) (lf 7379508360984463310872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638012101) (lf 1130537656284774412) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 1098960780235374614) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 1008895937198424092) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740197) (lf 7379562406379015110684) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034097868) (lf 1130537657895387172) (lf 15034097868) (lf 15034097868)) (node (lf 13798732086116386258998) (lf 891820483057057824) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6641530511650192507012) (lf 14227767363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639129) (lf 7527091331768779194412) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 1130537662727225452) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 8707800041680603316260) (lf 3449251) (lf 3449251))) (node (node (lf 18143888220177) (lf 954862082686615568) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197744817) (lf 117659824472116) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 8707601871202370748430) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 140751448440912) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 109961363914776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 1130504671472320532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960495) (lf 7305739397988488773654) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 1335336) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 9371900838335818137628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 138002669371472) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896633) (lf 1107999865461932064) (lf 16577896633) (lf 16577896633))) (node (node (lf 118207768879251) (lf 783709901133381648) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 116559775957036) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 936825693675978764) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 1071953479478394918) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 963880277192015888) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 123157516910646) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1153003977911222292) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 7674737348549831868472) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 116553870237712) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 864776894657396764) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1130512368188047382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 96768029392928) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013723795) (lf 954862087988478004) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 918834384642424872) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667543) (lf 140754334187576) (lf 7986667543) (lf 7986667543)) (node (lf 2056435) (lf 7305658340891777351716) (lf 2056435) (lf 2056435))) (node (node (lf 2214797335) (lf 918820090991050768) (lf 2214797335) (lf 2214797335)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 936845488912203788) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 8781587019075087368230) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 702645107438092312) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 139650862661696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 792724803814735892) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 9002902928456405270596) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 9076870049835984470086) (lf 155659)) (node (lf 1333122668064743462) (lf 7822194189957278826520) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7047028807) (lf 123159664394326) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 8560226080294565445652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 10201096216) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 7084360458003596869660) (lf 12148170899) (lf 12148170899)) (node (lf 794705) (lf 135248185573408) (lf 794705) (lf 794705)) (node (lf 16443662549) (lf 127555160834080) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670547) (lf 918844288233209928) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542169) (lf 17046683688) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510256201) (lf 1071971068778758224) (lf 6510256201) (lf 6510256201)) (node (lf 17248821441) (lf 7674728330355460833316) (lf 17248821441) (lf 17248821441))) (node (node (lf 103364630315148) (lf 954857684640038928) (lf 103364630315148) (lf 103364630315148)) (node (lf 17114325175) (lf 9371810779537410097204) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 738668406630514702) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457327) (lf 936857585956028486) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 9371756720948718764056) (lf 97318390292645) (lf 97318390292645)) (node (lf 630859) (lf 1130504671069667342) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 7305649325995941199894) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 8265006121918684200988) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 1130504672680280102) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 1098986069003108384) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 9371765739143089799212) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 1130538762373087342) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 1153035864822644772) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777233) (lf 864791188308672528) (lf 53328528777233) (lf 53328528777233)) (node (lf 869299194305118384) (lf 7527136373262611120182) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 1153011674090078222) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 140753059053672) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1130531059751780372) (lf 130305886871749) (lf 130305886871749)) (node (lf 909359) (lf 8560172038198548529174) (lf 909359) (lf 909359))) (node (node (lf 44531361898509) (lf 864785697394393132) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772698647) (lf 139648446742556) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 138004682637422) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985321) (lf 140753058463776) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615582834823) (lf 918817891967762448) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056383) (lf 9371954890327439704108) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 140746883858444) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 7305739406784581795878) (lf 3227927) (lf 3227927))) (node (node (lf 29139809902597) (lf 963882476215304208) (lf 29139809902597) (lf 29139809902597)) (node (lf 97926681115943860034904130) (lf 109964048269376) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 882786895388737556) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 1153030368606601272) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 1335312) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 10469310492) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 1130534358420930582) (lf 7449747471) (lf 7449747471)) (node (lf 202317522337872) (lf 1044925280483049504) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 12885426216) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1130533261996294212) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529086) (lf 882802294994272292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410069) (lf 10469212176) (lf 3825410069) (lf 3825410069)) (node (lf 12685058205) (lf 9371864819434403758126) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 7231952416195958210572) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 882806693846089784) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120685952419553314) (lf 6715317487938654404632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5839069255) (lf 8265105225299742343240) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 882802293920530452) (lf 7047274535) (lf 7047274535)) (node (lf 3293529) (lf 8781587035567761784900) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 9003074071839315427408) (lf 1204357)) (node (lf 11745468587) (lf 6715398552731947221016) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 1130493675819008012) (lf 7047094345) (lf 7047094345)) (node (lf 13282128667113555558440) (lf 9076861015148939018260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944059559947) (lf 774708756574732316) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929043885775664726162) (lf 98966515908636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 138000521789476) (lf 6510223437) (lf 6510223437)) (node (lf 16443416757) (lf 135251742343200) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525703317) (lf 954875276826345539) (lf 117108525703317) (lf 117108525703317)) (node (lf 11511025036863824265240) (lf 9371729710346070769708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549291054145634376) (lf 140751447654427) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3195139) (lf 7674737337554715590692) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651824268) (lf 864786790262095888) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581121) (lf 109963242962996) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1107963581577822222) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 1098987172541661254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 7379562404179991855128) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 1130531059349127182) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233612) (lf 792724803948953622) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 918820095354028164) (lf 107214597963816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 1044943972181000224) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256632912558071889926) (lf 15033172035) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 516139) (lf 9371810775139363586092) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 140754334695542) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 9076870031144286797860) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 1008906378532012048) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231119024) (lf 7896107283534492270646) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990819) (lf 7305739393590442262542) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 140753461706862) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 89620666875920) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 117657945423896) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510062301325) (lf 1130538756333289492) (lf 121510062301325) (lf 121510062301325)) (node (lf 139654017663206) (lf 1153030366324899862) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1225023080250851340) (lf 11544059948) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 1008901980485435432) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 1130511270958104632) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753999134952) (lf 1099009158747635744) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14429642899) (lf 1143997876691730448) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065187498) (lf 7084369475098456277038) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241755165) (lf 7674584201973245181964) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 1153029267886997542) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044026257412) (lf 1008922871206674448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 8265096213702441074752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1107966880112705556) (lf 15638241477) (lf 15638241477)) (node (lf 3539277) (lf 9076734934150581715000) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13490135173) (lf 734172511369134104) (lf 13490135173) (lf 13490135173)) (node (lf 8781505959783715651750) (lf 7084324429206577840156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322848423588385046542) (lf 137999715434528) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662547) (lf 96768163627040) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 963877534855512118) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 963880277192015912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953199) (lf 1062946280089419812) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101715094462613) (lf 100059182333968) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 9371900848231422787630) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 7305793435686459179020) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 1062950678941237304) (lf 3309863) (lf 3309863))) (node (node (lf 100617059360903) (lf 8264843990133075312664) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 139651399532616) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 1071953478270435348) (lf 7986798631) (lf 7986798631)) (node (lf 3473755) (lf 9076861041537218084932) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1153055658985029712) (lf 1204359)) (node (lf 15772016811) (lf 8264925054926368129048) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 1130517865075179532) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 891795194289324054) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 954852741669879836) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 7822239228152575868956) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436416017) (lf 1130517866685792292) (lf 5436416017) (lf 5436416017)) (node (lf 65428660084791) (lf 1044936275599491104) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99516339626117) (lf 1144026468625399884) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107974297) (lf 8264952087519248678956) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054011318296) (lf 1130537662458789992) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3293443) (lf 9002902910864219226148) (lf 3293443) (lf 3293443))) (node (node (lf 14899396750) (lf 11677319184) (lf 14899396750) (lf 14899396750)) (node (lf 1441187619047702560) (lf 7896161325630509187124) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925349) (lf 7231862345302922264590) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 1062963873080770640) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 8265006119719660945432) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 137998641659924) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 891809493309505558) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171471) (lf 116561319460904) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 9371864809538799108124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933397) (lf 140754334040102) (lf 5704933397) (lf 5704933397)) (node (lf 140204310192311) (lf 1044949469739221024) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044238889312262) (lf 17047249022) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 352283) (lf 112161729380396) (lf 352283) (lf 352283)) (node (lf 1827019) (lf 792716007184711692) (lf 1827019) (lf 1827019)) (node (lf 3490065) (lf 891809494383247398) (lf 3490065) (lf 3490065))) (node (node (lf 303139) (lf 1008911876090232848) (lf 303139) (lf 303139)) (node (lf 614467) (lf 112162400469046) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 8560181040999756775438) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 7674728341350577111096) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 105564055535632) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510375) (lf 139648178307096) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 1130494776001740822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017630382) (lf 9076861016248450646038) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 954862082686615592) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653250196) (lf 1130533261190987832) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753999036600) (lf 140753863868448) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 7896026202252887867526) (lf 810733698323546128) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 100067235512366) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 7305658327697637818380) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 9002902911963730853926) (lf 3490077) (lf 3490077))) (node (node (lf 810742502000967812) (lf 14362001424) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 117660629778496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 7305649324896429572116) (lf 15906676901) (lf 15906676901)) (node (lf 3490127) (lf 1153052358839484472) (lf 3490127) (lf 3490127)))) (node (node (node (lf 109961364422788) (lf 810737553325326360) (lf 109961364422788) (lf 109961364422788)) (node (lf 105564995961004) (lf 9371720694350722990108) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879004368910) (lf 138001863180320) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16309182643) (lf 1071947978161569824) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980732527781374738436) (lf 963875884313002048) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 13690830888) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 1130534361642156102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310388927) (lf 140749300858916) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 237595) (lf 116553870016528) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 139649654702126) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 8560226075896518934540) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 140749837828152) (lf 3391789) (lf 3391789))) (node (node (lf 1035923583015338118) (lf 864774695634141208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 8265105227498765598796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 7231952420594004721684) (lf 15638257863) (lf 15638257863)) (node (lf 3375457) (lf 8707800060372300988486) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 8781695123058330501190) (lf 90119)) (node (lf 57728185999399) (lf 6715389545532692463640) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 9371909876321398472788) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 7305793440084505690132) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 138004682096672) (lf 6510223433) (lf 6510223433)) (node (lf 1675403390463148084) (lf 107763951239200) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 1144031961552699432) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272585) (lf 1130531063778312272) (lf 6510272585) (lf 6510272585)) (node (lf 17249067233) (lf 9002839860469435924516) (lf 17249067233) (lf 17249067233))) (node (node (lf 85837127663781805736280076) (lf 864785690750451728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114341567) (lf 7822284277342989189172) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 9076861010750892507148) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359023) (lf 1071964475265761348) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 7527082313574408159256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638077641) (lf 140754333827084) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 1107967979624333334) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093899) (lf 1008913529384468508) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740181) (lf 7527136358968959959068) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097864) (lf 1130538757407031332) (lf 15034097864) (lf 15034097864)) (node (lf 13798700558169410289718) (lf 936856480001851424) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288703129) (lf 7822239236948668891180) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 1130538762238869612) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 8781587017975575740452) (lf 3482023) (lf 3482023))) (node (node (lf 35736342732825) (lf 1008905279020367888) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197728441) (lf 123157382692916) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 8781388847497343172622) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 1062977067220303976) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 7822338305145354944536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1130511268542185492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909415) (lf 8781478923887937257494) (lf 909415) (lf 909415))) (node (node (lf 11745222791) (lf 1597480) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 117658213859356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 138004279984232) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249001705) (lf 140751447654432) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268893319) (lf 810731499300257808) (lf 10268893319) (lf 10268893319)) (node (lf 2056381) (lf 9371900847131911159852) (lf 2056381) (lf 2056381)) (node (lf 1126021967398977738) (lf 1062926485121400844) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3293461) (lf 1098975077242667046) (lf 3293461) (lf 3293461))) (node (node (lf 1466531) (lf 1008916274136809488) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 9371954895824997842998) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 747678904554356756) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 8560181064089500958776) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 116561319460880) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221927) (lf 918820090991149084) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 1130517865746268182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315726417) (lf 828752495148040224) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161207443) (lf 963877534721294388) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 963870381587218472) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1130512371275055172) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427))) (node (node (lf 3825410071) (lf 954848888546885648) (lf 3825410071) (lf 3825410071)) (node (lf 12953559213) (lf 9371810776238875213870) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1044931879969292300) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 9076861025044543668262) (lf 3195173) (lf 3195173))) (node (node (lf 30239724216359) (lf 6346382606463792283672) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 112163608428616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 6789149498030877360148) (lf 7449944167) (lf 7449944167)) (node (lf 3211609) (lf 1153030369411907652) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 1153055658313941062) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 139652339056726) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 8781587009179482718228) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 13087473688) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 7379508363183486566428) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 138005219033120) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 129754184122400) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283283) (lf 13422362691) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638497305) (lf 6715398563727063498796) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510256153) (lf 1130534362313244752) (lf 6510256153) (lf 6510256153)) (node (lf 141304291655872) (lf 8560172045895129923620) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 120956816359564) (lf 11543085072) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564847) (lf 7822320306140008218676) (lf 1564847) (lf 1564847)) (node (lf 140752589668560) (lf 747675606019473422) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522863) (lf 1044943977013116998) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 7822239225953552613400) (lf 97318390292621) (lf 97318390292621)) (node (lf 876619) (lf 1130511268139532302) (lf 876619) (lf 876619)) (node (lf 13429720636300764741676) (lf 7674584207470803320854) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835717) (lf 94568939094056) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447589) (lf 105563585773596) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 1130511269750145062) (lf 16309199059) (lf 16309199059)) (node (lf 16577880247) (lf 1107993268392067104) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822230220957885309060) (lf 1144031966183538774) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864792845495992472) (lf 7527136367765052981292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 614427) (lf 140754334629998) (lf 614427) (lf 614427)) (node (lf 3244301) (lf 8781695104366632828964) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 918834384642424848) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545776) (lf 8265006136212335362102) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925315) (lf 7305658328797149446158) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 1071986465498316908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 8265096191712208519192) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1130533258775068692) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 1153029266813255702) (lf 8523735087) (lf 8523735087))) (node (node (lf 44532435656719) (lf 900827139401121836) (lf 44532435656719) (lf 44532435656719)) (node (lf 65424767508519) (lf 918828887084204072) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206549) (lf 138005085290612) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248985273) (lf 1071986461069115424) (lf 17248985273) (lf 17248985273))) (node (node (lf 118207768879239) (lf 954846689523597328) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466539) (lf 139649520484396) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 792723703766220812) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 7674674288259443916838) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414894044227608610) (lf 1008918473160097808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926090784102505085681668) (lf 112163071557696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 936830091722489876) (lf 6778560549) (lf 6778560549)) (node (lf 3375437) (lf 8560226100085774745656) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355901063) (lf 548880) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 1144000075715117084) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449698375) (lf 1130537656955863062) (lf 7449698375) (lf 7449698375)) (node (lf 1990771) (lf 1071946878649925664) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 864791194952532022) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 1144019866924613672) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1130534361507938372) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093884496544902398014) (lf 891809494249029668) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825475609) (lf 1144000075715018768) (lf 3825475609) (lf 3825475609)) (node (lf 12684992669) (lf 7896161322331974303790) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 7305739392490930634764) (lf 1040479) (lf 1040479)) (node (lf 3162407) (lf 891813893100847160) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 7084252369413516525592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839052807) (lf 117661166649416) (lf 5839052807) (lf 5839052807)) (node (lf 7449927751) (lf 891809493175287828) (lf 7449927751) (lf 7449927751)) (node (lf 3342681) (lf 9002947964452679057476) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 9076861048134287851600) (lf 1335429)) (node (lf 11611234443) (lf 7084333434206809341976) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 1130494775330652172) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1153051256911921172) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217674763) (lf 810737553593761820) (lf 42334217674763) (lf 42334217674763)) (node (lf 1482805) (lf 9371756723147742019612) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1130504672546062372) (lf 53331750395921) (lf 53331750395921)) (node (lf 134705544077493) (lf 17181311008) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516071190661) (lf 13691543628) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511056563710617518104) (lf 7084360466799689891884) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1549291054145634328) (lf 140754334384208) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847))) (node (node (lf 12819030159) (lf 918829986595848208) (lf 12819030159) (lf 12819030159)) (node (lf 11806208975238779568160) (lf 7822338320538517733428) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 6125057700878335901710) (lf 942187) (lf 942187)) (node (lf 3359031) (lf 1107994371796418630) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3277175) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 7527136356769936703512) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053954476615417994) (lf 1130533258372415502) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307833233580) (lf 7305658333195195957270) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 918828891447050372) (lf 109962102112296) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 7822338307344378200092) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 1130534359494672422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781975) (lf 1071965570347876384) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777027746147745798) (lf 15033983072) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516123) (lf 7527172396562072010796) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 6051171644292049518604) (lf 1810635) (lf 1810635)) (node (lf 3375377) (lf 1153055656032239652) (lf 3375377) (lf 3375377))) (node (node (lf 53330676293649) (lf 12214255632) (lf 53330676293649) (lf 53330676293649)) (node (lf 1153027620096901296) (lf 8265042165009354391606) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1597603) (lf 8781478919489890746382) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 140753864360052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 10939072528) (lf 4764852231) (lf 4764852231)) (node (lf 11142328842320922066958) (lf 9371909843336049639448) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306960629957) (lf 140754333892628) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 9076734915458884042774) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10035389081661512728588) (lf 11543273516) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93694038668630720082395158) (lf 819754091852234792) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 1130512370469748792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153056760913526968) (lf 1108016358136594464) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12282159239) (lf 85764591550480) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 7527091332868290822190) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 8707601870102859120652) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 7674737338654227218470) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499013) (lf 14227767312) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 140747420729364) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 1153035866164822072) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10201645188) (lf 89620398538776) (lf 10201645188) (lf 10201645188)) (node (lf 8781505959783715651726) (lf 7527046286976412385308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182422974478) (lf 137999849668640) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443662515) (lf 828753594659684384) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 12215148598) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 13422362664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 1130517868967493702) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358887647) (lf 1071953479344177188) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12416393367) (lf 105557411561488) (lf 12416393367) (lf 12416393367)) (node (lf 4362592303) (lf 117659421818926) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 8560172032700990390284) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 1071957878195994680) (lf 3326247) (lf 3326247))) (node (node (lf 127005875364007) (lf 85772107743256) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 8265096220299510841420) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 1098975076034707476) (lf 6912794663) (lf 6912794663)) (node (lf 3490139) (lf 9076870048736472842308) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 9076861061328427384936) (lf 1335431)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 1130531059214909452) (lf 14027399367) (lf 14027399367)) (node (lf 7315742763) (lf 936831191234117654) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217805837) (lf 954848888547205148) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 8264961085922410414108) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 1130531060825522212) (lf 6510223377) (lf 6510223377)) (node (lf 69826975031351) (lf 1071957873766367264) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525670533) (lf 963886874261880899) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 98967589650476) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 1130538761970434152) (lf 778333) (lf 778333)) (node (lf 3318163) (lf 9076689887159191650340) (lf 3318163) (lf 3318163))) (node (node (lf 14899724438) (lf 1144009971319816208) (lf 14899724438) (lf 14899724438)) (node (lf 1441187619047669792) (lf 8265096207105371308084) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990885) (lf 7305649321597894688782) (lf 1990885) (lf 1990885)) (node (lf 3211577) (lf 1071971072335528016) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 105563317338136) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130493676355878932) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307430383788) (lf 936845489583292438) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1140973575) (lf 117658683621416) (lf 1140973575) (lf 1140973575)) (node (lf 9002857885867424759972) (lf 7896161312436369653788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 138001058758712) (lf 7852433477) (lf 7852433477)) (node (lf 9372058511608756486326) (lf 1062963868517138464) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10256777044238822162438) (lf 702645106632753168) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558540946620442) (lf 9371864818334892130348) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 738667307118886924) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 936845490657034278) (lf 3522833) (lf 3522833))) (node (node (lf 319523) (lf 12885426192) (lf 319523) (lf 319523)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 8707800029585975410702) (lf 7852597349) (lf 7852597349)) (node (lf 3260741) (lf 8560172056890246201400) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 105557613084688) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 774704900767809564) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 138000521674774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 1153055655092715542) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 13087653934) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1008905279020367912) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1130534360702631992) (lf 1761367) (lf 1761367)) (node (lf 140753864818872) (lf 140753998102560) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1253401) (lf 819740897712504848) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 9371765740242601426990) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 828759097855115276) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 1153030367398641702) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 15033171984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 9371909865326282195008) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 7674584206371291693076) (lf 16443547845) (lf 16443547845)) (node (lf 3539279) (lf 1153055657374416952) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13423018118) (lf 819744752580083736) (lf 13423018118) (lf 13423018118)) (node (lf 11879694508) (lf 6715398554930970476572) (lf 11879694508) (lf 11879694508)) (node (lf 1712209) (lf 138001997414432) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 1098969576328445984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371656237074) (lf 1008911880586788928) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558581) (lf 963886874261880872) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 1130537660177088582) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106334) (lf 7231952429390097743908) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286173) (lf 123151745089552) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 7822239241346715402292) (lf 8523341871) (lf 8523341871)) (node (lf 6510223393) (lf 8707800028486463782924) (lf 6510223393) (lf 6510223393)) (node (lf 3440941) (lf 891820490170613828) (lf 3440941) (lf 3440941))) (node (node (lf 1035927981061849222) (lf 918817891967893528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 117661435084876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 7305739396888977145876) (lf 15638257831) (lf 15638257831)) (node (lf 3408225) (lf 8781587036667273412678) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p32996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c4208832a35700f403b801b016d46a60e0804703b9386e70d8dcb02ce370a70dc16d02c6386a8d3c0e1024935966b38d650cca35aa8d2c5570b1118fe01180a720a918ee31f859d0c751e0641187808f0b1edc3c251a3834a2b228c2c1b3230946862f58614a33f3cb43608f28a33b1b04796519b842209628ccc5e303c5465e1118b1a899313242a35195810e02ca8c9c341232315d40d0518f8ab2458a8c6c09d1afd462e2ad9162a3130e2417851878bb6116c31f504f84b21b848275185835a27da0e8c1bd0066088c0e85183810e03228c0c087016d45fe3248fb4a2fb06840708087005945ee83983550cf60a528bcc53f06a945de7ce8f9f0cc23e6a832d0650a8d459e2999166a2d304348b442018c1208028bac70d0b1d445e1c19116a2e7032410b8087049116461e08590a2e30e141d645918aae15641f4458f8b2214cc2c747a790a20cfc3db87a6a2df15e427b516d85b645ae4258799907a1e628b4c55f0321459e06481a0a2cb06cc0d88be0a037406c0db81b3035a27ba8b1c5750b11458604380b4a2bf12bc33f515d8f8e20ae420882aa2b7071410b802ca2b30b3c0f8515787060eb28aac01f0b71454e1dd805d07e145463b4882d903620b28a7c28b06a945360e186050b711bde37b865aa29719744075149842a09ca8a3cce10532314a8a2c04307cd450e2dc86e50cf2151a8a0c1bd2132075289fc377073144f61dc83d0a27720fc3e251399cca3a341028e74a26f06f40e8513580c201e2899c18112ad19d63728674a2630ee42e0841107a144be0b584c1149d19d633a8546a25b0a642e1803703a544ae2e084130c2944a618a876f107e1e72893c0e1024d44960cf8393071e196a891c14b0af2068a05dc57b07261c0a05cc0b9002602ea828c38b20a144862ae83d708bd447e1c386e30d561c24380511d8b02446e1ce9119900620143d951158ae6445288bc21504f609da88ac6e30e16444e1c38702a037406c4fa81ab1479406e0d281b1155904be324901a825304a400a812e876f0034002843d01410ed60e080410bc20ad40f04081876e0d041da407f8102004403f471780c201fa38ac00f0e2e1c5221bc625086d4446045844b016d4436037910ca21f160437890d5a0861ff283cc27b20f11d4e41e87528017002c00090d4a21b0f0c27a860707fd442e1c88704a213070c17181fe9b27170c0e847478e8e363c1358e7c8e8f099c1328d928e3f1c7c3a344cb898e132c2a35107838617fc0fe51058d4e164c30a51038d2a1b6a3cfc7670f3d440641f880e8e371c6c3f58518a1d7002400090eb062943fe070815ca1fb0d6c81d47058dc61c1287dc81b0f4143e611b8638a1ef105c86550f58a3643ce2be84a4a1e30f040e0804f005943be22884a4a1db12b42a350eb82021d0c3cf441988321db2874c5db08ae0fa2871d0e30c294246004800121211d0e4208742a1cf1c7c41750e59872151a871c767102143862f1804f07c9437e3fd87c0a12304048488518a1bb1f9c3b3c8410ecd436e20e876d8bfa432a391c7230ed943663f780fd0e931c8c3a450d7812200b2131c26304ba0d5286ac51921260f4a869c81321a3206c3f550cf8a8e0d1c0ca50cd87860fe2865c3c307f54326301860b04e9430e1e190c2a09b15a4370864908f61bc43edd04d0fb5431e3108654a18b1b8c10086050c121c12861c60b07f5430630481fea17f070c1004f938cc23e4a85ec4a10b1142ee2ad9034a1730dbc1d050b7823e043401650b58212046401643a18abe0e82859c55d09a942c61e183fea15f0f0c30583fea15b1564250845ea1571c1c3848be0a15312b426d50a78f7a1cbe41a872e8faf211c3eb50a58f7e1d1640d8744903320d440c50a38ab2117a848d0910e85428642087baa13f182c0ff47e38eae1ffa393c7270fb51df6421877c8e4b1c943f1509d8ac2426e1b48192a1331f043fd876aa12f0d9c83850958a32424e3dd909190821f9a81bc561206d40f62cc903d0f71423e3dd884110214236841908b8c4218da83ed07d0cd542263008654908b0a8c3c8c845108e1e42843c21504e942162d385ad0ca9420e2cd859d0ca9420632486eb20ff19b483ec845108e207283dc12307c21372410c72710411bae370856f0c921baa83cc367075941de193903ea0eb02b40c95073838a071c1aa5071842a091a837c0bd034140ee3708649207541b62198546a0a70dd4829506b8f5a1d5e42187568e7b1ecc06b87298e521cf2834c35b1671419e06381a0a0cb039c0cf479390861e4a831c3c5078e151a830c0af03ae092282fc28b20bb08541b58354a083147c820505b86da41660898190a0af0dac1418246a0ab064c0c7836d0255414e14482daa0a305240cf48098bbe0f9a32ec83f0edd196e32d85a50cb91ed642883990e571cac3da478f8e561e3a389c71310121662827d0490de14136411884ca0970964824c84d0f1b208c3c64787908e1e1a823c0e10059411625684d6a087211c42250418a4211e281fc365075940f641f8808a0770de42b786f1073a40e642288470f5540de058903586de064a819c37706ba05f41ce80990f66061c3aec7290eb940c60be8099030e40be06b902d8eae210c39c502b891a40a62b38580874304540c8439f87420cc41cf502782fa153c1ae81af030940961838375073d) (ReplayFast.packedGroup 6 0x3c0c79582d102791fae3f58f231e2a10342f583bb1e52467c71784e307e21f2440d874f027a4754796519f82c2467601f918780c201da860c53509ed3ca63f58f231e2a10342f583bb1e06081c7948e2f09c6483c8fc4f299e063c54791840d0fd6081c0b0803f0bd601840708ef10f8a20fc407912b2476473c7868f291e4a0f048c384d121d2415489347c5837e0eec3b787c503e20fc4164883989be05723f5cee700c613740b043d1806a02741e8466f830202820b0cf1502c2377c3378f2b0f431b24796466f8cde3c8a37ec15d00460322337c40d09c247743e2883f0fca1464261924288b715dc88541619e2a05847738e6b1e463c0c103840d1bbe19bc79482c324760a74261881310361e843f5845b12e519be791840d040e476c8ce8f2a88b70c640db851c82c33c547918f03081a377c2f583bb0386018c0b08e2f01be138c8de83f11e561f24304926082c3018c0e18f1502c23c8c2068ddf0bd632748608ef11e5613848ee87cb0f8a1fec41f88390fca146425c84c309823cb47948f0d0bbe0f0402183e90dfa0b2417682e902861a9c016866f08b60a0c13f83a922b60d5222dc4330782070c0fb826704ba09942dc809108b618a237ecef100c6070c8f08f1482c33c0c6ef8f230bd6496477382070dfa38bc27181608dfb3c8c2068f0324b23b9c10391db1e561bf441f880f2476467a37ec061037e3c8c2f583bb0ede1f140f881ef07e20b2412684df02ba008c37e80c91b411bf605e84711e4e1bf432f525f8c0218842dc52599e4610346ef85eb0776070c03192591e56182492f8e2f09c60fc43e4926190361d3c91b82c903fd497e6ef92591e56497603190c0a4b700e4895908f237d4966791840d09c247743e2883f0fca14642608f0d0086495e0318076a21f15a48875255840e45648a5d14b0c29494e03b925180260322860c1c305de43028dec3bb23791c5638a87c6a49f04f49278750a43b487409d524f8f52192441d86a4a49b0b2409e463f8ac218fa172c1c305c946fe1dc85c1237d492e8358396a4830eec92050eb993a12e4875829d09963ca2924c6750a8e039c25b5187847a461a923c2652305133603890ae8993133426443d387720f4a922c1bf03e147e60df85ed23f147de31191f6a3c347840fc420180da070c1778200a3c3099413391e0a20b17b40df81f10eee1ea440b883b2209490e79486cf1e59490627183f0a47f022c2a3523d80d642c291dc5bf23410b9630482e4a473188431a523781be058c09d44f182f2489a275c4f109d548d61e1806f09ea0ff2919c05902c147662ae84d6a39717f49184f23a3963c8c2fe91d9080248c61e1806507f548be2fc861aa3973c54917805f1b423c8c8e58f1523b2100479184051e1a175430d522f9e2a476420084051e1a48b6021807aa39717e48e551e58b9613143444733907e1cca3d1c8470f460cfa8ecd1d900ca479290dc0df02c6130401c8100a3cb3c8c8ec91e51e2a0eec0288f0300c2018c7178ee7059a17dc0b3921aa45716b432c51bd89ce0b448de5229870a066a913c03f00f1476679191d9244b0f0c2fe842107f5488e0e1909ea4431aec17b51ff82e601f28eccf2323ca476226ec03f00ed136626c853509b947b626080390a321f9c3f688410ff61eec41c83d30b261a9a8ecd1d91e29476e02e91fea3b33c0c8ec8ee723b617dc02e84e1059e47b48ee51d9838617fc0fe91d91de147b63e587fb10721a9c33891eca43f037c260813b0a3248763a887a90fdd486e27183f10f92206c3a7813ca4331aec27e52179bbe48560b58e6aa427059473540fd806a037c260818101f91bf637e86fb034148461e083e6a41f47441f8520d8abe063a905c59d0cb148262a0853d09ed481e1b4818ca40b0e0417883430759480e01c84c101be0f4c09d92018f721d2e41f874aa3f30b340f84049878201248fc42b185620a9c1aa51ffa3ba47448acc1bf22b147a616782cd23d23caa81ec7bb098221043f3851c8c3b187481e51fd84ca441a8fdc24d019147468e887caa3f3116c1f244eb89d6151a8fbc25f0462023410f51f58d5616e28f9c4df07fd47c60e181fea1cf439c3e051ef8d760ffa8f6cf290d9a3cb28acc5f522b10b9617281fea3d7188432c50ff82ea43fa8f4c4f51c5d479e37a865aa3cb1b4c79651e3843a0d52354c18b02591a9635485950d4947668ec826523c33c9c2388da0a3bf06fc2fb81f0a21317fc88451dba3b63caa8eec3bb0be613841f851db8d8e3cb28ecc267220d475e1c9857b033d475616a86c91e5544a689491b6a3a717b416691b72296473a11cc239045e0d528e8c7fb0ee9473e2de86148cbf180435f85ad0cbd473689d880ea39711c479351c9837e17b42cc51458772172c25f83d289ff0f0c20d914489fb13f429d84fea38f01c486151c5895a13ea8e1c6730bbe16e28dfc4c107a546f68de91bf027520261e08808a3830b548db413787760fc409b91bfa3621f228dec5f309ce0fc217cc60700ca0ff217bc2f706920be28ddc03d230146e60298136a25b06f489651b7837e46d239ac8350e6946d62f6805903e10fde1e183f682c306fc06f8161059a07c409d91b38ee646c640d874e858f01ac1fd42c3858e0d0c16151af8aae46b62b88588a13f01c484f4833829615e427d480b89424692351c5990d46)) (q (ReplayFast.packedGroup 6 0x418c9244e6b82c6487a1fdc06707f504de02d81369b270d8c81843d187720f42423c5ed24a903f60b580fc9087081c8e94841891a413241fc1c3218920f60d59032906f01a403d4835807a01da411c05f00ed206e206923a901b0f048e14805837a364a401c55d20f506160be81848ff7158483a41cf837a073a0eac1bd03a9074e0de81d2830f05f40c3418982fa06220c1c17d03050f361dc83cc879f0ee41e743d587720f523fcc2ff20a507ce0df81f283d706fc0f543f187760fc20f7c1bf03dd07b60df81ec8fef0e3c83346ed8dc21bb2379c6e10de51bbe37086ee8de31b8437847b7882646fa3afc7b70ebd1cfe3db873e8f4b20143d247dd900a200a3d4c8050fb91c863d487208e3b1fec38e47ed8ff61fb23e5c7fb0f951f4e41187d28ef3208c3bc473b90461cea3cac83d0f291c664218718867f210c19f47d190861f423f8c8470fe11e5e42387968feb206c41b4763906a1d8a396c8410e591c4641f87108b3320342cc45318ff214c23f9c7f50a611fc63f885308f4b1fdc29847198fe614c219fc7a5067d003e38c800e8e231c44007471d8e3a003a390c721001d38be2d686369bbf01748ef42c787860b1a6d0c1c123313556372915e83a317240e84437878a10da64ec209225920e61c190788f831b8c88947bb878243a233fc6e50cfd087e0e2821e8dff1b8c37f47018dc61c02381c6e30e0507f60e181fc83f7070c0fd41e38382078a0f0c1c103c1077e0e081de83f3070c0fc43e387820f8a1f4c3c107d118a6373862887fb0f0c1fe4295838e0a5225bc3c7096d07760e081dc87cb0f041f247a18c0e48d23cec06d22111dde03491fc81771b8c05d476f878243821f3c3c1081a477c0f887770b761ea41f387ef097214723a8c05700ba365a11dc34f06960bca0ffc02d0b5207f20b0c751047607fc03081611e46183c03b804308511d460b0871703fd13ce25684f682c308ec78a816100ba3b9c0ff80571b4201843a883fb838605240fc424b828200b211dc1ff0476057c03092150f4108ee11d81ff00c2430c11d824b0f823c0a1fcc061008601da125c1ff047601847918ee70bda081c3dd876f1dce08ec1e181ff00c20fe48f48f23040e092c0ff81731bbe08ec1e1806107f205141fd859b0b5613cc02184ff07ca00b421990ea8edf3b9c11d83c303fe01841fc91e91e46081c1fd859b09be44347959159220a1ddc3b784130f5220fc78687ef10761e7427f86a5062e12e437483950a2e3cb440bc57d0e1d1f060ff817700c23c8c03e84f1008600f46ef8f0d1aaa130473584130302290c90689f08f7701e4021803f1e1a377c3bac41324b5092e786841304951d3e0bb8716847708ec0ff864380c200fc1ffc17300ed08ee11d8ee70c163c8c20d8f0d08020f0c0ff80611bbe13048df87bb10821f9c8f9423b88363c34200823b007e07fc1259186847707fc8868f2b1e4617b40df864308363c341dc84010786018464e8ddf237e496c8f687c1040e137c3fd8f031de20ffc3ba85ab0c063c9c3308f25102e07cc02a8da10e9e47dc17082df04760d5240bc24d102d07c62f681bf229607c240bc4011e46106c78685ed1bbe496c77882071e061d3c19182828c870b2432192231dcd190e200841b1e1a092c3218ddf233a07fa321c1ff221a3cac200841b1e1a3c8c2e083b90786018426091bf0f821eec3fd8841101a1f9c28c84df0d3a0ffc8e486030c863c9a3a7c24b1e4607fc03084c1237e1eec42087e700ee146400a883884973c8c2f681ff02e605dc6ef8f03040e496a0ffc1ff1c5e092c029874f1b410be603181c304ca07f2125c2f923de07fa122c245068a092a17cce2f05f2014c6d081ff0e9f070c031805b1e2a182c3a881fc85f338bc9098e2f03fe0b9479584e50386058484f82c900c61d3c17c840108363c3490f87a189ba377a3a8c2651de11d3e0ff81c302c2427c16480630c160b947958e2f09ca3c8c0bc8ddf236e3c3420d90ca83ff38bc90988171c5e3b9c02c8f230bda06fc3d08f2b09ca04f43a7875110361ea43b9883b03e607fc35248179c5e3b9c16a8f2b0f431e8440b51f9a28a424c28e51b580ca42c28d9c059037e48dc8d991b485f3058417c80651e4613c403e8ddf00863c348dbc3b90b82104c90148179c5e3b9c02c81611e463c0c40b8207059a10048db877310361d3c0b3813d05f30f0c17c48179c5e05841e18f231e06059c8f78ee7037e17b410382cd236a1ddc3d487ef102e44ac30a8f0d0b76106c27f84b90a320be626f84e505f23caa8f7cef103860584305806503fa099c793909f059238bc781816723de3cac272924ea3df070c0b0860b00ca47bc84f423b9e4619847928f2d04760ea414251ef878647ba8f9d1f30a3146fe01c91bea3c3008c05951d580ca440630190ca82c3058490b91e11c5e00fc03091d48f8b17ac3e291012341478690981608093176c024505f8712417a8eac161237b057c03b519f852e04aa172c06305c91fae3d4877683ff0934374864f0cb63c9a0b0c1611e463c542f583bb081a1fac0bc81731e0638bc27183f10f961fec3ba81ff1dce3ca610391f883ff018c0e18f231e2a17ac1dd840d02c21fac0b98e2f09c60fc43e4881b0e9e3ca4304924d03fd3ca67918f15081a05843f581731c5e138c2f583bb07e21f2440d874f02f2) (ReplayFast.packedGroup 6 0x146209ac4030842367c20081611b1a04d46c584e3014209841f8413582c2100c6c6857f084a36742108d9f0802018409a88351a6e00d421e81b902de05ac6cd8d8921fe0b8483d82e7034236ac299853d09c2117c5fe41b980c206e425c84c11b1200fc83d80e1024e221c4448a490c7e00b20dcc51d21260f3a09ac15f02e6362401c84c10a3a1f9c3f290a1227645148ee8da90d8636aa001c40301ba108400192151dc903be13080a08007485400140c389820f3a050c57f02ca146a006c24d04fd000e20180dd08421094785840102c20284734914b019e000c32f8834800739a4067805502be11640bc81731e0238b416680ef000606e43dc87bd0e661d2c3b18135037600341ca87e90185000e0018005026a1d3439a8763018606ec1268395050511666ee8039098214743f390a107a60f3c2e384391e3208f431d40a18806037421084251e1610040b08d53087a020c0668e692296028422c803f00ee197e030876088b3354c0668083087a028401a805502f205cc7808e2d059a03bc0dc87b90f7a1ccc39780c30146113e126822104fd06e68a286c31e3903be17b91c3136502866a980351bba457c26080a1214e0f3a06ec0ef080610a40dc8d971b46367c84f8751080610040b08d8d0afe03746c5816509c6480a130d0d10f9103760b08d8d0afe30ac02184030802018406e903300ee057c0bb81731b36362410391db1b5636946d6880f1026197486881ef0a3a093481884b90986197c2278da90df6177c773845907d1037603081611b1a15fc02183c1080610048188d591b3605dc41a8d3701ba05ac6c480e121fe0b840d0853d0af6098490740dd81ba36ac6f0d1dd09c247f206ec2e721fe05743628d8901ba36a40188181098643626acc1611b1a15fc2018401040e476c6d58601040e100c20081611b4a25fc2c78707210a1afa0dcc0ef02c2456420180ef085205846ac81b922111fa612682828373378c201840102c238c42358e69229606e43b0ce2d02ca1cb68c38950837311ac78d8e3100860f0403088350372038487f838b034214f42bd906704c3188432d865504c216ac86b41b988d6354c041914b1cd2457c6ee816b006206e43b087630e5a1fa4050851d087210fc6f04e31819e43826f0c4b907d2176c2ef8de109863cc26f1c16102ee11ac7348e2d019e378c78f91c305aa0c944d94de38d923c826acc0ef02c24424077840308520584870857f1ab1369e27191fc9ab30584067804308d63c6c780820712fe163c38390830b22458a077c16100ca03bc7748d9681df01940b080ef1b4619947888da685bf0b7c0ae43b780b23ca2077cf050806106c032840102c246fc735883501de3cbc02a846d2162181c3018e311cde3cd46ac816505aa13948759201027903be0328835078603bc01f90ff01c20b840d090b10a7614cc29e85ab005a02441a28193234e449c15b84d281df019441a83b900aa06fc2368f2f2162180c6f18d5900721edc06680830f721ef4388872f076e03bc246903ca43f15fc0b5903c9cd7100c032840102c205dc0bc805508da42c430386031bc638c479a82d509ca39aa86cd0d90a3946fe201841b00ca487c0b0503da07a1eda788c60321613c16201841b00ca10040b0805508da3cbc85886070c063cd478891bf1e0949562ab84d4a49f1b0477e4dada3b636ac40d8da90d8236b26d2c2c903e240c42de86011b4a188435a8654a49b0e4c924c57b0341490e2ac845c9dd311b485886031dd148ee40791a09e5f11b485886031e5d48de2e081f0a46b4284408912aa43f11b485886031e21485e08780eaa1d700d48754403880601fa90ac46b02c1484e2e583d2a41f199c6d251b7808617541f2515988d63b9284fc5ed0bee3c5a5f6c3690321100e89891591b3e100c6c584e3236e427c0b08d8d0afe2fb42c790c5206146de898909f02be100c0b091591b1646dc6d1520387e247f63e490d10a354566898909f0806058487080cf22b1386670c8e68a3ef0a3407551f380c601ea8f7c29101d547b636884d69e5b3cb477551e98ac2063a8efc55d09aa150422f5159a30e45628e9c53d0b1147260318f26a387138c2728f1ea37f170442351b79b3e016c27185eb07e21f24868851b0afe36328cec32505ed46661f283e30bbe135a8c3c5750339457e6a98e690302377270cc4e31c3145664e3846b229715fc7344f1b88da11ac78d44d189a22022898c06521993c0e0328f02a25b17fc30d51138af6068a884c46b1e2d44162198090a1d3326c2a3400fa362003a829c43d22793c8e2e8861a88073c8c03084031e06430c01f803d20a60582791c06108063c0c86180431e460582201c41102c2430c021803d080600fc829d05321d1100e0308402882301848664403a19a100c78b84111e15113e045844f086d43ae21e91308ce71b7c33986dca1d33634870c46b1cd1100e20584031e1d43162fc861b0e0e420a861c06100f5427e2448160a0f703840ae838b232141e63868080a0eb1c1c2c750678cce3c62829d03320ce11ac6c490531a6d419e6a98ddd20a715fc0c089c712c641362ad818ea067033c0688d36a06311ac2348da69e5b3bcc795c2071dc13c9e1338f258c0a07f2791c40f08123c2a78ac745001d0ff630583fc9e1b033c6cc4f038bfa0ff21f3c05d07cd3bc60b192029dcf))) (q (q (ReplayFast.packedGroup 6 0xbc6e08761203e033c2138421079d04de11a81de819f033c0308455005e370403d874f008200f47ec8ed11e66361c10180cb12f1033e3b0901f1cba033c04b8e1502c6037c22a85f709c604da3b0c455012e385401785ed0ec2081c1028fd91e660ed4020902309861d8c80587e91cba25fe0b1896985c2138c38dc71b0f911c5606f808300621c523f4c06102ee01da3b1c06500f6106c20f87628e2b0eec38a82e08ec317b422a802f1b82025c70a87611e6601043ba8ff50bc6077c11a82331b0e3854768818d019644ca3b0c5ed00aa00dc2e18761100a088430a880f0cba00340f747618bda438a1e7c3cf20151d0602081dc8e5b32742e190e288ab100422a901f081a104c8058ff500ca48b222ac401005e370402a81bf012e385422a8ff5080a130480580650bfa01ec30d8041007a174c7998d872046136414f80830e5a39743a78ed10586032c4d2472d80720ee406f8f1524351156200802f1b8217546a9922f00ca40841ffc4712015025e01f80971cba0fee03083fe879f11ac80b40ef8ece074a04bced1026200bc04b901701de407c2139187094d03be077900b09c604c427e8097202e00bc6e08165081a17ac17081370f8e1f2400290a121a20f3c2118ff50b8244f421c90f4879f27140cd838f01822da2077c097202e00fc0328d54812f025c077901e81fb0194210807a81df00bc6e0846b019f402c061c065244902867b391c908da408204bc4150afe00bc6e080cf08fe0594098803f0e5a05e47ec846b2016025c26f8065005e01ec20d8763215e3d9a04bc065082a00bc6e0816500a602843f2865d0e963ca409e8f670592182c8f8402f80be00bc7fa80431aa601ec03b901f0802108c20d8d37202e402c04b8e1502e63b4472e84e301de0b8204bc05f005e3fd46a9901f08aa361c021807b0836402c2119017012e397427e84e31da203b4068857f0302276c8268968812f017c04b802f1fea354c80f804300ee05dc7ec82071ece09941fd402f80be00bc20087411fb21d847b387e900ee05e40bb8ed11c2a39741e787c701861efc3a280fd1b0e115480f8421201617dc17040c38e823f6402f87e900ee05e470a84c1007200bc20087b707a6407c2e780c31e650f3e3a08fd900be1fa403b81771cba05e470a8ed1005e10048508743079e03f46c347e98ec23d9c017809700be004c0208f33040a407c21084272016405c23480c904d640823b0c7411fb200bc200805f0eee0be4132901f0c1607e42e0900b05920b8c72e925300b60ee40bc8e1509c63bc23a0c09700be349c3f48f330082030c80f82071ece0be4132859b03f2077c0f0828b046608b4388c38b06a9030e02f804100ee00bc20083c90842109c2eb900b202e077c0f08235052e361c230843d018638540b98ed11cba13f406884e31399030e01a815f0982030c38887be805f025c02f807b005e010401f803d1e6638546c385cf0e821d847ec87e98412080c80f87771ecd1d863a78e5d1da2130407e90a507a51d0602f8413203e103c202901721b6402a38fc4390945025e02f87e91c2a25fc80f87771ece354c7fa803909821d840098041007a3ccc6c385cf149201fc0af80971fb20a640e987690e231d146c58102812f173c2608039077206fc3a78e5d1da2037c02c80fd0e821c7c3a287110ed61efc89b809707a9292602f840108420f4c524900a8ec3017c03d84010ec1354e021842500f525fe22a8d871a6e1fa470a805f0eea3fd4021807b0846405c76880d1030215fc4ab904d12fd1fa602f803f00f601dc768840102be05cc3b08e5d1fea108c20d8425202e402c80f857f0bd6369c170476180be208c3f4901f0eee3d9c03d8421084e402c7688d97010e1d843dc83cf1c2a05cc72e84fd09c6354c17e82f7059a2b9a1e7c03909820f3c1e984390b9e46ec11a8f329b2f405c1e48d8708c210f4068897a9a6f17942f682f91ecd1fa622a8d370fd2405a69bcd372016017c6aac41f00f534de41185eb1aaa44ec1708d371cb9362e0c08ed094931d843dc445588aa292480b4d8982260db46acc56103211156043803d00be362403b8d591e6608d48d480b70166044c1b684550321356602f82051ab1362602f803d00f6021c02f8401083e108c8058ff51aaa1d846acd2471ecd35562e0923a9aa705e47ec4d3782e61dd470a4bfd84d60322524c05f1f62199481089b384d6460a3f4c47f0792361c230843d12f603447684763a02e3fd43b18dc10fd200f46c38461019a10f44bd47e9a02e3fd43b18dc100aa17042f687e91fb248dc3ba8615059a38544088e5d02e6428487588351b0d222601d83d303a612e48cf47e99b82405c03b8ed102ee15fc067918712fd1d8e10282071e663f640208ed1243e3854233c17900ed1186230853708cd030e01c80c28ec317dc02e865d23f607ba3a8c2710c0a42fa3a6c2711e491cd61c582f485c3016c92041bb86420eb2001c1bb05c2367c0018161206247246cc47338cca3bda37dc60903f9197e1498d5488b308742dc41bba42a06ea201c5a50c6902263138089043d06ee00180630376058400180631e4e3c6c170c4cd000506ee8578eee81bb0e141d9400381ba000c6cc41358d2a134a06ed21500060584777806508da42c43018ef68007100c06e84210006365c6cf87510bee04d20dcc4c102c6) (ReplayFast.packedGroup 6 0xe7a86ad0d50ddd4c762bd83930e014c6e21685510a614c66299853b24271a54909531782920e2c178510984ea09dc0439108a08f0dac82382bea62b126406b522b809a132491553138136061a8fac6b123e9444e1c9911288af0104942444d889a115c2a3475182b61d42988c4c3053e0402987c41f25e12226850876711114c3621291caa61700ec2e783d2a46f081c91b530980c203840b9815ca3a30b848e889daa60f180c32a5305853e074a981c2211009455616681f0a133173c01d9098a26f00848aa5099a27a426489b5301a602251c07a895ca60303ec07b893ea5ff170489e52f7808e4bda97ec04b25094bee0279284a3cb439c8f252f982a205ea97bc5dd047e077a97ac6010cb14a1611b9284a5e7175c30d52f1807a01ea977c2e303f1368e6d181e10566135a973c6b309ed270e2ed804308464b9a4c4c5ff1e4525ee01f817a92c7270c4b1809f131125c64ab897b013e25c288cd119205521a62fc865490cf21a42808866a5db12fc45e51a7809a469a975c62122994ba62f48614a5cf11441f252e58b4a18f256bc2cf15ad1c6e270871b23b94b8e04f8186a5c3176c2ec84d2a5bf15e435d815b09f54b7637386250a8d4b6e2af808f010e151c1a38192a5b3153c83d43ff82460ffa96bc1af036a24fa96ac15502b200b2969c5690dc205f42a78718a5a312b426a52cf8a9a49b2961c21101824b0a966c38b0af2056c0cf4bdf8aca15a45ef52cb8a9e06b495a52c9871605240cd52c78af2052c0ce52c58af2052c0cf52c386fe193c82752c18716055c0cd52bf891e159c95ec54f035a4aee95a92b98fc6160295bc73f100d08ae0568194844f08ac1998226a56b0d8c04c8186a56722640d6885ca563129c23052af82260b0a956c5e103c54aae1c892a98d6615dc38052a7822a4832943c36d250d4a96316926aa54718b4241926a8e0715cc38383910e054a862ad905aa53f193c12c529d873240e4377529b870e1c2c946504b8c9e412c37952998126063294bd2710b1e4a562ac84a2a52700fc03d5291865a1c341d8527b865a49ea947c70d0b154a361b2832707614a2e03481f8a51315cc2c5528782260632942c5dd03bd36de1808db68f1f09643c78478a5070d941d8528186520ec23bfc35f05120c040e582a10efe08aa93fc369215d1bae34d86eaa4fb0df48fe527b86d20ec293cc78704b149de3258254a4eb0df43775273842208a2938c5730e0e162a3bfc7950efd49be36484fca4db10b4223526b86f21924934c56f20f9499e2b98704a4cb0e64931c7ab208647f2930c1f52311496e1bc86eea4b30c2c89f51fd8ade47f20ddc381037541e61969078a48f0fac27b524186160e6291dc6bb09f548b614582c0a457176c908521f8c9241f290dc2db242b45ac37752138236135a907c55b2176064402280a5020a00b20fdc60503f5480e2b98588a40312c407551fd8c921bc28fdc32d0759470e12091bf8bba07828cfc1130581407e1b3827b203d457e25684f885b3079c16c5159885a11e28a5d1d308c544ce08d82c0a21301a401650f58c9641f2797c59f1e5d438e1968080a1c31c3486dc4a30b1d436612d879b8f1a1e6a83ed07d0de1435e1c08323075942fe2ba90508f4f1b8434f82890f4d42be1c083230761429e3ed8472a14b15bc84fc42d20a5425632786f0a0f703cc0c250538de21f6c23c5047869e090a81fc4ad09a540ce1a58242a0630e1c38583b2a04704840c850218f4a213a3d3c7a70de5407e1c183b2a02f1a7c377500b8e1a3d9a7fac2890f453f662b8858a9e673ccc2224fb181f606227b3c5570b153cd6841922e8f1f1e3c3ef4f338fa61d6a798c241043218d2797c5ad0c693ca61c0831b207d3c9602581dc9e3f156c0c94f1d87020c841d84f1b8982147486880390f7e115278ac16d098200e484a83d29e0b175c781c04103bd3ba62108f029da300ec6aa9099228939ae033904683df17dc0f740e381c60a523a8c0690ea139a619f878904b139762b987009c6301ac8804e15898a484a6f1c7270fe51d36034874c9bbb17b430a4dc18bda44aa6d6c5a7245536ae02381de874b0e941aa4d9f8bc6367a6cbc04b1b2d22262e788889b5315e40d046778cee0a52354c0450d510aee02585e1057607826d3c5e3009e0fa2313c627043d369607082b30255368e15a81e09b3f013c9084d9da2760b82268c04d09a1366e3e987f29b2f175c6c5c2b303c1355614d8d548edb01bc3b64d878b9e44f26aac5cd03a534de2e790528c5310c43144d2785160bd25b4c5f103dd2b8e17b82cd15c52926116835493b701641669244939b17840f047618076101c3b081d2938b14cc27d479f80c205dc03e413b8082018c09d47638bae077a3b0c76710224682391c03b0b9e115414c87c30e46074a007c00f1f61115626083d287ff1a5426c43cf853232743cf8318837b138c20483f0827717fc2eb91f103fa078482f81de819f178c0f040a18696091a017c7a70dd9003e0678f67239240840178dc1001e0ffa04bc043084601ea018c5e303bd003e0678f6723924084031800f1b0e00f403d8421083e407c3329016801f033c7b392230592018c04b8e15005e370404180310142107c1fe807b00fe137c021804102be05447fa8f331cba0ee40de805301be003c09d40a1805e370480b80a1019f)) (q (ReplayFast.packedGroup 6 0x28c41828a0083db304495a81ed054a0c7c41d42a587221b8c11082971d2e417436986c90d9e0a9c1528e8d1d2a3a4c6e48e650b7e130c338803703aa4544344483ba56a1b8c1c893c308b20e442bd87f7033e06840ae86a584d6116a0f6cc11256a1b8c82f92b50dc60e449e18459072209342bd87f7033e06840ae84df08b61acc3a8826b1d2a39d474282cf0d4a17d4518883b06221fac0f652b5a72e0c7c1418e97256a1c3a9e5c30717894e5e608857b072606849cb828b0d6a4d7c3a682f2a72f0a0c95ac83f1cea49de9eb8bc4a21715b4991507ba496060a22cd10b06f224cc49b92b506da044c9cb8b4b06b64fac19593cb051641ec15e86930d1e072493b8b79071207dc37385a508b149de10892770ef608929e5d10b256a4e5c5a5811306560d6c5e28379073a4f743d5539786564ad408993c506da24dc499939705164f2a9f3c28b20be0e2437381f6a72f4ad488586e90e1e4e5a9eed043202e4d4c606539782260db49c78c0109322f141958b09060a12947eb5353829605ea93bc787262e079493b53518d2a046c1614783a64a30223aec09902fa1d7411281c9057a0b0c14386950f4630243aa93248ebb05f43bd87830f461d74143932505821a5460452b595920d7481d910aa493180435f510ba21649242488b4b1b12300431d91f5894a18b475f510ba7ce30441c88ac906ba49245a5809922161ce42489352a2172d2c04c893712660cac3ab877d27ba4c4c99292b5180230242a486952632136426b82c30bc612bc0e48227044a18ac107935123ea442a924d3e7182224dc499933b07224f0c19593970d264f04924539787224e5c9c8c6530ca24e429f3c32b27ce0a2c608838d0d6a052417a53e7a7ce4f4c60853eb812602740ca856118014fa605d931d0c821acc60680c1092215ac06b87370e721f5c3ab84790a42061a9f3d37b178a2b241ae839d0f561e1c5bc80c10c9a4f5c12d53e5a75a4c4a9f1c4911b254f860e482bea7bf18249af53dd81da046c0c281830aa602645a1483f872615ec41f502f813640ba9a9d35301ad1916109864504b14f6e1418e84a6930d2c124533b8dc63042993cb4b26924cec99353d986ba4c4a9a4cb7926922d2a9ebcb0903ce2de29eac53509f142562b79094a7a70e4c2bd93baa4934e7c9245357a6ae2142081c73b0f620e5a07fc103000a03fa9e8c5350a8211929e7c1c905854f360e39394a0b30dac1c7928720b2029405585330a721fdc9e1802ca7970e2c0a482f50d5e4e9637393a483b30dac0ec8693057d1ca639480d88497051c12553c980be01ea9c7c0b1271d4f1e1c99352a78b076434982c2a403050490050c3a18605ea9e1c28d20b94e5e1c986e320ba0a3410a857b01764d7c36093c1273e4e5c0d1539f818e4e7a9e0c1d7022e0b0a115c11d04554efe0f38e76a77b1e043ad53bba76e4a1a9dcc67123c94ede0d0808726e54ed62bd9050a7670d549d8c1a1275f02349b953ada0d60e729d5d1f104f14ea696a819ea74f10cc9b9483f907e01a4924520b8b36482a9a4c21126914d563159354a74b08641aa53a3841e0d529d0c34f068a0afa9cfc0c500594e76083802ca0cb067c832815c8cff0a3c33f51e5a3ca38529cdc2bf0582012c0ef53998bb2174436f5397a4ba09e222dc6b308b54e56146802ca7271a4c36d46d78d261b5a9c8c36b20ba41cc14785b8a71f15840ca538d812606529c5c11b267d408e2b0836d20461fec0c887f70c7e4e26085802c8e531ca43d9538784ea4e0413b421f886210cc10f4459a0e611641aa5385808e1d8a9c1c04723294dee1bb937aa70301a48f8537f832606440229180a6fb41ac1cf537b86ea2d6a9bcc28f06a94dde1aa9073043216e29bac06d107d4dce0cf81a100ce0322524c36b054a292237ec57b07264c740cf81a10d66019c37e5371804605729b7c4a51d8d4db602f9112a6d74da473a51b5a36a10a29b4c06303f14d9e1408e96a6cb0a1474b5363a63a4bd405d5361854a0d529afc57b07261c12885d10b26bb194c2dc532d8abe4cb29adc48524d918a610c8628a6b31a0499f53578e560e6a9aac4910cd54d4e05e9248a6a31944314534f8d6a4c729a6c72b07394d2e17e839e826f011c09b5349818209629a3c36d20454d161b58121016206529a1c11b09b14d063208254a67f0f5c26c533d86220e7a0fbc5b90d5e07dc17946af8d5e1ae42dc533b8f0e1eaa39ac28b0e694ce61b68190a1eb0dfc87a510f8dc2443a988c037262144b6213912ca3a317dc8e847618b9e1d8281ec413207948de20992368c7f004c31f532386fe4252982c55f26454b662e69304a59f120496752d783524b62961c56f2585467e0db92d6a0f70db48cf4dc186c241ea69bc2071b8106f602d81bc806700cc69b44558072115216fc0e505bd3cae1048f2aa66f0d8c971501786fa405a987c065261d361e01d8d8683df01740f74e1580723852811c55f20454cd61c29190a4bf0da41d04031809e00c28dbc425236d0ff603883fc9b43013c6d047c1870e1f0492f8700a6670e1496253318a9a12542c052e38aaa4b8a997c5750b15487e2b4848d243d4cb60c88193010e42da995c11f0329405e2b69016a65315cc1c68700a64f0d6c1cb53258aa64ad2989c55526254c8e090869509ad483e1b7920ea64314e40ca531f860a) (q (ReplayFast.packedGroup 6 0x2d2c1318be106b640ec608857b0fee098c5f0845914b205c45a58b09062220d403b8d43007e50a41b693ea84c7060c1c7839506ca0ec4855818306ca0e3c1d6893712663044a31837d178a0a2c930826323c607dca2f5463982219242b7849102e22d2c8fe907d109a18b439d8c0128c6427404980daa8c7213439d849102e250a406d546186da31e2a2fc2c1057e012c03b545da7f2031c030819aa8b714cca1cd1bb034131e60898c79250d50260b8828528710a961528baf147a0c2457542638712052498b82652812098aa2cc21b014e4412a2bc375072d51562eb85d30585410639b8d930fae4102a29c4ad28a30f5c859526182ae4982a27c70f1ef9513605d86c126bd512e2ec8636a6af4d5c3785449838a070c13a5447857a50bc0ef54458c6e1192a21c5dd0c6d1bce34f86f283ef0a2c349868f03ed478e37391e2a31309b48c452698c9212449345441895a50fe2ae83d709a550c60ab8153005950969b5806d04e54f2e2ae9044a6f31b949bc536b84ee09cc30291f08307060c18f93cb02e209f49b550ed8aba43b29f4c393276d4f9e00880c8a6d749dc9b54627811a189a9e5c329030508ae2b0836d04554d0681c932786b60e720c1c171264e2de40c1828116962f84108845906ee0d6c1ce8a590f561e1c2bd8393268250945e253418d6a4e4438281e526814e269a3836d0ac236243fd863f2711060e993870903054c9e5bc932728614e269c49338a64f4b0c6084dab87164f9a090c6950abe048263cd42f1b560af20c1cc79269e4fa40c1845918f205c405d864126f629649e59326a85f0af42f082c08e7f1cfc06d53e983062f829f0c38b05e5412e1bf80c10c9e15bc242842d0f1d1c46145871098f305c4a1d818383060db4a084121824241123c1c2bf0bba4e6a3aec56f2095087e10f835484a700fc09341c9a77a08a20c1cac90f0605c40be875d072a11641ae8b7906ee2d2ca148a590422060c3c3828118f23a143d18307050e2f140e4834128724f1c12953cf86f20e723aec75d17c1060e1b187550ef6060c9e7822483930d8c15f82c1039203b4a17475d96f20d943c181710eba0a2c15f82c1039203b45a5942906c650fa3c0c709269d1d765bc83650f0650c41b1809904222f141bd875d0dc2304438493e88ebb02641b1817d0eba03b40c187550eb61e8c3c0828727c20892a1fc211285f50bc0c153cf81da4f3aa1ec3870e124a323c1c783159150d601e91948f0705c45a594350f0550ee14094398e1e3a5a3c1c09928721a543c154398eb61cec069529f86fe030494f5437870a0682a1ac0c116f150ce2bc815b034550c60b88b4a84a74e440f28252a85f4ef4112542d870a41da7a0c2091e8150ae9f982f4a8532d2c04c8ac8a84f150c29c84d4a84b0c1c74254238af6418aa10c4852839507e3ad873b283b030406b54178aa6505a308c03d0c21414e2b7905283f73ed40fd8f4aa8370a2c1c48354a833154c1ae941781ea061273bc2051ced50562528e8a829b05349305033a0660ebaa09c5a90b5e195286cc36b03ae4362a08c3850761503e3028656a81b14f405280908cff12cc356868f0cfd502e36181730581502629f81a2a80f02ec364935ea80b3a0c1678ea2a807192476c540185160bc29b6c06126d94ffe0998e26a7fb067c03381a0a7f70dac08e80ab03194fe603b8835007e06329fbc53b033d0b2e8c1819a805f0b2c01752c180d24b02990c03d00f129261b58a49046a0acc99053458abe4d129facce51a42082465453f38c1201a40fe53ef80be460a9f6c2ab06a9093e1468354805f0dec167824f005d4f6e8f59172a767017c92946ed86fe193c37653a38412398a376c6ed109a1e349eb539185161ad4179533b893a41fa342c06102b905c60b88be106521a1294cc73b01b1436601e82409e930e1c1d84829a1b20b623d7c01502b91a160b8868517c20dac8b8468586d605c45f083850d0a0a2c9d28937126609ec9668b79181a1ebc608837f0c9615b40ec86af26460bd4179884d02ae0794793878d04aa321c9d147af8d0a05c45f0827b05160e141b586e30e2715ec9d9468582e22f84342838506d61c4c1d6475380c647c2389cbe1070a09ec93b90ab0e2607e4945806d03351c4e5bc8c110c96196c73e4685870a0dac1d84611803602d2109c4010c2907b601f82c282e34e440b88b7906ee0e5422c8a5916120c441cf87ab0f621e1c3bc828316f22c2449a8931052e0c7c93b820b041a18442e181ed0e1e4fba0f6c83f1d2e1b243678f4926be3d1c33886410d0a095441482130e2505c61ca845914b22c24188839f0f56410c9c8831f178a0dd48fe839508b229645848311073e1ebc3a987b10e7624dc49981ed06d64cec6088391278605c49c78c0109324a6406d5391872a116452c8b0906220e7c9ed93f3072a24dc49981ed272e2f141ba87af0ea61ec439d87ab0f2e116452c831106d64cec608839120ba4f0c1438171271e4f14600849901b202f4889813105b61a6c9af8391272105c6076811d02e24e7c9f653db94b22c24188839527b54fce374870f1d454fc625f8fc2a7df4da47a553ed8262444a9ebc64f27ad4f9e35d815b05e94f7624580d8a7af030412d53978516076482f86e527cd4ad61ba8307073507b60f68ac910770d7481d42a784a60cec16b42a5a796) (ReplayFast.packedGroup 6 0x18041c9857b03b60da4a08924d27fa50cc11c8f6914924f6a11cd31d06d250441c9857b033e0b9c9fe924d01761b8c769835504de08e40c692a921fd076e0fd878b22da20a480d88a711fe1bf42bd80bb249a4c741c9819f27fa1aac500801326e6076c9ae4a0182821804125939f1f62456c04391eb0b3a415ca5641db83b6380c01e93990489240614c8e1291ff22940d588fe914f229c0d58900905345b43c581fb070e0d9c1d8901f05fa0c8c1968329299a5324a658a0105120dec0f3931d0176493434d8641017a20a28b6c6fd1d2d45ae00993e69c0705dc0cf4685a8be1a126f3c04100ed376e6f38e03040a376a37ec1fb0dfa3d26a1982828dfb07ec3c5827b269e3d2419686fc9e9307ec3c583671e913ec69cf92f49da7039433d478b8f16427c0fd80bb263a1e2c7698171072615ec371924d20a2067c13781411f61427e56481ab17c13ec61b8917a8cf719ec14a478b9da607ec1c3928d174e07ec1c38ed315922d2ca14931d017615ec926869b0c8241440cf80bd178a04c412c8b790f1350cc871425985120d840be821106f6096473487890f16148c3ab877d0f320624112829905b53da6a19827e9da73b4c1ca901b26c93b4e5f091a303f60e1c2bd819f27fa493405d931d02e22c243a68ed32866020417392a90d96057489c801503b93b4e0fd924d01761d341c3857b033e4c7413f80811cea0b9c93b41fb83f6304268ac64d1f690b662b780c1296904f61be869f027a45ac16c479b86c2154c7d841fb8dc23b4c3cd8f6905fa2f840d581b106f22b2452c909f206e42e46008c09093215440fd838f258a12942b791fd085a303468a884909561c620fdcb790c960c94141927703f5427e1bc8b4b20b30d6c9324f698f363b4c84f893712662f840d58379159245b424891fd24d22144395944f206e41642528b091fae3da4a32544f969652bc1ad8d8907322e9c1858b08a2db3b4c3cd8be103562b241bc8b790c9645b481b8c01093203048524fdd8bb21a627b4c64902924b247b4944f1f6a1d347a594c105ed3da6324826504d63da417b8fdd2983081c34d9080a97f158408894be8f6b1ed480b516d8502530284fc79b1da62f840d88a5894d70df42b78649213d1e6e53594d1203e2de432582fd070a0c8c5e2927722da1e6c1968a58a2db2f1414494c48f370dfc8b68c0d0af2067c0d08131017a0b5c3cd8256a9a329aca67c3672821412682482569ae71a548994a6b94d60cb4a678a6b070a4a341d8836916962e9ca148bc51612072c1808d728f4f08443d354cf94d60c8478e80810686530c13f54c586522e9a535ced323460da4a6280dc940328040d28a6aa99b28a40d28a92a347468c52c54cb950e069450e54c9953e069451853a98af24ea29c7c36f271d3b4e6088171174e52647698be0854b0cbc1528f7ca657157c1b780ab2655531e1ec8464a9570cb4a084ed39da6407c7698367070a0ec4191936924ee3a0a9dfc37d02792b060798ac0a4ff0c049df4ed39da60e549b24ed3a956531c5f08b0906d249fc7698b2906023a8c1968e97298b42ac13f4ed382e2072ca628093213a3b4aa63cb4b1612072c0b89429298b35348d48e72a9874c5c13292c8a983196c8bf54bf815a063aa5ec7ab20865022a5dc3cb1f79450e3039142a74f14f49d354b98422412aa5bc21106be0cfa06ec36901b952d63279492854703b415154b386060a8aa58d08324713b4e31d8ed3295f30043168b4aa6fb0c349be8dc0a95b078412254a18aba1194a508462a95705c45d354a98bba18d2a53c023003a0322a52c6b32389528e35a8704a9430f5c253549f86060b6a295c2590f1e1e24295833e9feb0dec7fa54218e765082a4ec1e50c82095a35ec6bd2389526e33e84b505294d5e1bc9356a7cb107c03c516d86fa04f434f813322d91e462538ec68de716ac2d8865485431e44150413d8ada1bca09cc35d27c9002609e8009027152661ac903a958303dc56054978af24712a0fc35d0136507c9895495861a492c6e0541f8932507a8fdc38523f5524e216848508f15246324864d16f5523e01e80b4a91b04cca3f548b85220bd2a44c49108e51cf639e839ea86702ec135924ca77b17f42dc52e386860bd28f0c38b28651aa602291e10d5149ce93993bd25c5521e1c686b5290b1c2438054838dc60e4c2bd924d01764aa40cf93fd02ba0394313c35504df09bc3135481a5862d2a3d3c37b0c9615b43d3520582924812a3fc37d0d3e45b480b547d81e203e4390542ba5920524a159316a8f709042ee825aa8f3175c0f0425b8082078212bc25b066a095aa3bd4510a824482a3ac4a702c151ce348868d26b951c634886dea8df0d842a980fb030951b601f8124a8d7050414a4d739ae646a478454698bf61afa067c04f019d519e02f80c8a8cb51945c0830b175d519618083051711518e1c1827b075d517e00a801d00ed517634885b89d3b107c27c4e77804a005c05a468b9cee3a72343c6af078e0f0426945938d16164c343540986f247f29aec65126b91ebe22c87af016d4fae0088126a0830b0402582be88b3006c00880b684c7009c00c80b2830700f48f94171830605c41318933126e2d2c24893eb17c25024a0384590af64934320826b017a3a2c252902328522b2482080d6a7d70ca413150ab871e5172131c18302e2))))) (q (q (q (ReplayFast.packedGroup 6 0x472a317c03b03a9165e78984bf1e6d164e1108284839b08e430c8bcd0c322bdc36386c30d9618642eb85d50b260c2c78486c70d861b2c2dd86190bae17442ea85930b2e0c2c0e685d50c321b2c36186c71fbe3f0ca8a91f88b2f0c2c2be8fdf1f863f6c78486fb0076072c1e987bd0f7e206441686830b2e18bc21c849509524072783cf07097e3bfa2c9c5bb172a164c57b8305253a2ee22c9cfdf1f863c2437d803b0b26439c1e9529d8d361aec35a828b17de4eb45fa81d90ada0c441bc906925394eb6161828b148a2fd407681d9255e0de49d88ab525b242fc5f952d9a04e06bc9d6516d8eae1ffc81550338ab249c27b5c6cb0d86175ca6c86190b3e17ec363855924e23f647b594010d7d384e2ac858a8df74fc47ef449b8aba11921d7d16d24b508e681983af0d8e1b0c36586190bae17442ea950d04724b644ee8e1313be126c37d4e13a0660ebc36386c30d9618642eb85d10baa543411c95052a223f644eb89a90ab615644b689d101f60f2c7098dfca5b3141c28189df2a0a275a819c3af0d8e1b0c36586190bae17442ea950d047240cc4ef95052a22275c4d485030602277435d89b6a0671434283851313ae27744a993510d7626a418089b69ed74974a8e43af875e1b1c2fd86cb0b3e167430c85d10baa40cc7b54d3f880a3f2c6ff84bf1a7d40ce8ba95072a36128a7afcf5f080a3d527b5c61900fd34fe14f8ba0875f1b1c36186cb0c32175c2e8950d0472127437d83af00fd1bee2538fd6875f1b1c36186cb0c32175c2e8950d04721274a3a86c70d861b2c30c85d70ba2543411c8081093a080ca8983af203a0a6c25486fb1ed50ebe36386c30d9618642eb85d12a1a08e40ed8081093a0ebc0d692d915290ebe36386191d8e3a0c37d84a8847334fc81983af167208e45ca4d3f80fe34fca678b389a7f54445ca89c90442072c13f838324f62ad404c95191a7e35440d6830103b642fc5dc552d8882088c58c552b86d21e2aa94c5410a6e134aa93d41101020d9c13f550780fe541c87055258a76161a80ad015097e3faa709ce1325250ebe1b294d9075d545e7908f5f04063f32a83c3670ab24a44a8b9506a9b715a4a6d55238aba134a8a0d14107a940760b0901d05363f5aa90c16f1d7d547e1fe86bb244547e625f91f88df7018c37d85d50ba21864363818304f61184a8d84a6aa3b25ec8f953eb803a4faaa8dc55920f209fc2c583830a7a49ec2329519a9d24bc2819c3672065541e1c09506aa2f0d9c1c39115075e09ec32c551582be01faa88c36529b20ec2a86c6c30d8e175430c8af72a225432a89d4d925195446a888a032a0a2c04281933316095446288850b16022c14a87c557207d54162ab9504aa1b2bdc58485070a262c149998a02aa1718b45695509a2a2164aa83cfd90d7d5416269853b0b153c8679084051e254ea61c293a8aa07155c822548d85125232899c28b063a44caa80c38f0af649340cf8141273d53fe2468649205619ac4108800a4cb0de493254fd85fe0e62a7dd2cd12bd53e630b8428a8930d840c25205864248129c8c31f27214b661b49410a4030424900509586fe425296bc03725b144261b092d68f8b01743e24ef1a892442238ac0570e292f2e1dc8ef0946b53e45e5850f146953e6289850d14712d561be8b54a9df0d74a7754f78d7613da5afc37906ee0dd45af54f589a20af2a79c54f115948660a89218a9e31afc36d535186564d420ffc1c303fd53be9258186a9db177c1f454eb8ffe1602a74c01b002202caa73c60b0b7153965eb850117b9538e4be850f1281538692e84f6a9bf0d7488e54dd8a8214dc26b516da2da213aa6dd0d50b0153661a48341057d535e2b483792239090e0e08242a9ab0de4887515786ca455aa69c08d06a9511e2a7896c9afb38340c08d7c851b0054146810f288d485e2589216a9a30d740c34243838a090a31ec5dd0c7953362e985d7057d532e0d981ad13c948561be921505b928ee51d8a390a122f4a51dc50f0a0228eaa64d4c914a2142460254c98a1e140452a54c58a1e302aa60c54f0a9a152c55b54b78d9e0b12a5ac56108b9485e1469216a95b177478152e58b364b92a41c03109b551962a7854d15751a2e3458e6692ef51744bb81ad14c951760db81af12ad513e9af839328531e840cf537786d64dda9f3c54f0a962b0a9cec04527394f6e2208b36a7630d741ad8a7aa73301949cac04100f54d8602093c8855f0abc9b0537182e6067a8cfc57d233e406c4b081a912954d960a584f8a5eb080c732527386b623528d1d073272a0d528b6c7dd0b0143fe0f38f4ea0d715342a58bf89f630d6c4c74f698e520e7a769c01b26e1384e00e801102593686346945c95d74cdc835932695bf027c31692728eff18b43bf41fb83f6068a11cc1cb1df9037611c80dc85471a041514a49851252da500d1a91e4a06323c5c55f03251bf62ee81e2854b36840f185dd08b907ee175835483b707ec37181db0af624dc1c9819f249a0a9437e836d250e41cc043803d04951bf60fd83930af60a949a781db0dfa03743c5946515d22b7c17f8aea8f17380c7be42a583f60e4c9a786e303b615ec37e80dd033e4ff43c580e5054a0db4a41835520ba4ec2453c55f09a91bf60fd86fd1e9120a6055811103191e2e1c9934f25520572175c2eb1da51bf60fd931d0176) (ReplayFast.packedGroup 6 0x13e42fb85ef0b2a32d468d830b23920eb45e941b98b964e54a978c4d08aa1efc86886a718d2138c0dc413f8a8614e42698041272a17ac7f3813f19e214641708c6f0fd204fc1684519a72a1f1c850845518a654bc168cce1040e32e46678237239234943308d2a827f04fc1688519156e1b249ca85eb05c21f1c85085430a72134ca978d8a956f4e542f5854307d614fc09884f90dca0d34371835105e21afc3008ab7040e337c9d68cbe956f32b465787f5897e54ca28cc2d1027e150c29c84d300820d1c1a885190fea30a40308ab7195a32ac03b8c7702e60b040c88c4103ba0a7411a8a910302305a55bc061008215141a3853906a2081c66a8cbf046e337403b8c7b02e60b04622819103ba08d42328c190882060455b4c2998ba081c63047f58dce1b8c35395350cc2422463646a780821fa228cc4bf0986318c6578c47040e05cc6d28cd485a304fc7f385430a72134c9ca82d10a3212fc2618cf318c6311ca8d81771b49146609f82d10082073436d87f50a321fa4631451989c24e5428c87e70fca428489d91450002477228cd3950d4e14623fac7e918e114660209395237a1462353c6e300c231c42708c5f0a2a1b542be83ab0e1d0b467f385eb272a138c17087c70f92428486887f505a212fc1e68515087243ca168ccf3195e19c416a86a6827f17ac9ca8063027e30a417087c90fea46c425f84c319e6311c33886a705920b443a98cd50b36165a8d8c041272a46f44b44c299fce04fc0318041272a30a43f48c7118c612fc8de800b89c2002c38d4c29827e073436d413f8bd64e54304925d027e0b8462f91c905f230a209fc6090ea60b2417293950f8e1f2485091b12a6e016ca9c9509228a001409f55398bd61984a9c84bf19de4724660553992d254cc0b28c7aaa6f4974a9a8c5f0cc24724636413f89c604faa9acc5f046e31aaa99c16712d154c616484df261154be02082b302f25476a2f812aaa3732bc66a884780ba211aa2ac6e70dc6503e133940e9b1734cc67a945518ad165e0258d8a839b0104213807f00f601440af9395039a128c25385970afa378466855198c2e16e2a8bc6e70c69165e2a28539046e165c232445d8a8a14e422f92f708b926f680d919f12a226f40d3896aaa2718443b74c3988d230e29cac34d272a017c29f951180c2068a614cc6d08e230a29cac4012729484e9098d9eaa1b10542048cf88c23151429c92fb0c22118aa84cced2a0f08dc66053bd8382175c9de4f5f9a3a33ac68f8c4d0ce23d7aa73c6e70dca0f0ca7354cf8dc61952a5dcd1f0d823482a42c665199951d637286e30c120bbc35f4da580963692a2ac4071c29423e8478ddca77b1b9c37283c32779460602382352301510e135865aa82734b4a00c661001d4fc63719412a75b198411b8cdca7434c1c3308cdea27b110489e42378dce08da983c6e7255f1b8c9834237846e510a94ec40d19ad4746206841319cd454e20f82c6a2a314fc1a6819ea28305b428c50e799ae017465650db9966017467b50478dce1b940e083c10bc616e22e2c5c5097e10ec1e6500f8bd617b46584ff999ba270c66c4fe78b8216fc6784fdf80c64e527edc5df2a053f3676993729f8718b44e84f858b82101c8d04f6b897e172c34446a789c217cc35342ab8556038a7afc29d23c93d560d593129a7f192c88741cd839a34fa79bc38729093c862ba8385033d3c4e2e7914083ab00dc2e681d49057080c8e8459592d2138c2ca85190d1220ac3f34f0980c200fc8ff4d558802073c69fc5fb0c3520662618adc8ecb080c7a546fb80be01e2308c2350061165e11a93848797109c30d42398bee454a0e7c6cb0d8e17540e68611039e3f342028fc2839f184437d83cb039a08e42ea85d70c3216ec36185fb0d8e3c8414182852a2a093411081cf080a165a0e7cfe71ff20a6c0e787650ed2197487d81ef062a3d5416487528df718441e581cd0baa175c36586c30d8e3c847c584051f9a165e2cb900e8c2317ec30c92308b2f00ec25f829b2a12355224ed15103a50f2e2cb83cb093a073411c85d50bae186436186c700fe0a0c14282150df62f84a82861117ae2e2c1808bb10d76140c5ee46fb8a1a141c5eb8bdd26a21aec5c58301176112760e682390baa17443658819179e1bec23089bf007a127407e8fbd080a3f1237dc2390baa186436586c30d8e1bec5eb9505094d20660e682390baa186436586c30d8e10e440c90db0951206624988191f7a2f5c20284d91f8a00fc07e43cb8d961b1c7be8597039a08e42ea85d10bae1b2c36186c707962ccc8238b8b06022ec435d8bdd0a06141c5eb950517c10f2e2eb85d5039a08e42cb83cb1716072c1808eed1762101435d8ee91ddd0f2e36586c30bae53649d082c30b2e073411c85d50ba2186401f8d3f00fa4d440b98bd7079614345e78f6b17c10f2e31683cb1f0934fe02f806500c2018c139940116ca2ec40f38f3d080a3cea416c29f1c01206624994ba8b2f1b1c36186cb0c32175c2ea81cd105a206437d859706160c141018d3f007e47cc7af4d3f839a1b2ca2a8b830d76140c5d246118c3201fc2e885d70d961b0c161836b255e045c0b9824900f63dac308482d8d8e1b0c3658619039a20642ea85d71e4220b401f91f32a2e3d7c20282031f8520b62eb85d51e42515426c8ba1061634fc7e148198c32)) (q (ReplayFast.packedGroup 6 0x344218cc207198a472465941cd8dce18f20decce908821a0467485390a86134c25f8bf8837333a49ca80472352077c14b85e11a2206e41598c4b23ca19c468986c91a2d06e622e81cc827f04fc22e81bd15e21b0c0dc8c1d008e077c66286e3230230cc2388313a106343a0e6c04703be46a41a38351285e33145838318837304fc22e81b9039a06f41898d070bde2bc43618d090dce1b8c5798f25056633641038cb3198a1984a078d0e95e7110468885390a86312c26d84c517f12bc656d8cc4923b198468746c3837a04fc361891d18391b0e0de813f1a1208840e683131a0e17041f59395006a110457f87bd0e5e1b0c61980830146032c64045ef8dce1b8c6628adb1a121984687940f1966081c2f749ff8bc23c0a2f7c3b519b10c4e09f845d0bae545c2eb81bd039a04fc1f593950dce1b940e08d09062616e42fd85ff1a26436c2f78c1d270a247611a8cc48bdf171c57f87b922764772189c1bd027e34241898d0f039a175c22e86e30bde04dc60e84410c9224722f7c1bd13fd0c4e37385f9299d06f637386e3037a21a40de85ef198e1b8ca2183128bdf04fc22e89cd07d6199c36185ee95cb1b9c1a9834d0dc6195432d860504e50c4e2358c34837b11a409f81cd08ba0c4c68d8ccd0bae2734691843b0b8e4e5409b8c23006a2bfc3dc87bd22761cbc2eb81371846151429f85390a863c1411081bd21ca033404180a2837b0104a3c9395068e0d443bb805f196e379c2fb805d23ba06f46968c6d0d96502a189c469027e11744e686671a45073609f845d0dce0c4c67585d7039a0c4c675813f19d21b9c371866310d233ba56dc6e70bba43e2361c04100be10a403d4313827e33a40dc853f069a11a42358cef185e1d34657820719aa01047018822839b18d467641b9827e06e422e86e7039a52a467641cd827e06e467481cd0cce33aa0e6c5d7027e06e467486e70dca07043318cef0bf24fc42dc41b9827e11749ca86e70dca07040e68adb0bae06e421d831315e106e656d85d7037203b409f939515ca509c37286990d861b4414b8d1319b213041684ae581da14e42a184db15e52b6e0e681b901da04fc22e85390a862b6c2f084db15ca199c579cd11098a2c02572cd071a3a10ec2628af895b7073409f845d15b6341c21d8afc95b7073433381cd0b8e04fc9ca89ff026e30746038afe93ff04fc66241cd827e117437381cd0a3352a468441cd837203b409f83eb272a1b9c37281c1284e14642f084c115e622f40e64519837203b4a13813f07d64e5428c860f085213045794519837203b4a13813f08ba0fac9ca851917a613145798429139a2b9228cc0ed068e14e4049843d032a2be453384c501f603d468e8adb13fe0cac28c4c07a14220447c24bd39a4a4bdc61248b980be068a18cc23523550c4e45c951883730c4c0dc804b027e11746628319183a08d40ee91ab160f044c05c4319862604fc22e89cd1a12110418c4aff806a44f24e6c6e729510c4e09f845d063210ec21e89cd06252b962eb86e70dca070469292ed0b7217e455bc4691a4527362eb89cd25ee04dc66449cd8bae1b9c31a8c208f7f14fc1a68f09033d17be2358c36862704fc1f593950625146667088b90dce1b941a683510382175c2dc85ff0bf60bcc65c8d31059e2b9218cc13f08ba22e49ca8af107d61b9c37281c10852175ca8c41b9827e0fac9ca81c10372175c189c42915ed06e61f586e70dca14fc2a181b909ee315427088c115ea0736a7c85b88373312c37386e308d24224628413fa72a1b9409f81b90bd607342f082bb284e1a6415a83130b821dd4622831918aa1b0462b431987d61b9c372853f0dc6150c34d84e1108e13dc4608b07188245343248c50862707342f086e50576509c34c82b5068e4e5409f8c4719aa05b414b81b90bd614e463e81912a0e33b48e7881321f6434418c945d19ea146c36084e119e507360dc85eb027e4e547f381cd19e21854407913b05c2318c18984c30a32311a189ccf10a8614e4269834706a2010428c8c470fd217bc66a41cd837204fc2f59395039a12fc2608c530a3244ac6378d9d101d07362a1853909a604fc58041b9827e07341f5853f0a72150c675831309a6347425f81b90f7e146427c8c6909c62bfa3dfccdb1a3a0d1c1a88c4d0bdf0b0414e8adc862707349ca86e50bc20aeca138699052e0ad418945958bc20aec15a94270d3104fe0e69395008204fc15d83b5139a0a5c18985ef0b2a31141038c41188608dc8e486a7989e198462845efa72a0734020813f05760ed44e6829706263354a848207195e33048e4866119dd16569ca81cd008204fc15d85e1076a273414b8313284e1edc26087b9227616542f786c119c917be1f586e70dca14fc371854309ee338c27091dd1242301c873914d0c92337a2cad395039a010409f82bb0bc20ed44e68297062617ac3db87b922760b8426081df0a8a14e40b682d1207a15f42ca8cd1046e08d423284a48b2b081ca9b86c119790c4e6758c4d19b61304a5d82d182da1384848871a827f01040e693950dca0d1c29c86e306a2150c269813f19d634742e584bf0372336c1688c690a320b046268f5f03c211540b68f15053a166c3df8f1b09be1afc87d82c9134a320c0db83128a3301840b98de685a3336c25f85cb07d60d1c29f834d0a8604c4271953302ce) (ReplayFast.packedGroup 6 0xf041e388a686370d9418d4c2987264b12612c39326e5308e2bc936486370a2c18d82c085e30a2c18d838105e130761c29280982f0ca49414c07a9261f5c3aa4bf786160e7a5e9c38d272111be195846e8fe312342c044bd892e1602237c11326a504d62be83c3120e04d4493850f0a02223c496832b0bde486446388f9060a11bc4568113097a1c3c70244bd8786143c4478501125a486447c88c7060a0f042608e9888df140449685ef127a0de42b486e10786143c447921911f2231c182854b078205f41ae94570f561eb482187570de2409c25e84c10fe211bc7dd413587860f041e38695026a4c1426c8533115a03b408d9027111e1d542849043125a17bc27b893d0d362c1e2b4925a95b71b1c9af482584062b6a0b4c82520ea209481981691603109c2514af384f6425a412c169123a2bcc21389108f531ea44124af3a31e24f432483c10b5e16a432a85a10032009c31a891b0906404c7f684411b02462c05a4169923a244457983c3078210a448384a110e211fc0b4893d06f2246c216864920a602f40609191071e237a0b4c1690042009c2ad8585115a493405d81ab17fa3a5a579caf30b4216cc3868575070a162c1d8855706ca2be634c86de95e7008400c832d00ed2bc62b884f895cb0e146d44adb859e22d255bc659019219340608db293ff0c9c8ab49cd8706452248ec0190802008403d48b98aea21a62ad858a90871b0405d475f871e4b1238dc53303211b0e01d8f128bdf15dc2f746b9893e21c231ed02b2532200230ec6491d8118462ba85468c0b0e3c0cf45ef87860f1c97345e581363cca278c75f263505a6371857320c503fe0c0816901fd12762e6803b093a3daa18cc06309e10c4e2e38afe85a30b4470e84e51d710b4627184e11c4d0ad615a8dcd097e374a15ac4c309823ab211bc46b1b2901c601d83d2809f01c402785ef046e12e418c42378bde013c15a8cd900e2411c2f280cf052e4e5429f834d06a2150c11b8d07277a17ec2ff8cf71a2613dc179953305a2319c9848c4a846f17bc02782b519b201c48239395046e0aec625816d0626343c30186050c0233dc86d871b1a250c4e02785ef198a013c2f7807125f6198468442378bde013c0389047019e0a5c9ca8d110b7e08dc18942b5809e17bc03880cf0bc614e42a182b50b2e135c18c42378c0618143008cf721b608dc68945ef80e2033c29c85430846484c03f45958846367a1fdc6090db50c666d3861119890c4e68786611a124bec66241cd8cc234a2027c04f00e2073482386010c0e0c4c18c92fb29090c6655b8cfa839b073418c804f0c1e0fec038451987e613da0e6c1cd063113fe20d91308633013c23f80710bc60f0437386e51b4e184418c914d2909117667e84e11a5910ee66184e119a10c6623f80711b4e1844027948500e2178c823860108fe369c308804f0c1e0c6422e8c430576165c36d431980e2178c27f90470c0211fc6d38611009e033c14b9395063210ea22ec0710bc613fc23f8da70c22013c9ca84c3199e0c661da8cc3197e32ac18c8cd08877333c2df8cc31956334402e82378ce247748ae8688809f01c402784250626346497d8cc6809f165423f8071019e013c6cf9513046e330c21d811b00fa017c572845c88770d1c1a88695058108de0388d9f0ede178c2a183b5046d0c4e03880310c560d4c1a3843b048e0c4c28c8ae4862701c4018862b06a60d1c21d82470626117428cc071019e013c1e083510a86070428c43138b2a0c4c67e459580e2106c9cc4313887618ac038803106a60d1c12380710626106c067804f07820d442a181c108da30c428cc05f010e01dc878824b273a03aa22ec46b187110ee23f80712a26109403880cf08fe18446d39047068e14fc1a68351039a35cc88186b90d6e379c34288b887f7440c0674319840e476a11bc59723b1073603885e3009e14e42a18da2827f198467e4071827e08dc9de8cc3046e04fc9de807108fe117437386e315b633ec33181cc846f01c409f823719f210ec3338cfa846f08dc18c83fb08761b9c9578d22887701c423f845d13990fee3328070863308dc038847f08ba346456d8cc6846f0f0c038847f08ba1b9c37285390a86070411b831919d6346c21d86030b72178468e84d3097e11fc29f8539190616242bf8bf68633199c03842378cc601c609f8071046e0c640dc8cf88633109c1894237827e146411b8ce7260e33ba11bc51900e206e411b85bd027e4e5429c86e30a8633f46828cc300825154658900f07f6335c18c83ab0fd2134c63f870f18ca54bc2be81651e3631221fdc59510861dd463283fb189116561038cc328aa32c228cc0710cc208da18cc6e50b290c4e020853f069a099e9e4951100f508de09f81b919f608dc66141cd90d233f20ded235228906e620f939880e31b9c22e8519027e33dc9de8d07123a01c466c813f19ee4ef468381b919d217049ca86e70dc6180c18c8657198a08d41338c1d1966423c57f4071827e33dc9de8d07037a32cc03886611a1e3c9c66241bd827e33dc0de8d1119d207349de8d070dc6198418941cda77a341c2f681bf0b820ee41e193950dce1514372853f0a7207048a185970b72344c62586030ce2385430e8d0e837b04fc67b93bd1a0e0f0c37386e5038217842dc8603123906e622e81b9183a073468481bd13fe))) (q (q (ReplayFast.packedGroup 6 0x345c03281cc8d731b9c37285d5226e432a343c53f069a50a22f7d1c7197916de2688c5687870f0c66945b38016070c37386e5081a10146908cf50bfe17542dc45af8c021b9437186bf09be0fc42068d551a41073688089c3039a34ba1e1c53f069a4ff41e18ce5009e32a41a3853906a24bc403d8c27007e315c15e8195053229840c08c9087870f0c672804f19520d4c2a283470a720d4427393f50406315c15e8cbd0532060c0318989184e025c694824908ca54b467a43c399ca013c2d783c327ea348436e8d170b6632f48e486651a5d16ce0278ca90b8617b430a8811101e1d9c32e8c9d076e315c63980e100c21e840b987c51a090f0e2d78ce5009e32a41e18cbd04062bda1e1c18313120f0a2d7cd170b5e103c67a45af9a2e16bc021840901fa34122d7c4151a41139e0278ca9087e33941018cbd08bb00fc8f9443f82f201fa1e3ccf51a52013c65483530a8a0d1c29c8c270492119411193da878734a468b804f19520d4c2a283470a72118c6138249087e088c59b4227891e40a20b4c1cb044d008651d8020826b002c2ee92ea80432f545ed85051479002e6648021001622b2010c45d02d1002e0058021184624b2005c1690786139c2b2800b026a23b41e388c68b53123c88e45a18716052418e8d2682d300840b48937184622f449644e782d224dc56d83c288bb229c01043c38016241a117c359045d0b2e2738d34845f0c341cd402180423322015c5730dfd00862f78021127a17bc2be800b18be009e3879402804305a449b800b120e06d4447401988d23b12005c87102d224dc2f78cd1127a0084005903700320e14005836718be16a4013827b042a435c9c340218c9200640b48c5f1861006600c8169126e06cc447401982d224dc01085ef003206b4456401998be002c00c849b004f05a449b849f29e624f40ff88de804305a449b85ef0016317c00c849b06ce0084013838523f6459c0059333070a317c00c849b06ce16a41e1802b004216cc82d909b059608bc0a486bf052a0d54496845d127a192c46f44bd8ad24c8a0ffc37f1a7d00660058c5f0b5200641c1827b042a33149c340198056008400c802703fd126e1c1827b210d121e7408ed704a236521e2c56909790f061b1941680170084005801900ed098e36684d2844b3cb466682031e81002e00581690b5e16a42d08021078a0f0411281fd23e24b2482882650a66121c13188d8844b4ccc35c800b08fe05a449b85b70b5e16841e283c109360c84964931720a2307405e8343051614cc34d8f1d0d8231f4252868708ca024c11280d510e1089648e87370e72410c3be893d0dde0cd419889270a02234466082248937002c0b485af0b42209445382630c6e126c252482582d224dc99988b5065a209443381ad114622f62808926914700642d081df0b660f0447a8921114624bc34c88e719820c0478348b59182140445e48258d7200642d081df001622d405e92c90b5200848f89333065a209260ec32102920bda31cc2650c7122d600c85a103be1ae460e9333001605a42d785a900420f141e0832d186e22d413291f1090e4144131853311b3511425248b5865a4ccc35c80190b42077c00583c3104a4c5c0a4828b118e236449688ed03963862412c5a9004200642d986bf104a399c7388e63116a081c6288e6c904b16a42d986bf104a3a847408203118d20960108019116a20943458c51884e01ea412c8250b52168410483cb1cf530de2d480210b664b246c68d9123e21afc6c788251b29307699985a90056008400c85b3004e07fc06492c91b1e363435f8d95104a0cb46c8492f8032009c628491d8ad21594497491b8ad243d2486c3651839233e3248fae8017002c2d785a1078a0f0461b8637296918e697181ba890f0da40dd400b82d224dc0058487001616a42d0861b0c71218e1b491708c7316bc2d086391236002c1e183c11ffa3fac8088407121a233c00c8027016e4634431491b80162474467862d1219002e1e083c3085216bc2d0863919a210041e183c11e0a058448d8cd91ffa3fac36986cd0d8e173c7e89015001e54840054cd98b5e168431c891b203133460b4848d126d333e1bf864f0182414a465c04f193212fc65248b59196230434f88b4999b3ce41028f72999305a449b4cc5864220e2660c8c111ce072c46844878902121c4864cb386fa443a63fc36723f531f62d785a10c6d246e46c862d1235126e1e283c1093531ee1bb839c98ef0d9c8184adf86c62b7a62fc5af0b521ae432a49cd84f6273261bc5af0b420f04131863708c11ae60b489370bdf17bc35c888f0a1224b235cc6b918be1c2461b4c5f8d72244461bc90715b706dc4384911865a0204a19952691f32b6c05d46b98bde24b428088f9115a0f044938c3911da1ae4488855d186d244648d89110eb61cec48d88710136036a488c361262621c21e3c91d12220f1c185839f0f5a1ecc3ab87dd204e4cc40769451123523e637188f90af6317a47ccc710bde24b4483891b118e159499888070e564c7c9da88f898e30e1c384927a98db1f4c4004c6787264aa2632c54f035a364a62fc56120c531762ae84da98a3362405b928698870e2c0a48d2698731a549a14c378dc6508a453c115114d308e1e183c71845189e14a8626986b120c9364c33894a3afa618c4a51d8130be0d3937c914f) (ReplayFast.packedGroup 6 0x1c41e78cbe80e3082476885c300e233fc0c1881125d21b0468041838e461a1c624407184121c8c76885c30ec2468414b8811214201c425c8687030619ba343c53f069a16bc0cf466f8dca314c609869915fe176462745af81c205cc01f888887cf013c29f834d192a0f3e0cf81a104ca1c5c8289368862b471c003413f800e0f0c18a83c3000e103420a91c719ee270c67d813f28aa330a18ad1c723a10b2e02782cb0b5e325a165c04f0412081c64941cda18601fa024c2ff28ad001e1e182fb02ea1b8c16580070b8616bc8a88f090d82012465d8cad188217a464e816d0eea1da43b383cf195e434440883950086177c30a870f242210342be84b919621ae428b4049a2a23c241a380070b5e17b418a8c45009200dc02181cd0bbe44d4908815f07420f9c20a929d27423fe21f3c4b90b861b9c2a2853f069a37740d0881110261d9c86888050a3a08842be944b062f4654a50431586a20d348a88f090d820bcc00385af0b860c5418b8c5507ce010c89a866f082a10346258c4913864c1c353466f869a211c62492c522610f9e623841317710c5e16786c118a90c562f685c3193a05b414c87750ed21d9c87d8811062a37741678415081a1b046808d1319e6270c9839412809331143ba8cd4800f013c64985ed192e081c2a2853f0a721b8c2a1868718b63c2461f816d0eea326402181cd0bbe10e490884b90d8231d465382cf062e1dcc3988ddf248a43a4000800700aa30ac7188ca30cc2328402489c3182a0584068866e862f081c87d90d1062e0e54387857d07ce145c87486b989be1042343c5ed040e013c1668059246e32642688c3f24661b042728ca685970f0c17d804f0a8a14fc29c854305961a1c64b8c93040e1ae42bf8f0918b60b3402c923722aa326420a840d02c243a498389c31946198465046b9809e325c64982070d72316c0b382cd22511ae60278ca506a20d1c15f860f0a8a14fc29c85431e12135c61f84c3171e103436d87a121d11a1e17d83c30c1e4544784857f0db61e841e182fb22a2013c1a88347057e2e540278351068e0afc1a985390a86474420a840d008633dc67f9135138605cc67d84d7039a312422984c3183609248cb45af8412081465643c385f605d41e186cd0b5e1efc2bf45b799fe0a6c66b45af878605d436685390a8616bc2ea804324221efc26b45af878605d436382fb0d9a16dc2d785430a72134c0278351068e0afc5d045af86a20d34179804f068e0afc4658687097e338465c85af1a611a1e1a8834d05e6335465785af19e517be1018adc8b6f013c1a88347057e0d4c2a2853f069a14e42a185ff03061d4c4c4861b04920bd42ea8f0909a611942bf90cf0b6633b461085b7097e34922dbcb1b1522027c5cb45b3973218b458f45af84062b5a2bfc04f0afe325c652829d187d15fe8a3829b053e3112273c5ff0ea50ff60278ca7053231521e1c07f05f60f0c683804f193e336c1a3853f069a14e41a88c8322a205cc15e8c4d0322162414c857f17262a4ca8681810f42307c68f8183196a0bcc1678b808787013c1a3835107fa4c1c0328d1b09ce0f0c15e811700f5139e0278c9f19b614fc1a6829926e231321e1cc83068e14e4371854322a205cc6268191078633ac26a84c108ab19245d143fd99f2320c0278c9f19b60d1c29c83510a8645440b982bd189a064414c83c319d6135420284c1171d0f0e626804f193e0d4c1a380431386073468c8453183e09240c0822314e101a6034826525dd0bee29f834d0e9e067a165c04f0b8616fc65242c580c620dc1329250839b14e42a1919882eb013c65483c3039a34140ba8d2105f6139c62b85af19ea173c20284550f7244ec1628cbd07fa08e2162c3c3039a34140ba8d2105f6139c62b85af19ea101426085430a7213543ce82c505ca31cc1658be88b5f05d469085d505f6139c1e185390a86010c8f6921085f705d469081cd1a0a0f0c29f854315ee1b2c1fe84f705f6101437f8cf485f731cc69a834d06a216cc65e82fb05aa2b9a1fec6cb09c234d2162c53f0a861e7427c4175839a341429f86e30a8610341628d2f02ea34d427b84e10c922fc20bac3c3009e32a40ba820507f905d61628d2f039a34141e1840d0bd6013c65485c30d8a18546998811101e1d9c89d92d705c211c462b8c73187605d407080670f8a0ff61728cbc858b073468283c3058a32f417281cd1a0a103429f85431a6a13dc1e3c4e117dd0b16206804f1952170c102805d058a34d497491cd23b90b1602e804f1952081420685eb0b8637740f8880f059244ec2d741cd809e32a40e682c51a4208142f742c5839a139c62b83c3009e32a41a3853906a2150c2fe86d11a660b1414f83c719ea136c2628ba0878f002c62b804f195234cc14f8351068e0b1437386e50a72150c2ea85b909ae130c47241cd8d0e34d429f834d06a2150c0e68cf5078e31cc27d84e507fa32f417d82d5176a104c7748d20878f07343438d35078e1db469043c7809e32a467a85cf00760f0c37285e9082606f43ba912b1a66315c40882b701c205d4850888900e2011425c8fdd078d073634381cd0c1617f44128d351a4232f463984e505aa46cc2db86d4839b1a1c69a804f195214fc2a186b91a42170c0e692e9101e19744128c7309f647041fe8cbc904b0f0c37fc0430f3d073635c8d21082a)) (q (ReplayFast.packedGroup 6 0x21642128dc9111623ac26c8a61113911860409073074e438a179c017005205e4092408191aa0eb41b483650952231404081c10386089431585ab0b46005c0e380250c361b1c212842705e623dc43c80b308c121e60e088790b65216e0148017024a224c4588877118603cc42d8dc890f3072c1808eea90b7224c0d4887690b31a64871885790ae216444b485790ae00a400b81250382221a42bc879112912a6839836506d212a44578857074e216c45288950d32438c43cc8d3035221e2452c0170052070434c90e3024a221e47388c3110e22940e580f31bb1239e47481a911ce224a474c87711cf072c43ec1c11df9216e1d3836906ca225c34c90e310b323a40d4887c90af070c0e381c10102216442b88e7044a0c0442d8b378d8e0bca473c5b10b4618dc7ba44a9895222be2d885a30c6e3a3a254d07306d2005c01280b306ca070c0e0869911ce35a477a8f4301a23e7459b84a91f4e081445744a9884e4ac42544b37803e025a57fc1c5038e0d9c1aa4af7851251fa34cc699002e007c03b4af58aea402a55bc70d265d24262d885a3038a070473b863504912276079889c91b7070c00f8029038e4f840ae487590ea21b245cd039227d220648181a7115121d634c888b10ea06c4481487590ea1c1c46d890290eb21d42ba855b1fb21a6400b80290b6a3d9c2c6812b20aa12dc0c8834706de44442a348758d3222e44848875110124260d881a5113122e62ba8f670d3200a400b81251172248c5308dd691731a644454875835621d234cc699121222e445449098e0e1c34462890311d624e41ac8379297a490246dc8eb293224e234cc6990e0e24e434c870d11b620ec48148fd8ab2452a46dc6990e0e1c34462886d0356238c4848575217e23bc51d828911fa0e3c14188da91fb4b140cf88fd026251fa34cc8c510da163c55b81ab0d32240a55bc5ab0b46070c0e08e731d0608141e58ecc8d330cb4997858f0b56168c2da85330d320f2c36f42438b62168c81b836f0c6a090a46dc8db0b6216ac00f8025156d2b9e383929695b7155c9384ad98e0e319a56bc5ab003e43da2c3c5570b0d298607a80f7112d28f6250858694770c0418588ee927b05449104937909e47f2497c361034e5252496c4f709f21a6c098921a924f1eac89f49218aee5292093c0170052071c0e082bf057a1a54093491d8942163a000c5c31bba07c4408800101dd241e250918a91eb02cc6a140b7802e00940598d59016d23964728e8491db493400f80250191239e2d885a30c6d23960e181c125ea39d2457c8af0132224a149c289293d04d61c4821504ee0dbc1aa8291052604d405280ab0059237e241915891b316e492648d1813a026c53e48cb9f86263a463c0d9256e1602460c55707ae42b42a084d48d33402c34c48bd871e464245acc07262522b62b5848b114f0fb423d48a38af63092447c38f0015211e38388468e170da42ad8f1f0e160642444c1a127fa0fea438c4b502aa13ea385cf21104a4cd209ac21504e641c409a82408e0315cc38583870e01219e26b91a709a5110e2c08c6d0885002e2ba91910016067a423c55b251120de03a807300592096043804500151f060d0834103251efe35a93288f4301ac866479d8c42180c03846758cea132c34c44f38ae213ca005c00b1cd51db600595008e63002c9d4471780164dda37fc00b27991b5600591a28d73002c6d046af801650c2125c00b049507de00581f68d4f002c9ae4687801651ca337c00b2711176e00590228b73002c9cf43fd80164e5a1fdc00b26590f9e0058ef0879f002c90743c780161aba1e1c00b0f810c5600592d485f7002c85a42c5801642da0e9c00b22b50746005914c80e3002c2dc402d801600b202bc04307c5001e005805700e2001c0e183c30c1e0bec37386e503a61b6c304951f0b7208042ed82c503a2337c3308cdc858b1b8c84141d38016070c37386e50bbe539c8a681d30403013c66b82091935074e0e88cdf197e0b142388c2c83a3013c1048ca3192a0b142388c2a80af001c8e3805682eb31bc14d8c60827f013c63a4057801601c409f800703860f0c17d804f0dce1514372853f0a72150c0ba90e90bd6060c0e881d30c1216e440685bb0afe4684026880f22760b841f88c5b00ae0804070939f1855074e2a18545009e14fc29c90e9030613dc57a41d1800e05d42a18545009e14fc29c90e903060bec1e18071027e183c1a3835103a21a6c27b8b9129ea1b6a0e8c00702ea013c17d8071027e070c373834706a2329c304880d057e2e520c1c04f09be13842718ca728ea316a0bac2fb00e204fc027834706a205d426882bd15b2002c17d8007027e1b9437381c300e205d42ef85b909a2150c29f860909ee060c1e38cd7053231220c1c3fd19c505d600583c305f6001c03881c30c1e1b9c37281750bb60fec2dc417585f60f0c2e18007027e183c0ba8cdd19f634942f591a105362044407876722761b6c0e982e1000231ac1f884df28e905d600582fb0786170c0038071027e070c29f834d02ea16dc2bf85eb23420134408880f0ece44ec0e882e103063064630806d22f9060e14d8c6f00da47fa0bac04f06a20d1c17d82bf027e2e52038c13f000e0f0c17d8175062a0f9c2e1807119aa339c10485eb234220444078767227632741708c471e12318a038c53f069a) (q (ReplayFast.packedGroup 6 0x1d4c1c482c9046e375401e87150eee1d3413683e701fa47cc03b8eb90802050c713805b0e591c566ca80630e2a489475c472d85a22f2a38ace9508e2472476b446d8da63b7a22ec6cd1dbd08de22e842708423b1411b8eb8887f10fc56b8eca887f10fc2118ec51d2a11b474091c90e2911b621f846d0f9620545cc8e710b8610041028ddc88db10fc200872d1d7217ac494846c973310fc2118ec50cce003c97d8e948e5b4c3420d843f1d9510660378418846f28ec11b443f887e0bf4307846d09a21b6a21fcea1087e11b238ac6651dad11b638a8e71172e3ae456b8ecb0bd611b42e18e951baa1cb47508b990f96205430a82051d02472476b86650cc23b144e1800e97332b5c76585eb00860b843f48e268e5b08243964b978086106c032807a8edf471c740446d95ae3b2c20684151d723b144e188e708da003a38acad71d961c5420684151d7206e476247158e2a3ae40dc841b0edd1c5674a8457001e2b5c76587151723199c762476f9d2a115c02185e303c204dc6cf876f0aba118c34a94dc8e2b2b5c76585eb0bc63a5409b8d4b0086375421193c91fbe01ec6ca8e8100c206fc38a8e2695ff03240cb94d295af25a46ca930d1d721754212922f15ad2bde2388eb895af11c476b4a619d7211ac7624a3b8eee3a524b4c05f1aa516be2fb805d0b5e1dc43e392452a6208e2236c6611dad01a62008eaf08da3ae40b18e8123923b5c0348ea1041239c422b940080d3472476b85eb12d200fc6ea87b70f7244ec17084711c4e01a46ca4969a4ae1fa40af81791c4e25a42608dd482c717ac10282071ce23a840208457076a1fa40078edb1c4e12fc17089690f8e058c8508dd506260acc6a582350e8111b620f8ec508da3a041028e7108ae199c007446da392182c76b82f908da365249ec5eb1f0a1dd44078dd5227624a632182e11c4d248e0e7947092130054008815c91c345b4a3746bd8aee1af2354c18b0d5122de02c88b683ef0c7c0fb4895891e22522dbc5b711c1171620785c491ff0c0ca4646bd82a21af247ac325127921c62bc887091d70d9ca3148e9834e5062317c5cf0c5d1efe1ae8f5483ab0a7c0ea413b809e04ea2ebc7070f7d096e2eb825a8c5318c431448e7883e4752470c04f1935236e0278ca29193013c62d48bf809e327a128c04f192900be128802e91774ff483245db9b12176a3d3c35f0f4d22de10391548f5f3b4c3d741f7871207da459c37f27ad0ff618f83fc8ebb0dfc3ae48778af6513a157c04f055d21ae1958d7290ab0e1c38492a88fbf4edc953478f86ee147c29084790f1e1f7c199934c8df34d440188c388de7215401481af10d512760e281c70dc60e1c1aa43e987220d52169c13115ed09a63268ed8800309a476c838504d20d041c9870f000200a448140018d320a5c0e08e6f038639f42d180170ab60644950934700020bf436986c90d9e0c7c4298ed71daa232443b88bb11660b4c16a8671093a51fc2888eab117e22dc1f484a12359000614b81c11cde070c73e81c71d3e0afc10186cd0d823b2476b82cf0002100420984d11d5509a613486f90de509a674b85b10b5609a432c487d838621f47a582051f59234e57f808091871d5c3ff822691630dd42b3911c915f153c1ae94d6914b23fc0db92b2913b0d7496c4897891e507244ac0c118c9224e2a792ba91230d8498948879476238c18288e0910b070c0e08d4f1ab6080c6af4881a05e4f6243fc49f1a7d21ee2a7902a90a7070c0e08e7d1cde081476445738c9642540f39048872f0eac7414127926600a61cb8573005222a41ca8875024e0d0442981a706ba21fc383887a90ff4aa443d48538ae6222a1cbc5731152214c44082fd11520d741ca8875063e23dc1ba8397072a21d42b9802911521eb43ab887f0aae1a5481f84f315ae458a440c02911520d74359887b0ae6214c454487f9246506444545738ae600a41ca85b10b56070c43a832b127a2b64962814b071e195c46e893911ee192c74f8e23059a39f243dd03b127115ce1ca8875065622a40d580290ae216ac0e092c502964b1c1a0838f29b215cc36084fd09f614d48a991628ae700a42b883950b62168c2c585591212232c31a82811f6500a6454887f072a21d4014857306d611822b9c02911aa15cc45487070f7e23dc1ba8aeb1c26245a014c39510ea00a417e887b024e0dac49c8929111623542b68881060e23dc443869b06f24d04377487b805242fc47b8305118900a6454802910f621fe0d5886c90f70e5443a832b0b5616d485f86bf1d4223dc494869f127100a61ca8875115216ac2da80290d7e0c7c429839510ea049c1b588d511520e5443a812706d6005c01288f5013221b2429c1a70356214a014c39510ea22a41ae801f0052221c0ae8895034e224c448887f110a0e3c80b88b910f522561ca88750052007c443815d11ee24a449c888b0d3e4ffa449c575033d221e0e1831f11b60bda43cc30d10b744641cf4859836e089a42bd4051dbd1d961288ef6895315a437844618dc60e4c83943b38386070477e87651ef902061c28081068e0ecc23080810da60bcc462446181020d1c1d643a7884213da179c1c30382331c64a8205195502060e181c1010241cc1b28369074e118417986d10d3212a442d42f38386070434c885b05e612a642b913885e7007c00b807d05e6) (ReplayFast.packedGroup 6 0xc52038c00105f500b600082c4805300041e740258002203200fc00100e1005e0168001803e005c03b807d0002070c46281c103ba089400b801f016e1b340128eeb1e723de407e8d5300f60f447b6840100ba12fc98587b9227647743638f7a804b00a41a08025072a00040e188c503820774112807d038e020205bc029004a0774462800106d602dc472402980fa00940148395046d020659b8886804b090c0ee8025000231fc4814025918a000400b802501022334059885d1132026444241dd86560bca05bc0b703b90bce1d9807d118a00041d186d305e50ece03e86d3087e238c03e86cf02f200040e181c1076605dc22c829f0d920c947708e2b1df60b544774459918a00040e181c11df23d1c1028faa874701f400083a311a510fe0bb8699087d113e299819e887f0e5403e83e7a3ae1c3a1d9c8c50002070c0e08dd91bca08146f9407d8002231400b801f0766119c03e43d1918a00040e181c11dde3cf41018f6e80fb23140008017003e07046fd8efd10fa0ecc01b86d10d963edc7dc829f098617343388689106220bc3a490df07a201f43cf815f1c86037c98843d1880210948a28f8a86330d64a6b43138d664d7a176c37f209d090e121890285d3156c8d642438002090c04041efa9b24dc416141dd8de60e5417441c58a7e0682014c699254200a20dcc37f10fd049e2478ec6800321b40dc8903000207141c881dd1152049c0d5835d0a9e127c926857b04d61c142b386b5223a0dd447b41dd8372000437181c5072241cc1b78284838b23b4000c1b910da16c42d585a30b6a071c49c81ef038a237432b864b03ba321c76c80010e2e21d438741dd83ba240a0e2c939120616c42d581c3038a0e3c4628655092215bc324940904f2213405e87271042237c33689170c1e40dc42982e9805222920f7c1b9120621b49398903127240ec0eec1b7036224cc093888b254221d20dcc86d0b6216ac0e182e912662314176893903ba235413f83830caa192495f88a906d207bc0dc41dd85da24e4462836704f623741c281ef03b90bb6176836709390bb643682e91266127c46a849d249a0da405e8c6511510ba6386890d0d3108ee92680bd1ed108de230870e84471f4440f866a83df005c839853f0fd2067a0eec5b10b56070c37486570c9606e6839816391b6337c1018cb6816f0db408980b7250d01a635c80688147300c9898acc80d3157c162904480c7488ca70405583ae1bfa00cc2ed05d20d52007c0191d9610fc7578413001d00ce38d819e801f3a5400c8ecb00d2003c5c8805500660064765843f00c63aba034c4571ce201a476b91c91d02006476585ed087e3abc01d8055014606f476d40a38c4210fc75780550bb2422c31a822108724262034c0191d9610fc7578055006619947628063883e24f475c40559d2a00cc21f801900d23b2a019c03300aa3ae400c8ecb087e24f4757403380663a0400c8ecb00c639c41048ea10632375402a8eb90bd610fc75787b70f7244ec170874f1c4d018e0198fdf1d0101563b78033806639c400c8ecb00aa3a5421f8eaf2732058c75c4055806639c402a800f08ae3a5202ac0331ce2010400c8ecb087e3abc3338e951d8a06e403f93c91d7225e403d8d9500aa42841898d4b046a1164a748d8903b901563b880c103dd00ce00c8ecb040a00cc4088062806700cc75c8065087e3abc01d80191d960814850876725fe201421c82210446203c32e8237001e4b9402a8ec521d64bc46a5405583ca239c1638d9500aa028a11bc0191d96081421f8eaf00761d9c40290a10c5a4bfa111c0191d96018e21f8eaf0b823772019ce95087e3abc01d80191d9608146458c8d00663b144bc8223047208dc3b881ef049a09fc0319302846f15ac01d85c121421d9c97f930b100a10b42a884ab07a21cfc2984223807608143e387cd0ece1fac402844f03dd00ce00c8ecb040a12444bc4019846e375400c817900fe08dc6ea803f003205e44118d95084e10845304019846e375400c8e71044600cc740843f1d5e3a84101823b08423ae441585af1c4d08ee00c8e7100663a047508203046e37541118f0915c6389a11bc0331d0200647388223087e3abc2368ea104061c8a00cc0c3003237546cb82370c8613f200cc45d07ce17e476b80c31d72088c21f8eaf098200cc74085f712fe389c00c8ea100c2010476d85cb1e2a137c11d807a8033030c75c80410f3e109c00c43e781863ae4020822300663a0421f8eaf25e6109c76283e71b2e0ed46ea8edb1c2a1ee489d823908d60b446ca817710450f9e97980c31d72088c0198e81087e3abc750823b09be13f411c87c921a20f9c3218dd487cf13048a0423b9d42109c7628223087e3abc11b8dd5007205b422e8edb091a47e211bcea100663a040618eb90bee3c1412d836b044610fc7578c8f05763b6c25f95331c4e4c2411d8710844710fc7578401080a472c75c413b853e1b0a066c06715fd028e7408ed7090e2da2031c76b21be1c7c6c34033887e3abc11b8dd5007217fc09d87531ce2018c6a58a3b1b2a020c1f38ec5087a033474a91c91dae00cc0518223001e26242108af680671cbc3de86630066003c200898887cf10fc75784271e46003c2208223084e10fc757807f07960c942e98ea11db60a6426286c280c710fc757813b1ce2173c03191070bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11645a447318e12407a397c28b29851cb6145942a83f34a2c0fc806d24511abe1c788bd033e05040e3449d8ab63c7c0c8804509391ab61bc9058823b0db478f855b2672047424e937f0f5e461a24ec38b093a021c8c845d9a7f64a1c2e6c0870495130e327848121490ef605e88de81cb03941de447d86ee44721dec06d02b90eee246864929a90e1e0869450867309ec16ec32922ad0a9e3cb878706ea079c15341c1877a070419c83ba838307041c3890506ba0b741ce43bd8f661f7416e81c110f617621ddc2dd038217642a7817d0ace130a1c3c3bd070e15ec0cf82dd07761c242e68f36877f1a54a2042dd85ba0ef62ec81c1077e0ef449d856725a61f6439642dd8bb2159c0e081af0a9e05f41df83bb077a493405e82dd01764c7432086b108fa1c9c3f98c670d5a340a16ec70912090b6e16d820705b91ab6858910d00d6444a33ac6b70d5a007a1dcc14b12410cde1c285790e7e2b920e0c337077224d20c5c18b023e1db41fe81c100d616e20d1c57900fa068a221c69527150ee645583b9088621bc492850f0a02223449586af06f21d9a261c4c30cdf1234a7544438772110a222c0a7015a005a221c93b124a143c280844311190ee6337893b0cea22342218675111a0ee448c81150a0e243ca2884b123ae49340a392a7297e0f1c8c143b98cea22343978445022a157c1dc472fa4be24140db886e888b1594221cc2912550ee624a854d07720ef422193310c5a1ffc46b87d106de4e3422246758dc6157c2898509121e24ac39884ad12421acc2bb87490a8e1234385935f0866190433a891888870ee41de854d092a110a33ac54d0ce919be397892b0a12223492f866f12091cbe045890f0a260fd4446470b8abe056403e802d0e151c6e38d84f68ceb1cbc81543f587420d04962408b8af24d1c256855f07ea41140c884d5031e1a441a0834707ba19d40cf808b00f90fd62bc84ad021a047c3b692db00fa005c1fa85b88edb15e4256855f033a06843e0807d069a48fa396c6490e591d9e99989048e9f12b496f4749836a30a4446473f87fa067a06ec70901b91cc6495885512091cbe3fe87d707760ef42b38472821712d40aa810b23ed1cb61dd83bd091a11ca391c56708e91a9e125819a8d330e84a5f92a70686029c900824b002e0d0402f819a8d0f0e3c0e3819a8cdf12343434657805a483231ac70f03b50f0e1b48385078517961799308889f0e142278bec81bb243406e45d9866e24d22e6d10d1d750cde19b892b0b9a19bc2f285d9252e244a2ecc5030cad173632b85cd0d3205f42a985030ada1b8426187e10bb2195c2f28f21026218d428288f3217e220a34cc6990bb117362ec83370e461b842e6865707760ef40be85530ade130c3ec872c8b9b176438685cc8caf1cbc353865712162b6c47d472f95ea249232bc5d90cae1c342ba83b31ece227a396c64908e51c8e1d988a08caf17642ba86e1066e1c348ba900b265e11fc48f855910ca15b448a855507720efc1de817d0136195a19bc571066e156c2c5866f8e1a17663538904866f1a9c19b85d915b2242a2ecc33710aa24ea19bc5710e461cb42ec817d066e19bc44d45d98c9215bc37083bb077a130c2ec87d906e641bc23e472d9156155448c47238ae21a9c391885f259a23c456c890b06fa1aba391c559251d1c6e9268e3110ed1c5e038801707c2135238ac0070a8d1a9e38a85e515ce1a9a38ac5e510c2122457388730d0f15bc1dd83bd0d0d0f3e1b790bb014a064405583ce8dff128c8c542c7906613e435b82c6886f475c45d8ed3086d1b46021806500f119be1dd83bd090615bc33791fc8d4f1b4449d45d98dc20efc1de856f0bb1179643786a70da21bfc25089190d4e1bfc23f85e51276211c45547118ab60dbc85d83fd03211bfe37f918b11551bfe37f886e8e170f7496846ff8d4e1bfc8c789188dff12642f246f3851636aa368c3790d5f47f43ed86ae8d8703b404994768d4f1a9c43746b98906414a353c6a722ea2412357c56f07760ef432494888d4f11fc25086a7120a24641dc83bb077a4cd434c80bd0aaa026c22287cf0fae11d42b7893a8d4f24142508919222a190423f83b907760ef434c8555013611143e787d708ee02f499a4699876622aa2f2c3b9077a1efc2aa85e48d13192424890528d0f5024337c649214d195e6cd84448c6b0efc1dd869f09d118862ac8a3c8bb7156485e45d98f4a24da2e6c47f0b1d16e62bc915e8b6b0d948a745b181820ddc24781b70ace1e3c88e8227066649e43fe45af838e068a2d5c1b9142d168e0dc8521199d0f161e285318fc62242262c72b2049130e1de83bf0e3112762ba82f3033d0f162a683c4890f0d6ca6b446d89ca13847224125802e049409580a50f15119e10a827888c3138475b445da3fa124483f4459893e224a21fc43f08b227c407d8a4288b303cc07b8ab2887f2a3c51280f5171d0f2e2fd81cf079501a614f93b88003000403443fd800220921fdc001106d0f46000879c879f0004447400b8002002a09ac00102690f1e00088d88787000444443b380021c2a1d1c0010ed90c56000873085f7000435c42f380021aba125c001049507de00081f6858b0004353424380021a1a11bc0010cdd077600085da838f00042dc41c380020ff20e0c00107f502de00083c6810300041e1407d8002) (ReplayFast.packedGroup 6 0x2f40d681b3299627b44f489f90f7b079c3c7c5692646192c8244785807e54723bec64920a503960728272888f18b4223438789620e1a179d11328b20bca114c35b093e153404e862d0efa4cc429384470faa1cac3c282288efb0d6c3ff88070efa1cac114c229066a4c9a114c09d0c5a08a233cc64d2335039e33c80e7096d1dfe2a681fe8e03159c060864d11bd1766842829484b30e3c10a836f0fb600cc34381c7049650340d0403382820414019410388b217645a4810313ba1ef4563878f17ba0964607870116ee026485f8bc30aea0e0c3868ab720164a342ac8c05160a2e945ff80fb0efd1c061b1817d0c960dfc10886e1070a4cd485f80bd178639a41448ba506ca4a4212cc9dd020617645a484590f7a2b1c3c78bdd0f8202649e3929b174a1c0434d91150c823c8485f813104b22f0a3c7c5d916921ef4563836313ba06ac41489dd020617645a484590f7a2b1c3c787c18fe62dda3c7c1ab15be1e3a3dec459076617645a4810308b24a845d28bdd217e2f0c1ba82ff108e416460746078c5a19aa22ccc0d0bb227743e08c0f0ad2181c56381ad08b1181e4ee81030bb22d2460687c1181e4b0c5bb8569093e1ef43e68bff0c0e19243168bc306fa41f23e0cc0d13ba127c2ec8b490f822b1c42ec54f035a214e9e38d928f83040c63887bd8bb22d245ee835b181a27740db8103105230345a487bd257e2b1a3decc0d17ba1e2c5bb835b036e15ec82883a31786159ca5f83750b5215345ff45d9820617643e087bc906f079c12b47c186ce0e1494847bd97ba17644ee87bd106e1f0460783cf10762b1a41bc1ab079e2b1a3e0c1030fe617623decbdd0bb227745bb87bd181e1f0456381ab06ba20a681d8c0e8f8340dc3b78bfe8f7b475c9268711158e06ac3de878fa0662ffa0c3c361030d17663e085d904f631fc08145d9981a277408185d90f8240dc56381ad0a9e127c5bb81ff0f1e303a3e0c5d9181a277424f810317ba06dc81b8ac70a9e0d74a6b8c0f0ace44741ba93b5178517664ee810317fe20a41b387af020627745ff8829160a30342a6849f16ee176456381ad013607fc607857b276a49345e1928b03ce4fa46a045d996ee040c1b389dd0bb21f02414cc0d17ba06dc2a6878b16ee20a456388c30f7d20a63ed83a30776303a412c59f1c5d207e2ac858309421c52406c6d907961b7a2cbc27b042a0d9c57982410bba165c06784d8900b079c37647f3874601d457347e3823205ea3f0c6870a7604148f747db86de20a2303c36920a2181c96447cf8b1a0a5238ec27b13fd166638e85988f9b158484e94bf17da029c082824b0d0d1f2e1b387af84f647ea297c52f1cd11e7606784648f1f0cb43849526846708b411983548c0f14cc9bf45d9a3ae05041c2857b27fa49349da86e3023a17640e993b706aa481c071867b0b1b169c2d684858cb24d7a08ec1110156481a081c79d17ba27741ed8a550b1a121408e8103017a22f2081c58d0f1e40ec60786070bae2fbc5e193dd060e0dd4081478f86ba0d6c5639037169116360d887af17b912162c68b77090a0ddc1ca811d14aa0f6c4ee80c1092219343c787cb158e0d741ce87ad0f621d5c39d88e929a206149ee8bef180a024c07688c08f9740dc9b3458d96ee277424280c10c9a1634607856f20760ccc176458d8e0e0f6a242cbdd07b6163408eca5513ba1e745ee81b117fe0f6c08e8ac702720de41ba8c0f0bae2f0a08ec9dd07b629545ff879d17ba1f2c5bb81b1079e22f45a4811d017a02745d28485061a1cf23e5c1b10f7a1f063b78c0e8f7b507c5638377249a475c3888b49013a4c9ca1087b08f3b29541ed89dd0f3a1ebe0d283b3158d1e7652a83db07661e7456342ab8ade4d5a058c3910dc608549c780b106de0aac124859f26f2012c0f042ab86de02c49c78355055609221e7c55b079d07060e0947c8e43070439045998382166238ec1c10e391a8e0e086a28f4b085c179479f86de12722c6c70d0ab215d499a8f2100ce163406484a1002601e23cec5750e1a24347b381291bae03cc07a8b9c8c0f15642509202885310a430391b48f030db424e43db87b63032149c37b05251b560e3945887b7277452a83db17ba127c0d885670f3a27741ed8bdd0daa1e2c5bb856714aa1e0460781b1093e14842a5854d180a2ffc3cf87ab0fae144c5f7924d017a031c0628479005a1904a26933e8f3f2f7452a839f061a4d1c5d2479d8b02201c395839f06222c123c5c64d0b611e060d883bb2076152c2a6835906b630145ff8ba5268a2d223b8d3c320be057236ac3db13ba406c52a8bdd158e153c1ae849f29ae30bc6078ba50dc615ec1c991d7249a4ff405e8c6516920dac3b88b77042a03140e189090da91dc624f854f06ba159c23e43db87b630323b7c2d90fb642523b6d09d0ff645a405382f30d0d1d269b9863f094907ee9d281fb294e0a5239fc70912190c2618490fe87b71cfc3a48a550af61c2479b911f01761ac432882c50a2653245f782fb07b613649b684dc8e931cfc3c0936d0d0a01dc92891128e7f277452a81b3181e168c5bb8749093e2c143b38ba5061e1cfc13d903728291cfe5d28b0506d22d2450081cb1cca1cfc7394767a68e53223a4c49f181e15a40d98459158e09ec2a785810ffe1d5c88482dd1749168e24785a28e7f0eac7334459958e)) (q (ReplayFast.packedGroup 6 0x1acc462935f0c821adc474839d0b620dd450a46b7873a16c41ba8b588a33127c48d442f86320dac28c838f042a4de42bc842f022a012c2be86f327ce089c403872b10ee06840eb80af04820924132826b003e0e7c22d86b705fa1c3c42b8aa08a3304543c58a88885f0454a60804b044e1ff43eb8567091e0c6408a857d094a1464217850c8be702f406c442f8cfe493422d8271058a39e42dd8693037e10bc7614519844e1ff43eb85190f160eec545443f8ffa410c21f45198ace1acc926935f017a1e2c3209493150510fe56684bd15110c6618c843f137d11d62b3842d090211d221fc5f30a3212b408a8319288e012c96f843f100e1cac02489b68be70c644d445198a32012c08a831912da17cc3ff88070eae1caca378049259a26c22f9c1150632012c2a4d4472055146618c811512ba012c2b39447087e1ff43ff87d70eae409c0ca848d077623144d5443f809640aa18cc43f0be612b428c8319022a012c24785670a92153c11387fd0ffe410c3eb87571122512488480ed28a628dc419869b25be23145d69275113517ce02583190a3215242a782270ffe1d5ca378bd68a93045418c8aae8a332e2c18cc48f0be610fc08a804b0a32153c11387ff100e1d5c39587bf204e01240768319095a514c96f8bbc8633153c11387ff0eae201c3958049221251bc3fe87d70ace15244628319111115269668a2e8a3310fc08a88cd0a9215e49f39465095a5104447888d0a320bea466c04b022a17cc11388070e5601249668aa08be72334025854f044e1ffc3ab902701da1efc3fe87d7208615e42b3843f022a17cc0a588c511aa12b48e294510d362c1c5cd48d58a9e089c3ff87570ffa410ca048888918b493405e88c48be7153c11388070e560d749668b83256a28aa217c4df0dd21acc926935f001e02f4320867108f211ec21785f30d45233608a8a94918b052c359935f09fa19041f5847a887f10fc4df848d022a10fc02589a9118a511c2b385810ffe201c3ab872b204e01243ab946f119a12b4469d2df136d23360ca882913612316a23895d0ace1604403872b009253ea460c54f155d22ae219807d114b525c446c6b7111922265d58c0b28de2b321d7c569075d0b1e0a58579058d10fe247857d094e15e4025843f11123b1a21fc48f0afa129c08a804b087e14363878ec6887f30a424f81291b9e10fc286851314a1226e5e88b8d11222ac2444c4ad0e1e1c6e359871a90ff0d744b643e98d661c3a156c8890152005a0cad30112ce253c07989a483170d6423e414f8dc608541f4414589022742092c56711bd04560c5836f029e157c9958921024a04540a280a50329049649086b30aee12b427b806f0abe0484995836f055a043409242ad86de0642093c4a5024d053e0a78c290315053e0c586b30aee4d7c156887f029e0564880889a90ff21fc27e42ad83160dbc8eb814f031a062c359857723ae22940ac836f0d6621c41c986e3084200fc0e9812b05620d5415686da914b053c44dc89b09ed21fe9af8e31222520a690c91c711e9062e0c5882910fe275c28689c88de70c7c3794829914a40dc43f8579258a414412c92c708de1fcc1b980bd0d3620a2452c08b114922a6240894c914b21fc450c9530a1e275a44fc5351389226e29a9034803f18cc318801e9113222400b479d8a96275a231d1bf0f3908be1bc822e88bf129c22f922b08c5226602793ec912715a486a82268c330de41bf8b54829f02940a746178c2e186400f45af871e16ba447d2dd0c51223625682fb0cea222e1ef95229113074c882414f815601f2024c359009105160a78144907f152c41f48878a9a300a442c3eb09f9220e03293e490ff40dc025857d093e1c3c9b7487d86964ff40e948778af20e3c0d0819f02aa071a43ac2831d1520fe2a68bfa8fab007c3a4c65b0c5105160a280168ae712044e944c383a60d52184c7d70e01012e2bc92cd0ae60dbc81b8309071e08540d0819f018a01f405593fb031a40d4025853904920d5479780e2861315cc3ea88750af20e140cf815507862b949999037259a15f4261887f136e26744f189d1107e125443e88770e920c244c0487f81ba2552261cae5017a40dc96689b7133a27441be84c290f70dfc261487583661f5443a887a90fb0e149fe836f01924edc0098125240d21ee999885514b921d60d987d510ea15ca43bc579070a067c0aa93fd27f6074c9db909b240e14e41584875a66640dc50f886d8ede292a3eac86d0faa21ce4df81b512a5062e1b7855f206a062c0c8486f814a024429b903490db1f54432c1b310c306dc51f485f8ede28da3eac573206e1f543f9869b258e4b3423780bd258a0dcc61488299052278c2b486ef109a21443c6872b10be264c4d0897303ce193c12b485f86b20e6418582ff12e920a64ca89c1098626ea3eac573036e1f523f9c7db258e052c27e8871106601ac29a8017010e40d23eacc2917ca40dc3e0cbcf0ede2d922b9c573071e4b143ded18512da06a44a94573a59a1f048cf897718524b1c05e8573036e06b45588a990f7a2a022b9c7c1233e4b3496380bd185225dc3ea895b12be15cc4b747d58f82467c96380bd185225dc96681af135a26543de89c08f9b193c82490948f834b349998ae5017a21543e087cd035225544a489410f7a25123e6c95b12ae257c3de896e8f83) (ReplayFast.packedGroup 6 0x4962408125036a16d431e83a5045218f41d2835b036a153445889b8874b06d400f854d22320e9231ec1b50a9a478405e863d0faa027438d80d68fab06d42b39331100e1cac99e89828c7b478405e81b5003e18f44c845b5824a15340da83ba824b12042bc82ed071e04940d080bd259a06cc0d4801f0afa12942da863b11964064387877f86d242aa2dac95f14d625ba092c48d02490bc693e8b2284db16d413682f0824b007c2be863b23ea049219ac4a52031049619a801f166615e42a69437111e02f411387fd0fae19240924335803e18ec2be88cb186507261ad8aeb066a072227dc63b10ea3afa19cc09d0c5a4d6a176c33910aa231427d82ed16d513ee4628c0285db23143bf8339003e0bb44a692c314150bb657280bd0ad206cc3ea821109f60bb2466c1e714cd23164628b7d118a1dfc19c8495259a2b9405e88cd14d62852466cae5017a4b342bc8495035223341e185690c92237c393884d24fa143c5ac48cd94d629fa462c339119a0ce43bf88c50366278a466ca5d118b2b9405e887a915727ac0d68946915327dc3e1c1ad12a51c8639087c283934cdc04f81c89137193c7604899892e22a2444c37f0dc229223bfc77f11120ce444d88989143370458c4889867215f424684a510aa222244dc77f114208b424686491966226a450c56906720dfc32786f1109a1c9c33f852115ca02f4246847891374b345ab489990aa2db23bfc4810a9a0ce43bf88990c5a2154a7f8b7c91331dfc00f8b128eff0ce43bf8855111e297456f8579159a0f0ca62488f90aa007c5a7488d97ea144c52e488b8ffa1f5c09248898cb6193476048758c5a2842439c8d112de027c4c8486f86b62cf2153c305054d0f160d683c4819b0d8406642b9857222622dac3810b6908be0da822e822b0d6408a4865803e040a368c41b0da1215e1be892c8b5306dc2d4402f8dc200ba09cc1ab027106f620981bc905b0ddc1bc899e8fab007c4c54791891e15ca3a4c48f12991a5e183835d28ad1a2e07a8b868b2f143c5eb4465947e06cc439433988ca007c19c44fb93a6192c4cb446590ca123c00f857d050250521d2ca13204a2cb219cc57d094a0a04246833882b3056488043398c76232c7ce404b8d9213ea00fc01f08ca407c00f84650f96007c23283390096007c232883910ee1b3c01e85968097007c2328339259a007c2328383042a0d9c18c88390af2007c232838304f60e9402586d30fee067c031867329c519fe24681fe898719ec26141f5853620b209ac27b139a07d409a4675a3c2056c13882f68ce7379c89c41d3869e03ac0e946338a6a14cc27c4629840e3cfa2f9d3d12a45135625683d100ca01e2048c21701210f46021803f09a90196030806522bd0e9600f83a5203e0f422ecc023002a529c0d145ab8d1616ac10393a28b5739b41018e7a8967010ca76449b82c2126c10482031ec1126e7e782051e9d100e060875c87a3007c1c283a506ce0ec400f8579070a067c572916b0fd101a67538dcf02c201a476143a5803e119420180c5096620e42bc838304f60ce410a885506ce0c8c364831909ee067c18a8063015e126c57983a5210a0f42259c465003e012c13d857d094a123c74544658806007c99993b288072b9400f43ff8a6614f423243f38b36100a122cf3104890fa62a68a4a87bb19cc57c41d187060d9c88b89cd07ba421484191e303a10f761c1821526d6445c00e85d8874b091c2ee82408633150ca4d8354845b15345b541d7842e21ba093c04f06ce08b41d2411586c22aba066c28901e652ca00fc0cd137e007c1ff8126803f0f741f492ab019a0c6408a804b003e511c4e0848d0c9232cc37989ac803f049c1f48319019a085433f836b0af20e3c43b875f0342075c057860d146a09043188633003e09ac132867507e50fa606689bf0afa012c08a8319019a0f742f98c6727ce196c31483e90cb616ac76c850f16c2192c5ec43e987d212ca2f9c3dd0be5049e02583dd0afa049a1eec7490d2e0c642be83dd0e1d1d260668749137d16ae2d58a4087ff0ffc18c4749891e15f408a870f27ce012c92680bd0c791c6e39d8801044d1a5e2be870f185216c2066c0cd0e3518361b59060819b0c6434b80cd071e4b143ea43f38c2e0fcc306471b8be6205c18c869708b60854926887704d6436235bc57d091a1e4234bc697063215f438d86b709661d241f447d587fe228238dcc290d6f0c6434b83ff019a228234bc04b0afa129424688748be7012c2be84a5091a3b1a2d8d24d23ae019c92943e986560fa433a8693039e1b7a259c8330966052c27e832b0e1e1b6436e86930bfa1f5221fc697111510be25684f700de47121ffc5790d2a12b4a2091d90aba548c40180070992223c45540cd863210bc025857d019a0f7438785b1024d0f761c78579095a1b8c92693c3038e1c6c1ee83fe819b0c6421786f3022a012c2be80cd16be1c3c2d8843f06ba446c0258115063210bc2be80cd0e1e16c4a3282268b630c6434a804b0afa51042478790887f519424f8acd0ad210fc2c040cd8af212b41b586e312421acc926839326be13dc30180cd276e47ac1a79056885f10bc247854f0096089c400873b0b620e3c2bc804b0be606822d8c04b085e153c2b3835d06321bcc2d88b5f0b5116c62a78227100e1cac3ff87570ffa1f5c2b3848f06ba))) (q (q (ReplayFast.packedGroup 6 0x4c640d080bd119a21ec4b248cd8ede22cc4668a9a924f4ccc0ec810304ce247e48f850112cd247e25e884d0f1a247a133c38502361a5498c933f1006099a48fc50111662a740f38a6892330e1413f90768887416c6c49287120a0db629991bb286d0d261a48ab112c20db400f81d915562a6480b884d0e4e110c16c8aa68887076454c9017109a1c9c32780c10a0222b4554844315490db69618a748693044c99c853306da0cac48283492775217e48c8121123e249c4f78a411296217c4a5903725862822493c91f124e246c4df492797ca247e1b2891f14ba27dc2408953268e040c493876f0a02291a493d347206e4b0c2808a0c923f0d9438d891f124b0cdc445491f923e246c4b6491f8e360d9444583371599120619b8480923706cc2d143378ac22fb419b8192843f151410f49199232278c84a884f0fba254c2a781a9205524660d685a314ba06b42d1889510de2d3a39ac6950e69245e38d8a2a922b06bc2a783bb16f9244e48985090a1e2dba489ca190a02286a487c54f22d9054e0a99216920706bca6f44b786ba06bc25b42698afa1c3c32d826891471a54355c4b1021e47622d6c501158512de2a784b68a93168c51644b78ace243a1e0c0c10e7904861e081b7024212dc4d481af036e24144b644b7878206dc2a489a8890b475c0a0924d185215ec37185610d32228c0478547096e169c2d686ab0909152609083c10a92416c299836d250e0cac9db8349869231e22a4c1b7035e25b21e0c1210a9226a409083c10a93152443289050aca240c4ce896d288e0d74487c48d08f9240e0ec85650f162a245ae837511eb153c1ae85a88a9323d44818549133a2c4c95f8a888a930ddc47a890327620e743d987dd0f161522485cacd169e4b2c4f141d986d60cac1c5828b188607649d280b690d70cac34a886b22661b7c36c828f28d124160899287267202ac05285330496519c0ce49039b124a1c8dd924c8243048447dc1b5036e254a47bd03b14410486090895302421e2c50f485d86f2487a090c12113520f063c58b52824321744ce886f0e360ddc2be8fb1073a1ecc3ee83c112da2354090879d20550f067d8839d0f5a1d5c4c783c1113a14244eb80ed02061a549e5485d90de23dc3c5849f16262174284850f020604845b9485d90ba2a2247bc86f11eb15f41ca943a91e706d40db894691e328c452d869f14a5194e2bb845b0d66194c21780008e2f157438b48efa3d6166c84548ed8286522a075c34301d523961b8835491bb449c0cf48899112212493e48b596f62f1c0f38b0a914f122445347d38aaa24ba0e4c1a703910b1e16392c68b6b0c742da47b58dc212ac81093be8f370de43da471186ba2372153c2a7060a249a1c6c38d294516d6145946089e3041c08b8016886f296421b8a4b09e21c444a99335017a4b34519842d0b691c4656c8a5c89e3292c57a87110e1a24341d981030ada1b844a98a5113ee28ac255817d013613c43cd471187661c344868575070a4ff4790933512a6294452e89f71456154488a948701363b4c3cd875b17fa1f4c63b8875186910de5258a3f116a296421b88ef0e2223941c78a1e8e2349348eb871111d923be12688f114ba1dbc4a948e58aea46440cf871111de2392478c57523ae0e4c2eb8ad91f9923be1bc84830c92464405e90a48d7310b432486b891db27dc0d58952886f296445a8a4b147e21d44a98499035627dc21b926b14b910de2eb843691cb25540d589f891c74b3450a48dda8de0c2c92548db93de28e407d8a2291af196c68a48b594b222d446b48d991b2027404d89e691b324fc04f8942916b1c3446c4331866222d246cc95314960ecc99a890d13ee02f4515809b262a40b444848d791ae29642eb8a3f14660dd45258953027227dc21bc70701762b642ad8436829f0dbc0a748d794ba235c52c8a3f1496236487e8a1091b3254c1e7876f143d235e52e8a3f107627da21bc57b07261b8c21b48d58a120f6a468c9af01322c9215cc2b90436005a39ac36b07160c7c145922d20820afc9d281d9057202dc39a48c58af60e4c9d7924c852704cc14948b18a122772450c21b283522661ad835916411e961bb8b7c85830d3c1a282c08e6b1e9439a488f930e4cdc4b0488b8a12040a437c50910c91f5697290c68c3b196c30e471b8a120bb21cdc0bd118d0bb60818125824a292c09282ed0e3606d400f87d50aee116c359886f0c8212349668bbd060e0dd4a2b87b30fba40a4290906b073612b4923439b90de0e6c3d587b30fae1f74814851f08e51f5600f84810afa1c3c24684a5050a3e9238dc481024a2f3a31ec63d13a51a962a783ba890304945258481024a06cc4e84481824a12045254689893e4af2240c855024a300c17681250efe12342b489d128ca16043ff87570ffa410c00f8481257a2aea240c4810de649f4592463da57e2cfa240c8a114ed0e96505894d257a27ca092c125113215e409284810c7a0bb41c781a1017a0e942be84a5003e18b431d86a51f3918f6092857905da0e3c0d080bd259a10b431e8a330b6a297231ec94912aa19241be9052874b4b3400f8943074a281c2168855142616d61be868889f702746a244818afa129400f812509f50e964a181b71411072631681c8824b049442a83a5036a06cc4df43a5824a0bb422d8641249a02f42b3888b2661) (ReplayFast.packedGroup 6 0x18dca50401780aa1a5414b80a9071e15f415480e50516054c9308687038e0f1c00b870f043609cc92e86d881cb0154154855d0d2a0a5c05480e5068a08b40e384b1021e075a072c297015201542be82a903461a541c7828d0d0e071c1e380e504561c3c9cd81f70dad068e34a838f0af20efc3558007038e068c87642a98d2a200a138c365071e0a2c930831b057e410415c426d852e0b7405440bb8d2602ea12ac71b07d216043ff87d1074a236443a92ce8177095416280ba83bb432491e405580aa0494a6441d58a02253a02ac0550de6532202ac05503ba1adc138840119220a5c054838f0442085482e93c3003e0abc15882a91ce6375c76e81d50ed6437c70a8eb107b21a14343405583ba24341368055206e0a1202ac26d03ba3a8c648829701520e3c9f3827110ca417400f856504ee02f406280c704ca196402a8e831c5239cc166820312ea0a3e24688c684ef0e3c342819a84e30774136890d050909b60ee8e96845b0e3ca12819a845707fc9cd834f051e492413b41f7a99a4e6a0eec297015215f40ee828b063e498411b81f70e1e15ec9268bd304e20e320fbc31f05160e3c1b291e303ee0c6c82082bf224e013c136819a83bb0a5c054822b0dc615ec39f924d23ae07743fb86590d7e1b4c11682850ce6110a35fc22b052e02a412a8297015215ec3fb81ed83da01da32cc38f003e1dc212ac6930d1e1b0412a422b852e02a42be86590cfa0a14194822a8cfb09ec387422b8cb20a5c054828506ca08ac36690ab28be3c1412982c284570a5c054838f0cb20a141b290ab28be19f40cd8687017a0994020803f0b56386c115467d850a1a140308ae51bce09942d5844284f3423413c46598afa1964194870e8cb30a5c054857d22ae1c3a0f6cde703d9188e3248bd8888729b44c092bf15a510d624a874887b725d480b8982845708ac4f240e5869e039212ac2c526bd08b613893df2701068e21981a28457250419d89fa82170e3c085822b038e51640d141ff8b3e166c35f41fb8a9e27da0ebd4830585063631186368243127c4db40e38a962dca054c1210152038c5a9818d16ca4ccc081943d0886075c0ec81fb133a08b42b281ad093e16043fe904316fa405c5ae41fb88862a220ebc1d7151106365b293330206099c0c68501133106360c681ad03ae099c0ec854f287a4ccc0818565093e16043fe90430a022dd480b8b5883af26749998103091e159495e8b12831b362454440e381522d4c07180a9031a287c4ce81d710de06cc2be850907b61bcc544854f044e1ff43ff90430eae4b2c58a927d161d075e1b293470902244a0c6c73f01c702a40908b64815307fc4d4825503f607fc09080a901c621940c68367276a475c0a083930af64ff492686e3118a45ac1aa84c30f9d06e638494aa831b2a342b2854f035a127c06088c681c715ec1c986e3015f1f6c1b7803320a24ff49f4887d098606341aa935f1b5a038a054c1ff1756095400f81fb024207fc0eb81030aca10d42be848f21ea18ac32c80a928ca06e40d68a9481530e149d394a1015e02a412585488cb34f9c0dc8501035a2a4221ac1fb04aa04840ff801f03ae15f481b90b90206047405e865b094a0cb45d5848f0c9612f47e9884d0f1a208412b866d040e140456e41d7971a2f7c24f84bd086a213c54687dd0a9e06b42c0411d823a075c1259228886b40dc3b78b8484ab07fc12a89a88677153c0d6878e84ab09540fd812103fe19f44299333020615ec1c9857d0e123cdc05d8601276e4dcc32c88ef086a20dca50833a906f140441b4853962e2a342a781ad093e214a33ec25503f607fc0908c711715168633e829484ab07ec12a933303fe040c2b283490b4206b453892c3152d16862478a950a9e4af40dc8b2086930cb413f886286772a540d68d4d0136026458c425583fe04845c692c3162d07ee0ff812104aa0cec1a4857b14460d9c0fd421986ce15ec0fdd487223e1c2479b857b07261b8c9b1821903f50d26437833b83fe26a40ff812104aa0cec2be85a109be0d222d0c3db10aa2e2a1a4c349140a4afc4f543498afa235219dc0dd171509560ff85a106920cec12a483795222c6c44a89a48bcb45ac37d45a183fe245c0908b8b06d2120484e85610ff6029c5f685e50a934fbc91443a18e8208921a4c8ab035206cc4ae433b9352246c5d542558a92251a0ffc25503fe50f41a4812103fe09544df836b0b4220dc1d08c29020615942478aaf0a9e06b42c087fd0f0e2ec419d8aec906f30a4a72434983fe0954a1e825503fe04841a445a185160c740a485a1262e4fcc88943498af60e4c9dd8349137d1e3e24f8d92872f0e5c73a45b1891e030423c439b817a068a1a4caaf112a2cca12ac5b103ff048442f8349123e07fc4f181ff070a4ccc08185650a9e06b412a81d9093e0e6c2b281ad0a9e127c2c087fd0f0e14043c7439ba6320e6c0d0478f97822c0c19dc0c10c9a20da12ac1ff2666040c2b2849f257a2d3a0ffc91903b223341c29333020641dc195854f0afa196c325850104aa046c9a88267278a04dc24684a51b0207fc0c08e0e84ab12f4426878d0c960dfc2b2897d1362079c34f878f04aa02f419d922902624852493c50113ad247e42f812117ca0d244df88cd835a168a1a4c34908862b3422183852666040c48c81d9124e12f4426878d123e)) (q (ReplayFast.packedGroup 6 0xe3c0a381412612071c0d0853b04f1046608c83e100ea129c01e91de84ef038c164802103ee0dc413b821d0d0e007408484b104f3514403d421d871e050412581c70cee087213bc02101c60dc4348838f0026005400883e10e2e19dc8f18637007a4f420fbc0e30592137c0ef81f70d0e042425891d883ef0e3c0a09309038e476429d81a083bf04641f084d8831f06bc024413d860204f20a6c35904ed038e0a680e3185204440c793b50206159483580dd168a2f5c0ef8bbe831f0ac4071411180661212071c2af031e05340fb8111069209e424781b7063e168c0718486855f0444605427996c24b0c59841f7831e04440a6875f02062d140198bf9013a10b4247906b020a07dc42487d1088d063e4eb8111877e0e9413c85010206053496392c506824dfc29a80bd259a4ccc30c85690a9620cc34d86ef109e1f7408888590f8104464ce887b13a1041682882af0a66044401e818e81d7196c140870f22fd00cea5f803302821b541254033871e1a1c0cf8105006614ec07543bf877e06d49998be486131ff44f1830918050efe1d280211132140408192c7258a02f41b989e3036e0e743d8873b0f22035c5a7809d18050e960a68561036a4b1c962875f294e0d040c9835b80be1112157d05102921f820a6c14d055e2d1218dc7090f110abe0a689d7257e2b0a0efc37503bd05360da814d249a008499983930d660c4c1b8883304de4ed418c414d829a4ccc157831b074a0d6c0eb83be83ab529c8b5812d02f505360a682af063607541d283bf06b6153c01092bf044e2d0458d87fd0ffe0d848218757202e061459380ed02920c840bd43bfa57e2cc21d2c31b13ad05360a68102863f168c588414d8aca0abc18d831f029a0d6e95f8b46863f0c6c0ea898d21fa2762157c31b03aa29e45628967063e4ccc5548379264e1eac3d990430fae1f74583869b055e052c4b3838f224602f424782270a422214391431f86362b144b38a79157e0c7c55482af12ce07541ad93e7044d0d6e1c287fd2086405c54e814925921bac16e431f86362afc5628a7900422a440ea837905724c9c54e87ab064a410c58381490d360bdc55f84cd14d20c2c236431b83aa152c18d831f11c206d4010933313464afc58b431f8636152c0ea835b0a96008418f83270eae1eb43ff822717ee260a1adc56906b651bc1b6c7570cdd0d6e1bc856911ea008487e8984864f00844d592bf16410c7ea3789ab264a2c8218dc27905e32b341468a7a85530aa455842dd864218e417b42c1a8de1d5c3ff854b20550ae680b903900910ac661481b4855f4b0c54242a994ea4b0c540428d92da4b0c54442798ebe06d213bc2ff0f3507560ea81ad13ae07540d68277185214044ee427783aa06b44eb81af035a05f4010850113ba4b34999875f135a09b44c389a311122652133d2cd02050756561810b266606d6280810282a725740db8a8c821725b40db8aae820f36b4313402182a6099c08380210e3621840a98267020e008438d89528043467c9a38297015215f40858103004206d40db81d4844718b41118c3484eb0bc459a426784ce3624943905b0a660a5c054838f2871099e37c8107052e02a41c792c504cd09b6136896f035e2702136c1ad036e2ac20a9c15306ca09b4240876684e31ff48219017146509b60a987bd020d054e0a98107070a4b1437c8267820616b40d6892684ab29ec0d6898e820f0a5c08380a8845b0df435c422b93721a2455141df86b616a44eb41d78ad205361bc88f482474afc54c4055a44601548f8410782460e3c00b810706564ed405d924d018a031c27882c305823c1436d86df0d621bd43a9828504e902ee34780ba820f0e3c00b81071b124a1c08bd45b20b5041e00b81070516052418e814d25920314278817a820f005c083838f258a048c081832b0df24f9c0ef869304563c0c7518e730a02075c10482031d9a139c7414107820e045c0b986868457048c40b421d8342086c8bc41df858601040ef876303fe1b6a0fbcbbf202e302a0ebc97d044e201c39587ff0eae1ff482183db03ae2b420f6c88f1375075e9658a6314ca297c537837d264d048e1c78017064e41dc3978017287a005c0918153a0b636241b692868247005c999857d02a6519424684a5017218ec6a28ebf1196068c0918aa1013623420d1c8731805054e00b933304ce4f9c0a981231542005c9998103024315944db8121257a2caa0a9c01704ce4f9c99981030aca12342c087ff0eae242a091c103021f1a7c1be848d29b503962a58a5080db488c3a980558c1213f200bc57d052e02a41c780550d2a005c03681250e3610d407280c7094a07b44328c811d8e1dc43648e1f09ca003a072c017052e02a40368125038609da036c2970152005c0e180550d2a0e3c03680e5021e228c0e3410f8d2a0e3c2be924d034219f429d943f0d6d039614b80a9002e01541c78695038601b410a822d0d56071a036c55d07c2048c85484db12124fda00bc017024a1c6c21a81030aca09549a38054802f01549a38017050a015414b80a906ca0ca414682a9038e493414b80a900aa15f419482a903461a541b2828d038e09c41c794370d0e14f4769815d016601b4a508783069e09e200bc0550d2a0a5c054838f0afa09b400b831f0d56200c34381c703463b4c0d0822d016614ec29e821d087e) (q (ReplayFast.packedGroup 6 0x2eca154cc0b17f221ec5b942a586b24962123d47b048d04f6144813c851b0c7439742798ace16c213bc56b114d05a61c5816884eb0da42404233809e08ca136c1a70d2d095621a843684570da419b422987d210da10fc0a916a108760af801681d303a42d041f782be1c6a0e8c27b03a1078e01f812a82d30c74396410f8c921172044c3590111041e24b92b881c718b404e8168811b06dc114408986ea53f2040c497021d01c60758089249a15ec038916b0152475c04080e326664ed4010857d094a123419687091e6e248c7eb81e302c24c24480408981d60e4c2bd80e300e21f7c03880eb072615ec37180e300420224926814b0d7a12b427c85d9292e01ac33d80c9011a2392044c48d020600841b8808100e203ac1c986e30afa129431d82811f4a4934a5380890dea041c7d1814909ca38fa044c8f922ed01c604480c701c6031403880eb0746010c26c81ed83da090c9af4089a49a03aa040c0eb0112038c2be86e30af60e4c9fe91d7028204642578541065a1c2479b831b124602049db94a08113038c075857b072602249538033276d07b6121884282474f448594089824603ac044802106e2475c1c986e305d61c4a091c1230111063e2ae84d709b212c41f085ae824700841b880eb072615ec37180e30afa475c0a3814105d604648f183550a82086c038824b07c21364a25803d2941022607580e3004215f4091935f06e20e4c37188ef1b5a02240a29113294e4ed414a4145829251aa044c355043e0224a50412381d64d7c07182430243077c1d141198aba151c219871681d703ac0c680e301d6040c2bc814b238a0fd40908119028a063c24794650d361aec091418f828a038c075810307ea06b40db875f055d048e1d794db06fa048c59141458242051409080e301d6040c2bc814b238a1a6c25684f907d604642b492c7017a4b143af83730dde2134393847b0c9e11d44cb418da666040a08cc12101d6040c071879107ea06342b3811914f90636075810301c60fd44f192bf1599048607180eb020615742bc814b095a13e48e288a50dce10c427541198a9e00844c88b3f164206b4087c5310b0103ae071857d01d6043c92f863b0e1e0464252849f1d8e06dc599849f203218b424f8ec7036e2f3a08cc10f01c6497c2be870f01d6046407188cb0c76497c2be8121092a0cd2090c85d1375046607188cb24be15f4387863b0ae60cd2087c0eb091a15f425280b90aca043c08c81ad257a351404d8b3c823303ac246857d094a18ec05c88cb1afe3afc0878255013e2742087c0eb28ca12342b2896d021e16043ff811914f5043e075810f01c651944b68acd065a0484550814920a214ec2998275051a0952090cacd202e212412a81198fa20ce455d410f81d612342be84a5017215940c6810f035a4af46a2809b0c7a0484597410f831a153c07180eb091a15f425280b90aca063c0878d4503ee1604283896302920c943ff80751c3e1d5c08484e503da0ebc08c418f891a15f425280b9035e09b44dd8987013e18b410e418d81d612342be84a5017206340c7822b036e143213ac3d1021108ae5538a750c5a027410ec6491afe1f546c0418f817209b453e84fb157906364b7895912c24a944b240eb81c61a640754121893e22ba08cc9c1096e267a075c0eb031e15940c68121064205242a780e30afa04640bd810901da02a41b69448831b048496480eb20a214f41908149031e06b4071857d023204248ca94a10c5612344f1856521ea2672090c18f031a0482075c18f031a1594075827503ef153c0fb821d0a9e1a241dd8b22843b0eec4d641f784562cb2075c18d031e06bc0d689ad029209b4071857d064a046408480ea831f07dc0c7818d043a09d60a480e30afa0c9408c8109287508765518a7321fa2a620c7c18f03ef0cb4071818d0aba15f408c8aa10292414496481090a7614f48ca805f29424b8431b85a504fe07f4902418f831a038c136857d031e06dc54c82a902920c9408c8108831f15f44b0895f091a4144964926b0a7a04643158316821f159408781f7091e153c16492bd0b021ff440390430e56063c13a41f7821e153c2b287f10ffa201c821872b202e063c4e0410f8a9e043c193418d8592038c010857d03ee0cb408c821d031a4ab413f81f92a4e1b341128442831b087405481f7070a4e9c2be80e3065a04641648021031a48a40cf94a7232a14ec29f805f0e2e5284a91808d104a1bf44e18295091a0d5480e83a90691063610e80a903ee0e149d3857d01c60cb408c827704960bc48fd8347031a05cc99f418d86c2153c2ae80210afa129c24682a502c209e40c68199010e117c0fa8e111d8606046c142f1843a09fa0c6c1a10a764764a9180ed07be0624049818c84f3153c2b2875729d606b43aa9043202e278a10ec57d01c607dc196811901c6042416484df04f107de13b857d0e1e07dc14082f083ef038c1c781f7033e066c29d80c7018a01c438b9451002a01ea0fbc02101c607dc1b8857d0592046410e41f784ee15f40fb82810e1e0bc21a4c4df0afa4e9c0cf819b0a764654a9194a107ae114424687a1063f38fc2718f8c85e3196c74b8fb5035e09b40d6864f13290ac672b84e3200509de13b82f0831b52840c69104855f0aa44b0427781c60b2426f857d04ee0cb408c827902131a1c084817a84f3) (ReplayFast.packedGroup 6 0x12342be84a5000218720c5c081000205762808b7481cb0204072410d86020b4a05dc08116c902362b483790119020604085a301760434040837f0152193c25488490eae44244b640bb817604340fb822b1161043604085a301020434a23867e82b705248ce410d8102168c0864125a66609d2086c10d08be254a086c0010cb602042be84a5091a226a056c86502490206040810d02a6000405480ad1599054e0fb822b1115049695f8b4e821b00042be810d10ca0a04175410d8a120202074c001159902ee0008268810303a4000808114ba02a4000807110ca1594092837706b202ec63d87ad0eae141c5668bf50a9e240c44e818708fe1b0a05dc37710ca159405d808d0219049603888650aca0004090810b159a153c09292c9017a0a3a092c001161a02a40fc8bc907b6079c1cb412180022f92086c00101d714044ec4081815203a408680eb000204944fc8a4d12aa0f84040410d81d60004054807110ca15943c885810ffe1d5c0858acd06c2028a085c00113c503ae000854f0a9a2af2074c00101d2056452e40e981d2000481b80eb14b903a6000883f024a040c2b2879106121602072c00116f902ee000854f0a962b12058c35918f502361ac85a880030004371808d016200842bd83930152475c92687f72786417c0e3801f02ba0cac05d93c0816300040ad80b101d201c4479800102b602c40748071134606cc51140b182a606bc0d689a2811b02c40468021002e0cac05d83f4814f0d0c1f4408d8002023405384431351029e432850900020234432856501ca28ac4d48a9511ea0dd49da8b82811b0394058800101d201c4046857b088e042c08189a9024202c422d86b301ca000408680a68243116c32886e321da10cc329410d85fa0c1c33a8b828217000407480710a12111a074c0b1000240dc12c8916811b07dc0388a05128e023451340e58002056c5c540b1800202a2056c90f22110006000815b015a057c92691d7072602c48cf81f7052e1b8c072810310ca0c4c966815506e209bc18c83550cee03a42ae886681d30c349f3885a81cb142405640b18002056c056815f233e2304058800102b62aba058d1090eae1ffc11389be815b02b40ad8001021606bc057c1ad137d02b605680b106b202bc000924d091a07ec4fb89530ace089c88e87ff100e0dd43ab872b146651bca24839f062e294414e824304d63a4a056c0e50a9e056c05780b112a6287c22e849f015a062a072c0b1015e000449f878b13d102c6057815b147d02be05780e901ca4ed42a7807110ca15942bd8001091a16043ff88070eae1caca379449009203b44db8bbf016210fa074c0e50a9e01c41ac88650aca123423e899d11ea0dd49da8b5c81cb01c443283590aca00044b6878b15124ed455083750b524f9ca3281ed024102be000815b052e01c446088650af62abc4df822705821ff43ff88010fae1d5c39d8821289222440768bcf015e2d94058c1ed031e077c0a38141038e0ab2057c55d091e15ec0ad86e30182193410c827707ae2f32056c56510c9000607480af11f615ec07486e3021a00040fb830d05e6029e28481030d660c4c32080ad03ee15841c9849f073e143c28987ab0f622fac3eb873b1042159c42d80a70cd61484315847908e602f41f5911328b24824a63807c815b143c3c58b728003043405880af0af603a43718a11011a292c0728001021a02bc05880e901ca28440468a4b0ac2127c1c9857b0dc6137c18e8a1f03da02b42838a4507ae0efa056c1ed0afa1ad418b865f0c820b141ef80ad0c56174433588270e564d2c36d431d821a1e2c07440e5815e03a4072831d02061acc189878b143e216c17e82ff0cea28ca18ec0af05e10436057857b0dc6254c0fb810d05e71424000c1030d6643b4189842f086210cc904860300010436074810d0163219428482f3073621942b280af01d20a5c18e878b143e07b4058431d893e08a42c088070e560c721cdc01f015e5322179c0af0736254a0acd0b900e1043603889530f3a21e2074c6e30af603a43598313024a04348768921086648243858158821b02bc0ad8bd70a1e28fa056c1ed07b202b4179810d078d0bce62e933f0a82129ca5a40e982b6040c0578509147d02c62bd86e3271e053c995810d038e0bcc07480b1089a548a057c3930af60a5c371807104b202ba22fd03700e10e6e81b81f6814f024c05680a70736035a092c125003e01c222eca3f12a6284441e8a1e88a301c4223c0211455110e0108a95257e2c7a0adc15b0e6201c492691d70e1221549a78909104509e603892bf14210866326889704f219ac049842b0c564f442a3415b82b62154445415b82b602a414b8218887f2a844488bbc8677475c0a0857b27fa493437188c522d60d54261858d0289056e06e80710152284450f89f712a605f4108835f06761a2496580bd0a5215943aa911314aa3fd40ad8a32886b01c450f43f5a7820e8a1f4c44503250f862b2856914ad0f6e5e4927f161902de19280b70db90f66a9494a0877f54a445d43af818219e21d2c0c1042214bc295438d91b60ce4345437ba19a1044035819a8693092c0ce433981e603dc554433794ea2a340e58a64866b14cc0c943278a5a11ca18ecbf714050c6e0fb8a4a862f15ec1c642f18a022942160cbd705822e2a175c70f11ad0abe30c8b6706f6))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc19d4021800200845f08c110ada442c325884d0e4e52040009037023a0ef46004021800231c45f0401f803e005c85f8847136e05344f1401f802e0ecc4df401793be0006000801711f60082000c017004206dc0d7896d00e209640548017004206dc0d78395003e00044ad84bd10a21cac15289768003008400083950afa1c3c013401f802e00840db8071003e27740d7800112de42e4075402780e200042be9037091a196c252812e80430084013801703521f0a013c071005a009c054402d80e200b4013c7cb004d00b6010802700e20d9c00b81ad003e2774000832d2822278c4ce898106fe192c25e813d109a26dc3c6882102924b2482880bd0dee123442082570cda138c1038e46804f005c0578021802e00b40d98027004222a455780710f96005c0d988a92666040c53683850afa2a24054864b0a320a5c315832d00924e9c09e8aa102924b240bd916b294e04b42a494a080931dbc55d4021802e06cc040846506d2049408180a3143e012481b87fb004228ac50194c922d2063c343810d1465012600b81b30146287c3248125093e0da40008a4b2992157c9a3952b22d20f0c5f680930a7e047c0e38049142204d40e840a3802e06cc051903725862842051c017036621b2040c071217240dc00f81030102039408e80bd0a020004154408180e2007c85c94e480931534111402d92da26fc1b4802d12a624940fb402d80e2497c00f81b513ad009e00b810b036600042be8be5159a2974072849f08be497c0928b7d0cb6221c6018c0b094a159c081864d0e0212ac686842d1a16378a00bc08101461a940248021002e007c0ac80270e3a0dac01680010afa1404387886b1585028e04080490042005c01381d902b21c74051854f015a054c5d840ad8092008400b80270e3a26fa051c0490042005c013871d005a2aba040c049002e05642b280010102153c051835d016e0dd405640b78092008400b81d900022f22056c5a913c5028e0248021002e009c38e81208093012405180ad016e15a44d48a2b0d1221bc58f40ad81d202b205bc04901b502b6051804901b602b42a780490776268a056c1d71715028e024802d1529012602480a3015a02dc2a780bb020e219413c88c32211041e05d85090a9e15a4013868903ae127c5088a3f0b0209ec1b387fd2086405c86b8a328177254c284850f0a26442408189d713921d6425694410f2a1a0406688d2816f02b40518049005a27dc284850f0a2621940818ac3156a29eca29944101da1a041af84ad25be2a841448303108a49f2056c049014602b40fb8a4b078a254a056c1f70211028e02480810002278c52e85090159012603880bb02ba0124038801f0146075c2a781590aca009ca72849f0b021ff48219017011a2ec2051c071004e1f2c2a783bb137d0126051815d0a9e056428385010aca009c038800118162fd44f183d7093e16043ff88070eae1cac0c39449012603b499f81230d221a3431886170f9600042be870f016e0122051c15d06c2153c0ac8565005a000460189e3020e028a0aec08100e2009c3e5802d022a40ec557408d864a02320a9c37d0d3e224a084c02d13ed01260008be500922f22074c07101770d9c3d78026811b05243f18108810303a4016c027010207dc05d802d043a02342848513020615e45ca9453070e1c2c08f85ae81b700045d5408d805a020410e8001011a14242878865174643f458d408d805a020410e85090a1e040c0928b86805b00b40408153011902ee0629458811b02ec06d8081005a12b41ac830d073e1eb43c992df000207dc0af888d17920a2404640bb8176040a06dc08101b600b40a9d4bd045d036e0408001298900b6040815300590236a2982a3288100b60468569010226fc01680db1762127c28483030512040c256864924fa32cc42685790a421c9c063c47307d6215a016c08103ee009c06d80bb0206478406380c5005a514c2898bcc81b7165c04040bb8a120202046c12102a6020604080db03f61144040815d011a02ec24f81ed03f628fc5088a3306be0a240c5815d011a0204519837d0ad228fc1b4802707061b8400b82710d3e405c28085070b0221245288a450a4a0cfc1e18387001e083c29f917a83db07b417641fb811a02ec432815d0102127c81b81ed8ad208a41388580811b020404680db81b652640ae40db802e28aa046c081147e023401380db031f0da43b640db810228fc06d818b824a040a06dc08105e10236040822902ba02ec00b80db147e023448b40db810205742b480bb0646062c11482550b02200439d831b1422027406d418b804e09ec431415d8002020452e40e58f9601c205dc9530103009c12c8070804f03942b480810152009c2a7836d2211009e0c58027024a040c2848080804f000432d857d004e0392040c0810176056450d815d024a27a42a78001144219242468cb311c5057605480810176056450b8359000223da0acc86500e102ee0408a1f02b202ec2b28081015203940ae848f065a062c2a785810ffa1ffc8218757202e5124076817b02922d720c5c08115110576040899c82b30204000857d0cb60564324848d1d82129481b843482b302ec04080011442497c0ae40bb82b2020400080bb122a2a220acc081015200040c5815903da28820c5c0810152062c0c7845f03db526450b418f8316) (ReplayFast.packedGroup 6 0x76402794e9008e04dc9c180b30b361674926821b114219549d541d9809e0ffc0d0804104be093c0e340cb867a041405c8491094a35fc7e88f031e0a032c2cd90111b7e0be41038f62831f09eca56418d9b96517ca3641839a7605b46b840dd8ab24cba062cb4f0c5a300a055c3310d7100861a8804f0579000601083b3000208ac57282c1259a0bc405e80dd045a060a010c00110aa0ecc051800115ca0ecc01080ab062a031416c40ab807e00f49034021849a1ba40008ae5017a08ac96683b3004e1f340f3818e80030e141d98103002208e418d80ab05c23b4c9b9857b03b20bac0c6820f0002008417a41d9863608e408183b304aa076417882ed0d3e193c9df8505109609a43cc93470526089a0ecc2550636040c11c83b303b2087c14741d984aa02ac11c810307664b0c0f688ff0a0a08a49a381d8866b03040eb425587660e1418d8103002208e41708ed326e615ec05141d9a586076210fc8ff043e4d1c2828254815708e40818011070a0da41b8890901560cd40cf43718206004411c86850206004441192288637040c008877e831f063c3b781d681ab1244426873b01a908e611c82e1a4520e140cf85332136113c02281030022208a11cc10300220da40ab93f8804f009c17840fd884a010c90840e185c23a7c01f80e11d9225a43bb8eab1cfa190c9e480fd1c4610042138eb71056138c7608e6f04724a1415d87c71d9e3b5485085c481c300fc0708401279103861708e9f01c23adc18d8e7d040e17b41b8841f08363b0475585c1225622dc4088e2321420ff48758d4886e300fc9e4431b8c160be2070c2e11d3e017c01f80bd01c2081c3218077279239f43a38e2302be10049f9805b0636003a070c5eb06e23b041bb8e6f0b861034070437785c23a7c02f803f0c864f2415d80971c46100476a87f51d550dc61b88e6f25fa199c7674371881617ac2e180e181c21852170c03f02f2208a070c5c300be00fc2f5880f22760b84711817301c2495c3e28e7c86db05b418b4001800223c21b5c00115810d6e00094908687000445a433f800210da19ec001295d05c600081708677000493b431d80024dea18dc0011bc10c5e000903c8613000489742f58002283a179c00112610bc600089b485db00044cd42eb8002287216cc00116f10b4e0008c00858b000456442c18002273a157c0010a2d0aa6000851a854b000428a42a380021472147c00116b509e60008a9e84ef00045c0427580022eda138c001175d09be0008bc484d300044ea42598002293a12ac00116e108be0008c088453000458e42278002269a111c001145108760008b9e843300045c4421780022ea2108c0011461083e0008a5a83f700044fa41f7800229620f6c0011651076e0008b3a83b300045a141d780022b520e8c00115d106de0008aac836b000456541b380022ae20d7c001152506b6000896a83530004585418f80022bea0c6c00112a1062e0008a86830f00045f94183800227820aec0011699056600089c682a700045c941358306138c1048c60825f31a42718cf8824b021ca47412187da12247ff411f8ae2176a08ec1e71e85045e08b8a5f013a299a08bc09901362b3a088c3911cb902861a080a0821b00045b181ab150d042e1a582170d4d0426000909e820f000456581ab17c5009e000802716b504160008b0881d710b46f188de81d3356c0c08de481cb01ac78840e3883e486206dc001016e277a05dc01102064b1c962875f294e0d041ad8f1e8093004408192c700924b1205bc011020602dc2ad8029258e4b143af94a706823c7c1ad937e816f00440818c29015f000431a40ad80022d2a051c001182100a600e80110319007e0008b79182249dc376401d8022040c00f86b3206e00cc2ad91ad0052006c00e83fb094500ce00080a2803f00443f981028023004400f82591b124a1c1c781168023007c01980110dfe004400f8075014f15d4357401180e20004008801f06d202bc50080a718e2277c5e28c1106fa00cc05640af803e1f2c00840ad80022d2c58481cb0ada300431d94af013a12640718d5702c21dec82186ef09c24c3c78c40a98002076a053c105003d004600080110dd2028e31a89de8023000400f808113be304412c8033276a0e8c9268b4b0c7652bc60084a5178a004404e849905fe35fc7ce8fd11366501a040c00117c1007e04092a1003e2d4c0518081108e4a8400f802d17564b0c58f40a381024a8400f89a8810300045bc8081120a4f4c0008d8913be30045a594b91821020600f807180022e9a024c34126fd009e0008027178d00861088402803f007c01090bf0766211c5ae8b65029a2df2010c00116f2007e00f8021217e0ecc423918b08fe01241ac8377005a0a0432d8071029a4b0c5954071969e2f24326828919960e92016d18b005242ec052802d003a0fea024c2af17ca2ec480b884d0f1a1c9c16c8bcf206e0ebc599402da06e128a010c001003e0084608802d16960844024856101821d7434d869f178a0e2c0a4832502b60bd447692c1014d0126000801f004230440168b4b29723002016c0010ada1b8481b90b918023024255855105b2412c21687d9067a1c62013c76f17750086000801f004204446008001276a2f1417f91d702620e4c1bb8359052e12641cc87ab0f621e5c41087f90d364d7c32086071696)) (q (ReplayFast.packedGroup 6 0x1b6a087c47b0a4e11da03ec21b002e0e4c08992c5249a4b348eb936d017a058c087807d067e124410e410f82260e4c962821b259a058c8eb8313249a1d4405e801718ce215435984df0dd209a4094810f001e0e7c6e38dcb1b921eac0df85f50da61b3c13587871ba2374c18e82d90b7e19c432286a280fb055431f844500fa00fc8f4421b90aa02020b1c21b02c5044e56c88550226005c15681712672158404081b104560cfa0a7c1f7029e0412089cad910aa044c2bb82ad07264ff411b411382262b6442a833f002e45940b8411390aa2b6408982ad802e09a401342a18a2204f214ac4e309c2390213bce3d09ca3e5a13ac21506ce0e0c1aa425b8ab2184212bc05f024a1284990424782ae06c40fd409f813e263a113c571044d08ee05395268463192458142298c922762111c48b02790846456813c83fb45dc0fe823a841f16448d641fda2ee19943338fae83f71924326899e82a7054c74641f9892604f20ebc1d71ee107c67478e8d0cce3a2a0ebc6651eed074e1f6813c83a306940e2c17100e1061e81d821882d3057c114416384220bfc111415983fe4e4a006c00d0031054e74586651d2104f60a9813d22ea056494a932e827b04f40acc70d030d054e5e6815902a62fd20acc37902c62ad4931835d06f205641ce416382d240dc0b1416982d22ad44e48be7072a061c05b833f02b212640e28bb907161e0424e9191172a0dbc05e830d1672027439e41c586f20564931902482d30de44e4813917cd058e834903b02b3061c0b18169058e02cc25180bb02b1058e0b18169939206c45224163820600440accab5035627220a9cae7030d04f60548158824f18b424c866a824314d4a92410f821e07ec11180fb04b1043e1b5820f035d042e1f28fdb07c5033e1c89266804b20242ef8025099610c41f2402782e2005a00fc0470e120d9c3d78017004e033c99981030352074434f801e819f009c00b81a903ae0dfc99981030ada0b2419a835b0f9a1244934810f212a16f44268727115a11ec1f781f0804f00a400b8169008e0d9c9998121004e0c840dd8cc5276a41449648019017a529c8b5835b07f6006c06781e503fa095c2cd878703c220749aa9172819f4b248b594a707f6021c00d81490a7a14cc29d82f7019e45cc36081c4819f096c0678463094a10a2013c121070a05a40238367057a01cc03a87cb03f2054c1d5835b0cb6058c0138355024e042c1189172804f048403a82bd0f9605a400b807302a6196c1ad8047075600640fc813d26660e141b381d32452050415682a11b6e009a0e9c35b0cb6058c03a80730206529c26182950cee167c0f091730c561b6c3078669103a410c88580a2838b01d400b8533033205ec09684d307ae43bc8db84910935054e1c28367075a380c3f481790a7648a48c181d3048d04f6023870902d209dc9998103002e0d9c10b869f100a00648fd4121827a04840239333070a0dec384816902a6011c08183ed002e122c13b82170d3e129c80186c7038904860b481532666040c1c28cc5276a196c1ad837b094e048209ec13d198a4b240dcd16b279104f69998103002e0d9c19681b923f620e4253801903f2196c1ad84911fa63d9410383430c9604f4885933b04e905a69998103285a00640b4910b01460af6384804682d30e14426878d02d241dc00b873f0e3a0a841ad80190e3a0cec12b42a1818200620b4c71d02d10a4e8e180a084f3156c82681912642017c8c941db84f2079c0c541b7836e08641ae81ae836f0d641b081b6835b026c0d681da852300040d7428f895a15dc35989210db613dc20c84d8831b0c3c0c6428b869e4622143cf6f09c638ea13dc17111220862134cc292035097e3168aba84bb3d9c09442558e663bca127c6c7044908ee7d386631f5108e6a858afc829f02040a78311002e02bc248823a829f06c400b4109810202bc11c807102e20a2c0d88109029e16d40fb4239815e08e49da81f68473124404080af061a06c411d408982fa0dd404482ff051253bc3d585230f4508ae008846f020506ce31d833d1fa106b60d982c1013e06b20d9c09d013206ca114c38d06722a32113d0c10b15087e2f385eb0bda3d6a10ec1b11ed1086e183830d04ed083e07a821c8137026c04e8a7a83db358c0c08dee82cf388c0b38e9e83b305bc0b28e46838f16ac0b5816f1bb5071630984891ff5063e1a09348831319243268b6c82af19243268b66826f14dc8e9412b913e46b2065c4ad096a04aa059c53522c501a6282833e80631c34486401985b209ec00b8105015a006405480b3006209ec03480cb000201c4162826f03960d7c04c83011aa202e4248816108a63bfc144870901460df493e810f062e0a82065c01903ee02cc964814929860a444bd81c680d300640598031000202a41d4870903ee4d4416280a3045e02641b185530ebe0a34081826f09221a7c80b837d2102212442587570f320624076817b057a04c414382da803300640d28001058900660af8031016602a4a2f807f02e20ea41c1806900324b34572857904be099418c85ab00ef1b1c1d340698d0e00fc70d401982be01fc20080a90d0a055c3218077008600642d586c70d9a109c007849100d10066132825d038a0062018c03101670eac023c0a9002d00c613d8741002e05c40c7836504f600c41c180010196) (q (ReplayFast.packedGroup 6 0x7c404780e59dde1084072408f89c638ac2708efb05fa014426f800302c20944321925d1bb2023c34280111cca050c09b80b30b1e05dc6a780d10302093c4ab417784b604920a1c4e31c5639940f8807500a2137c0018161002e03442e68d4e811f138c71586431bb205b402884df0006017c0f881b71de6109477684c1011e20d419f819928ee176c12c408f8982014426f800302c207c4008814307f63994043808f1a9e03440c0843d002e259c0bb8964836f138c71584e11df6497479581b70cba203c0f3405183e2109c20f84231de63bbc77680511dd60db46ec81c109c6190c71541c183e2109c77980511dd6108c776841f1dde17ac0e08d371dc20db46ec803f24ae190c0af8e2b0552016c0ed41c183e20144775881321a20834154405180a237640f8841f1dde070413081f1083e3bbc025805103e63762130c4df09c60982028c1f1009601442508291067d07060f8804b00a2128419f81c11bb20a460b58e64838307c420f8eef0382012c0f9c4271de617ac2118eed007e495c770805d05c21f2486882a5097212fc0f94261a61238aa0b2ce2b02ca3992028c04b00a2129212ac16b1bb108ae02584df09c6070412a4051887207c42138ef3083e3bbc2f5822b0f7244ec02881c105c2016c02e8e2b05c63b820e0c4e109c6070477d405183e2107c777805109be138c12ac6851c5501460f884271de6107c77785eb08463bb408182e100a213746ec945306123992115c1f1084e3bcc2118eed0b820bb43db84b9097e37640f9cef9056e1e120f8c1f11dde0ab47798efd03e61b4c77541f383e23bbc1568ef304d23bb42ea8efd0d8e3bec1478161008644b477085f700ba0b3c11581f3279248bc3b28d98845707c477782ad1de609a47768efd0d8e3bec27080fd09721dcc86882af041b05bc732420b8ae243b20f8d23103e205844738ef70bfa3bcc16e8eed1386198477a41f18226090c776930d1de50396072825483d3098415441b785920bbc0db41e79036493c77c41db84c20b820e0c2e71c5506de6ef8ee080cf03240338f20836b0d7483d41a383a20a420c5c55b00223f6408141778942448207dc4fd083e04aa02ac34b28f60282025c32d005b01540bb802d230e03ec9e4402d82ee0154025810300e601d40c5802d02f2057c0d186c905a2107c8b180a70ab242c414183f303e1068e2c78ecd1bae108c18b8eb0831700b402a81770da61b2c2ba858b113e3ba41688102829b053475a82691d51042e021810a829b0ab416e8ea48097061c2b8814d0096107c05941878ae2163c2c5841f27a9055e2b88097083602cc27c414d8ae213e493785350b1504f609e828f04d23fba09ecfe50226400208ecf1704d23c3a08acd3d09c6358a086cf8304d23e3a084c2ad1efd03a608a9264805b01540bb8575230e067c1a080e90ab600b405d937e81d3043402a857502ee03a40cf838f050604240d5832b152904260bb80550aea067c1c781090656264a084c0fb02ee01548c385752792176c8b080550aea05dc8c393c90bb642fc0cf838f26d20cac08485b3134225cc31d811c821b05dc02a8575033e0e3c14180fb02ee01548c381790aea4f242ed9161217e067c1c79369033e0e3c8eb912502ae37d46b58f450302299454c81e7150103ee0bb80550aea067c1c7916b230d03a60bb80550aea067c1c79187050603a48b5805502ee461c2ba819f052e475c9e485db224a458408480fb021a19246b5410d8c76233c46581ab01362aea083c63b1ab6353c6b48d67040a08e207dc63b018a068c6b440e980aa42fc0bb8575033e0e3c9b4918723ae05e40838aef17662ac45b381e70506379407480fb007a45845ec880b2791041e02a829702ee15d40cf838f230e06e402a81770aea067c1c7918702f2176c03a91610506192489281090e823bdc083833682130d2c1a08292820f19248928df5030235aa069c10905b101561928054812b3cf41348f3a80ab0cb4040822b04de005c082839502ee475c02a81ab020e02540a68103258e1d7c05e810d03b61f3204ac01703560cac0d7405582ee475c00b8105072a0bf40b8839f036e1eac3c3809502fa01540c38216812b005c0b881af036a0ae4081875f03b622cc0c54055820a0bf400b839f0f621de439d87ab0f2e0dd40bb817905121c4405486d30d9e1b24007805505aa070462c80950f4602140694055851205dc17e815f05ae0834105813d0b8601cc02a86710d0620bc3f682a280ab39fc2728055020507060df82d503d2370c7128e21038219c42df88310d050bc67e082691f950aa620082a885db10041e642eb88020f4a152c40105490a8e20082a285c310041f8413d8c2604f216ec41302790b6e244813c8583142c09e42bd8a0604f2156c40d02790a3e204813c84f7101c09e4269880a04f2121c4150279075e0eb8f72846f1efc13d422b872a036a073c4ef01cd00861a3802081fb175407e421b87120b720d9c56d0f6905562ad904d007e415203ecad900f9044e207813c80fb01f4089885507721d3c197811300fa0ee410d874f02c615dc35984ad09ee10bc18991010c0621c41c98017015247143718155051e514412182fb0d9a19dc24884a503664dd43128fcf1ee238047ea82330936132c2f487751f79055625684f70c0610bc0aa82fb099e4b720aad1010842) (ReplayFast.packedGroup 6 0xd3402340718002013c1a9834d0492011e12b9190804f18ec01385b304aa06940798c3c804f32140b58c4e801700041a6800a8047000429f85390b1615142a1881f067e09841a6841f0846009c017800ba8da00fc011800a805f000429f85390b16150c61e8c4902de311436484f718aa1384081402781da509c0ca401f844607e44e84019a176000200bc3cf000100360e98f8e800709c410180948003005c02381f7004e000c00f807101520004162817d001a0064384933300fa040a006c00301521c2400082c5001a000c00f9333020600bc05180ad000601e413780d5202d00be001933302060cb404083ad068a00041628071017a06840cd85630262028c07080bd06c205f4144947f0d3e48540f2802f04e60b62040c385000500060008002801b000c00f833d0c7605fc0d680b9001a35a203ec0e101461e9c056400380060202038c003015201c4040807d0e12028a03ec0030102011c0fb801f285a006496180ac8007011c05483950e1e059c374820d02ee0b140d5817100e2000c13780a9072a059c023870f0dd208340bb82c503560d741c9857b02061b8c17f837528ae04e43d587ad0f621e5c3ab873b104251bc17982d3045e124403e8131028e05043fc81190d361a7435085410e0a1904335866d0c5616f4a508093036a022406b80f901e2021430f80bf0b3101f6054839507cd011e023808100fa040c0638171008e03ac1cf82c1021a04143d68793015e000c070801d02be0b1412793590199043616980c702e2011c0758047018e0e7c3d68757046e00741624105818e0712075c15f0006058a057c0eb23ae02ba075c00300fa4c22057c0af008f011c38480c702e200040d7807d0206028c47f80e1800609ba03ec07d018f06c40d282b1058901f60b3800300fa031c051927d04dd031e001815f02e2000412784ad03460b141b081d10af201f4424884d0eae1c9c0c280a304de148428f84910c920c0c14480c6816305cc74e409f9f8e03f47dd4069802e2bd403489b7013e42fc00b409f813e05fc0948195002e1c348578367119618ec70b409f8062005a034c09f00d2005c4e8933515ea02f411689d8813f005c38680b1067e0cb404f8075047502c600b9335017a00c403489d10aaa05f44d489e30dc215bc32488df01d61f643c984bb0199027e870801680d3027c03e89dd002e01a43868910813f005c57a89d6811b274404f896c80f3005c0498099213a0b12019c06100f1000e001857b290e000c00e80b0804f4ed4001c003006604340138071002e1d3c1918001011a08640e8818d02090236023810d00060524192808d259241440bd86f706b60384748410d800604340468033003e005c05180ad25860b62086c0030e9e0434162814f04a208620a7c9bd021b00040194003829e000c086807d0351000e0018032829f000c02393b50e1d000e00b8001058a07640d292cd0432007c0018f29051a09fa001c1d9002e000416281a5259a08649648321003e05249da804702060e2c0ea824d04360a2c00c869b037607740bd814f0e821aa4001811502ba041406882092101076600082c5002e0e2c0ec8149003e066c05e822f0aa64f8c05641d983ee000416281d9045e478405e8027002e068c1b094170eb6124494c41d9843206a60818505045d059e03e80ae81b707640b3401d803a036a0a7c2870d9202ee14a8276803b007405d81a8803b00040a780db003a156c02440db829e000406d414f835200040a741cb8ab60d341a3800b032106a60d480610c8620d482641a98aea461c0cf805f06824fe20aec15d0352072c10b42b1800202020e8c1d1058901e62ab807909aa2422015c5f90c363cd486281cf00550a4e7c582691f310a4601d83d484e33db41348f6e84c3161438a411184d24032015c02b0222482a12fc5712446018c578425b8d8e13da12cc7411e0a0564781425584be29ea0adcac301e603d65d080f51529034e2998535247502c604082c50d6a053c00b82550356034c03880b10f561e1c926935f02b602f4a4e41d181e6074212ac027276a26f20d7c1d1035d093e12781f7058a09460d28016849f07dc12781af03a2005a127c22f04de0b141b08505282e11643aa807d208649f4051422b9afa3af210cc1f71e42040c10c870d03ed086610c833f123a011a10cc33f03a6086406ec0dd008d0866386841105b6129c10687090c923ffc32d824d00323e32106ca5d021b07dc819833e8213043416e810882c7058c1388303043100d62e0803505d507ce2b894f683e30ac427284e11ca100f601e93c883cf079c6dc82dd1b79079e13482ad1b75076e0e981028383012c01e90c2836f06646bd82691aed066615682dd1ae905de008810282cb074c087414380860532072c7eb0fdd023e90e82a880a301440b2805102be0fe4047405183e2023c20d8eef084a3bcc2f5800300a2058415487e5227611ac1708d9908d2017477b874d1dc1023e0478d4f1cca000c028816101ca3c3401e805f0206047e04388770191039601e8e65000601440f8801713ba047c8d691af0ab604948c392c7067e449c12a408f9cca3bb4001805102c207c4068843d002e27742c780b3023e46b48d7855b139645d44b284bf13763be40d386c110660cfa001c05109be000c0b081f101ca023c1158eea811f014426f800302c2)))) (q (q (ReplayFast.packedGroup 6 0x172405f80850166018c27a800880c7012c7df80bf09be057c44f817302a2018c7048f5305520a6401b820301de1f9a03bd3990296002626f815f05521f943a58e4d00963efc05980bf010a137c0af80d304163d4c166800880db030c05f8073000a019605180b304b5004e05f8073000a028c059801300ee00d60259353014601340b980fb006a479c063828303f900d603a80a6802701cc0028137004601340ec80b303960194025815f1052004c03d92930416523c02080350186007c0b08fcf1ec23834115806c806b028c05980bf09be13dc03886c7006a0532039c05f258d011616e8fba800b012c022800480db080c2608a6880b3009c36e4045807e4d4a01acfe3023a382c6bd8299098203fc3a187e7055d00160a5802300f6109c20f804b09be057c0bd80730576016403680451f763f1c7228fcb097e0abc3f387e521421d2c1758035000a35bc8dc811f1b6901b6036807a80b301647f185cb201101662e085bf1fc9011626f80451eb23d7471b8f51097e0aa43f387e521421d2c1758035000a35748dc811f1b5d01160228fe31ca6402402c82cd097e0aa404787e7000a428417540458bda081c022407380f6061c20f84fd084e012c26f815f00e6025c7e38e53016201b47ac40b18406016416680e513b607ac2f8824d23ce401a04bc187083e13f4011804b02be01b404b8fbb1e9a00ec10285ed037a1b047e54097817e137c89282090b86087c0224073883e109c02584df02be3c5c7808e2d02263b94036c0e300d9019605f80af01c212b403283d103f202c403d4023817e008c0708065012d008e02180230bc616540d14023817e010c1078b9701fa008c78b8423009a419c0b04023972e0f240258023013e01cc211804d1f8a199c7e44073817e010c1074023817e010c107802301fa02fc5cb804b00e6108c0bf8157016612cc0b9815100c60b0c8048e0b026a3d62011c0fd017e2e5c021804b09be057c2e182090426430c97c817b08460aa405987ed00c620540118152842702fc5cb804302e608040598423041f004c9e4834882a73d646f48ee5193a437415441358532080c40c4045808a0aa2089c3b701cb0394154401b8036090c09a401b80360a3c0898fe28037054c7f440138026006c03d41ef83de09a416e8e0a83df38241568e0683af37f41348dfe82f30ab47dd415384d23fea09ac2ad05ba3f82096c07920d904ae241849113a1034625681f8809b038410780a3039605cc09586c1009a05cc0bc80bf007e21dc0ce81ef294e04b2026c13501c2083c0268213017e05cc051812b0d82034c0bc807907e618ec0da84570bba08fc3a99239033a02f40eb8153042e35940688fa11f3e3e0425f823083af075c0a982231aca034410d422393a2120c10dc6291f35085e4e88975045a260a109c0a30d8e02cc419420f80964d4a026c04d0f7501c6107828f00e1083e7de82691f89073e0e7828f02263dfa0e7cf8d04d23e02015c5d3039e1b62000c02b0001082e12f8000806700cc0004187830e0002085c10b0001055e0ab80008317062c00040fb81f60002100caf1000107e692a800083ef082c00041f383e60002033c067000107963cf800082ab055400041dda14600020ecd24300010756310800083a3089c0004121824200020e5c2e90001071612e8000837709e400041b5a0ea0002095c12b000106be2c38000835b2bd400041a995b60002018c0310001068e1078000816702cc0004137826e0002053c0a70001066e3818000832b211c0004193903e00020c8c8690001063624e800082ff176c000417591fa00020b8d32f000105a62eb800082cf13cc0004163917a00020aec9070001053ea8780008293540c00041479e4200020a0d505000104fe99a8000826b46b4000412f9e3e000208ccfd9000104367b38000820b49c400040f9a17e0002079d079000103c68c3800081d7462c00040e1a35e000206bc80b000103562c88000819f458c00040cda34a0002063d175000102fe2b88000815f155c00040ad8aea0002054c4a10001029638380008147163c00040898b160002042c589000102062c1800080fb156c00040798ab20002038c1131f7501a60348eb304d23a9a034c28f02263a92027c35d0555011e0678000804f1c34000400b800214fc29c858b0a8a150c40f802700164dfc1a69190808b434c1094027800214e400581910326011405281ca804301a44ab400b8016012c000800b0a7e15142a185390b1609841a6802108464dc4a134021800214fc2a285430a72162c13086e50dce185c005834d083e108c03a8021004e1b6c02392c50205011e023804f15c215fc2db817309c605d4464404f84020b2c92e8134808f22fc66d8ceb025e347414d925d097e17bc65a4027800214fc29c858b0e1a1b0429f854309ee040c00080a7050610ea010c53f069a4dc4010400b8a7e0d340058027004200fc46e804f06a21a5415f402f84aa06944654027800214fc2a285430a72162c13084230016013c1a8945f296e0adc2698252804717b4109400b8002008c2a285430a7e14e42c5881f067e098402783530dca1b8c20f84230016509c013807129623f740238241005e04fc61e8c89056a321c14f8454805f000429f85390b1606c40d2802f0afe1c34546402f800214fc29c858b075605a401740478002) (ReplayFast.packedGroup 6 0x404080dd05060f2c0238285042a088401a81770206016c025860f00f210e403893c9007a05c430681230d9a01b415e807303ae014474c81811ad901b615e80f901ba01b45eb407381f2016c02580dd04d20af403940718152000406e828500b601c40e0818e810303741428453138625a40c7807080bb039406e828501ea08f409b81dc800703f4004805b00960384009801b08fe000c02a805d0412081c772827b1dc5017608e82031eb209a47a9405581ba027c141405195222aa40748ac4801303f4004402586ba2a82004d131001201fa011d3eb244d007e0658200802302a4067400d8142000e02d802500060144006804b00ba107c0118011003d008e7c78def06da3dfa008c05b004a000c028811b001a01d40af80111f0637cc26080230fce0a8a011c03921421d0c17585bb0b9e171c7798fa703c24bdc14b80ff1acd0046270801100b600940018051023600b4006807500aa37b47c4925d1e76081c05380ad00464edc6b0818114d9008e1c981970cb6008c6d8405580a2138402d802d001a057c1b68df924ba379469b881321a20a8c25f8df70d8237ea028c04b0006016c012815f00a90096006842308363e3403a8043004a040a021c04b00b64d4a012c4df09c23e8c07c80cf036a07fc06a400d8006014401a8103012a44c40068003006a44c4084844908a6270c021817700f2012c02d82ad19863dbc6f78f91005a04540f68f990102064c01280a3098e3b9a051c04b00061b6a012c0e7022600943008f92804b330c0128f95053a2a5204ac04b0006016c059805c80a3012c001805b00a2128c7cd805d055a010c1f28f8d0b360fda028c00300b6001408583eb0211000e02d804b0006007e9a981028007028c00180d3003d000e26f8ee9000602ec1e5831e8007028c02d804b01c2028c26f8ee900063dfc2708f890d8e0a4a001c0f9014609a426f8ee909ce025427384df1dd23a2402580a304e2073c030801100b60f2c03d81c11f2e01040f682cf00a2000c53140a389be3ba421380a11f1a138405186c71f45039621280b281a7109416d40a1825611fc058401f88fe007c0e780351dd101767c08f9b1ee20db46f8405b82e600b202acf6d1ee60c5c6f5402d805a02b40bf80f10c0a06e2016c0f1015a067c1a0802d00fa00a49bf402d805a012c0bd803f279203c2016c0dd23ae012c0bd80f1024a02b4302819f01f20a0c9b49125005a137c0798054805b00b40af810301f6001436383eb00b607a41708647043e3ea202dc05d00b638d202ad36901ba0a0c025805502b2034c1a080a1048a3cbc1f982bb29e1034e12c811e80ab4da406e8283007e012c02a80e5020e0e8406940f3820600b477486c7022d039615d86db03fe078202fcb6517ca2f3c3b789be805b00b40568604805b05c4078805f015a067c1a080f926d2475c06e8283005a03cc081818b00f20494051817b2526107c213811703fe1b7c15d8245044a034c072411781ba0a0c05d40f3800a04641f5863281bb031c07980dd00ea045c1b380a704fd045e01394aa81bb128c05cc02701b9008605c863b0472008408b8d791b0a35c41b68d3a826b105c8b7411f844a034c083411b9b923a341b68e868227044c05793191872108c04241159d120ab474641139872046c19580e08223051c8eb8605048d03f6056817e813718ec0c1802f011e34e204cc1bb007e3c2437d80f0811b023407e809b01322aea07ec08d01362cf2005c347001503de03c808881eb04dc0ec40ef854a424c17540e584fa0452071ce5305ba392a070c0432185034e08b8970817f11fc05140b38162015c05780ce816301e4067409f84ca058a04bc19d033e0e3c8b5408f81ea0a5c07b815a80ef01dc4fe81a5003a299203bc01d035606c44f24071850a119c141405380a6037c39083d4804711c47c3401591064c8400a81548027008c009405586820152032c0c7020601940bb8071016601da038c01f03a60af4032801b015a41445eb806909ce3d5c36986c700e2400c16789b103562a7203bc01b015e098a032c33f0582040c05f807700ca006a031c0bf00c501de05f805700c702bc26a400f80c6128c03c81710da61b340318081008a0a140148221050617e42fd935f0946003c2d3860f20a20e3c053875f033e077c9e0810301fa051411981d30ebe040c05381df087205cc15e8bd700e608c44be8a6903561182039cbd700da0bc404f8f01027637fa036c30b060a2dfa031c045001e17fc2fd85a7014602cc8b781030d9a1b4c1418285015a033c1c780a7019a01e40cf93c101fa007c0a28071027a08cc0b9816103ea2b8410184e11ead01160138063018d003e03f800f008a01b4021804b21861344406406d80fe003c02280810da6001c8db8449008603f426490c2809b0b04081400f808a128c2fd807f0bf201349af803502ee037436680270206003c14182bd014e077c311822903561924562406381ba128a026c1111fed011616d85fb200609a47f880fd1aa6059c081806103e100d605f817f0011008e01182691f7d00260a5800507d60024937817b007e4f24963402387d609ec0bc40098012028a009c0451f8d002608c8079094500160048073000a004c3078034802701cc00280b3058d00260398005026e008c02681d9002601b47f18fe9003e01347f980771e1e)) (q (ReplayFast.packedGroup 6 0x300a013c65b004e0624748402380160a0c056800502fe058c05e826b0042066c601401f80ea0034053828280070d7400f820d008644c40018079015e128c02b8068800702b4002800d008644c401680f90142002c0828089010a128c001814d0286114c22480a704960a045af8091073a02f4394400380b600dc00786cd01c23c8c0e082b50be6000c581401f8142057c00f84a300f20414056800502be008c3028163017a087406c83070e721d5c474802f259a0132017c0ad00662f02011c0ad000a057c1ae85e5034206741b9838b00660e743d687b10eae1cec47480d901822dd200fc0ad006e0334011801e804b009441d80ad0142002c017817f000a00c405e80c102c62d92018c0050c92036439b90430fae49f41088267176100be00286490ade1ba402f8bcf02c602f405540258052009407c8aa128122144395931f14d90096002802913ee43f4a04903b14f62134428833306b21e34395929f152a409454481c3004900a60058aae804f1e9400281391599001600589bf000a00a44ce4005804e001419f8031008627744eb80a700ea0af2014c02713a210b4002833f0062010c4ee89d7005225b42aa817d005e21fc32681b313c649348eb80bd02620a9c4c04031804e001419f81a913c600bc08989a905fe00a443f89d1281208b445c80bd02c62672014c07d00520122002c02713a200144db816913c600c44b681e52546263a018c005136e05a44f183790062275c01389d10fa607244d48735131d001601889d702be009c4e882c906ea00d443f896d034e15543e9826d13521eac3d6869520861d5c0c280ed0292277480b813313c602943428004806b00c44eb819513c6057c9a389a911fe040c0458062806300c447487570f5a069c1ae826d136e05a49e789e2806300744b6402f81f226da013c03913c600ec01e803f008a011c0568035000e00c405e8163004e06744db9409109a1c9c4258725005e254a023c04f006900fe01e803b007e011634c8098807f00d441d896c807b02b406b803a80630b6c1bc803f0062040c21581f68077011401a803d259a011c022803d259a00ec81b803513c61ab44c7403b806a00ec027c1a712d900ee01a803b008f0c1c4db403b815a05fc01a89e3054200ea022c03d0086254a01ec9dd006a03f4022882d03f600f42b686f1109621343928727015a277401a82db007e02f416082bd129e0674013802f1361011607e8045007b00f44ee4045815a277401a8079010a058c23f80bd007f074ca048649109a1c9c087403d857a276201dc9670452013a01cc079020900d600589be80630b6c3be402f8c9215bc098814b13ba1a7c16d81d3064e13a2013c0f902d220b44a28a5d0c9602b48fe884d02fe0e2c966872705b6068408180bd02c900860d58880803703745eb401181ba02da005c0ad01ba009c0c88011006e0c8c19481d5067e006c063813f028e0e140d693fd00160714769890905be019c05a803504ea0234017401b815a0374013819100220ca40188129006e075419f801b0072407c31d8020805f18ec69c802f1a7500e60188035815a03740088329004e064401b81d5011e0cfa018c0ad002200dc01381af006247142dc86c5082e053a018c0ad095a009c0d780af00220ca401b819101ba190c43380d10d8a04d2008c0ad004e043400840219bae00bc70b4011815a009c0c880dd0062004400dc0dd276604fa008c035004e1b7c01c85e1015a009c47580350dbe01140ea801b0022064425980390b361d4c0e380208073009c1c18035182e0f7201ac045084e031a018d3eb09b9006e056802701ba006a008c0dd00fe004401386bb00b200c409080c303e500c601380110d76016420e81d0802302b40088381004e064406e813f017206b401883b1038a0d9ca1a808d0135007e6e7816d1d35002600484a2803703dc19f401181ba0862002c0051cb600440618e54802302fc72c801b0152004401a81da802302fc72c80110035001605f8e59003602a416e82ad1c9e395427f80050da1006e05f8e590072396c01e8423083e393c72a85c10bd6006c719803b003e397c25f81bd01de082410284e11c9238e41728e60803f02fc72c803d0846393c00d8e33007600e472d841f1caa170400f8dc509820db472480ef09c21b14730401f803638cc01e80bf1cb2107c72a84231c9e00e472d803f00b60cfc92b8e39040a00ec2f585c122561d8440882972142007c17585050205006e0238e5f076a392400d8051067d011e00d833f008e37140b58e2880a305bc71440478072006c340945f008e078c15986de808f02fc72c803d08461a040a0401b817e396401e84231c9e00e472d815f00b6006a01ec0bf0946396201cc0bf1602396200dc3171b89004e01b80130036016c03f4037809601fa00dc01b0212011401b81ef02060af40e98fe3007204742e7803d0ed6437c38f8290807b0a642c9862e80733f8c01c8fdf08ae01047ac9005050a4d8403d81bf0b8e08d40f38061036e020c071844100a500de17e951503de0b741568037007a3c2a01bc2ad02060af464e8299006e1da43a2810101be038c030814d01fe4bc40cc403d80820732004c00901620046054807e801301e4008800380060104025805b2185000e001800901f2139a004c00d0006002402e80a90002003c79140018152) (q (ReplayFast.packedGroup 4 0x3840208013001e186c791802b0ba6136400a84a3000200640d582bd0035006615e8a68802b05d403240098006012c00e80ad006e05fc00a833e800f02b4002800b001200dc0bf8007033a067c302806b01920d04043812f005a005e19f81b1034a2aba003c0ad001200dc0bf800700960cfa004c0170012001e003801501d6107c2514015800a06940d88028800f02b400281a5001606c40af807902fe0224042841109da064c2258aaf015a05fc003841109da04b40378079010a195c00a4009802e002c004833f0086007c8984009815a0014005807902fe0214208814b001201da00bc0ad005a025c0ce8017067e05fc37d4017815a449408880da8007000c0028011002e008419f4017803201f408280a10016008c01280050ade192402f8bcf002e058c2168b33017a11e43d48126804b008c00c8025000a1dbc1bc903b28121ae41ab8851017a06343958163204a2d72012d03b28120d5c428818d098a2ef200cc00500fa041400880a1001608340118be518060014012801903ca005c0498bc916fa0c1c1e04025800a031431d8b4f1d1e02741408d472376058a011c005002200860ae809880070094001800b00422f92001c02500062b34010c00b014a3d2474b4003815a0014012800302fe02840118e97014a009c0b180bd0042) (ReplayFast.packedGroup 1 0x18001015a0014005801d00fe05fc00b40018012000c005805b003e070400380050016007c006805b0086040c00890c300aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32996 : (runProg 6 (evenMask 217) (s32996,get4 s32996 0) p32996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h39 h44 h56 h62 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,Z7773,(R u1 Z3 1)⟩,⟨Z988,(R Z4947 u84 84),Z988,Z988⟩,⟨Z1818,(R (R Z5809 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z7240,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),Z4078,(R (R (R u68 Z193 68) u72 72) u84 84),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5104,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z2032 39),(R Z6320 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2946,(R Z7421 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z483,Z4536,Z483,Z483⟩,⟨Z1415,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1415,Z1415⟩,⟨(R u44 Z2243 44),Z6596,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3260,Z7513,Z3260,Z3260⟩⟩,⟨⟨Z682,(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126),Z682,Z682⟩,⟨(R u93 Z1580 93),Z5593,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2459 u64 64),Z7012,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3531,(R Z7644 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,Z7844,(R u65 Z27 65)⟩,⟨Z1095,Z4978,Z1095,Z1095⟩,⟨(R u68 Z1854 68),Z6084,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2708 113),(R Z7301 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z269,Z4167,Z269,Z269⟩,⟨Z1328,(R (R Z5136 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2067,Z6384,Z2067,Z2067⟩,⟨Z3019,(R Z7442 u80 80),Z3019,Z3019⟩⟩,⟨⟨Z504,Z4652,Z504,Z504⟩,⟨Z1445,Z5442,Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R Z6672 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R Z7538 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4826 u72 72),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5636 u62 62) u126 126),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z7087,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3585,(R Z7664 u24 24),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3868,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1142,Z5011,Z1142,Z1142⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨Z2787,(R Z7341 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u39 Z310 39),(R Z4292 u84 84),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1356,Z5173,Z1356,Z1356⟩,⟨(R u44 Z2151 44),(R Z6456 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3079 124),(R Z7464 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4735 u72 72) u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1484 93),Z5488,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z6933 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,(R Z7572 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4858 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5692,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z7165,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,Z7694,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4011 u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,(R Z5075 u84 84),Z1178,Z1178⟩,⟨Z1973,Z6252,Z1973,Z1973⟩,⟨(R u56 Z2841 56),(R Z7397 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1392,Z1392⟩,⟨(R u44 Z2197 44),Z6524,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7489 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z568,(R Z4757 u72 72),Z568,Z568⟩,⟨(R u29 Z1506 29),Z5535,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),(R Z6972 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3470,Z7606,Z3470,Z3470⟩⟩,⟨⟨(R Z933 u84 84),(R Z4897 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R (R Z5745 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z7210,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3718,Z7733,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,Z7784,(R u1 Z9 1)⟩,⟨Z1004,Z4955,Z1004,Z1004⟩,⟨(R u44 Z1823 44),(R (R Z5845 u62 62) u126 126),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),Z7251,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R (R Z5113 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6340 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2970 u60 60),(R (R Z7425 u24 24) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,Z4550,Z489,Z489⟩,⟨Z1421,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1421,Z1421⟩,⟨(R u44 Z2249 44),Z6612,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3297 124),(R Z7521 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z696,(R Z4803 u72 72),Z696,Z696⟩,⟨(R u93 Z1590 93),Z5603,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7039,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3538,(R Z7650 u24 24),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1119 u24 24),Z4986,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1865 u108 108),Z6108,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,(R (R Z7306 u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z283,(R (R Z4182 u62 62) u126 126),Z283,Z283⟩,⟨Z1337,Z5141,Z1337,Z1337⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6400 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z3024 u60 60),(R Z7447 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z508,(R (R Z4686 u62 62) u126 126),Z508,Z508⟩,⟨(R u124 Z1452 124),Z5449,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2304 45),(R Z6688 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3337,Z7543,Z3337,Z3337⟩⟩,⟨⟨Z790,(R (R (R Z4836 u62 62) u72 72) u126 126),Z790,Z790⟩,⟨Z1647,Z5646,Z1647,Z1647⟩,⟨(R u113 Z2513 113),Z7092,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R Z7674 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,Z5024,Z1146,Z1146⟩,⟨Z1951,Z6200,Z1951,Z1951⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7352 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4310 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,(R (R Z5185 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2171,(R Z6476 u24 24),Z2171,Z2171⟩,⟨(R u124 Z3085 124),(R Z7475 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4739 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1489 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z6942 u80 80),Z2329,Z2329⟩,⟨Z3420,(R Z7576 u24 24),Z3420,Z3420⟩⟩,⟨⟨Z883,(R (R (R Z4866 u62 62) u72 72) u126 126),Z883,Z883⟩,⟨Z1712,(R (R Z5707 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R (R Z7190 u24 24) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3647,Z7700,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1183,(R Z5081 u84 84),Z1183,Z1183⟩,⟨(R u39 Z1983 39),Z6272,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7402 u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4450,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z5358 u84 84),Z1400,Z1400⟩,⟨Z2215,Z6540,Z2215,Z2215⟩,⟨Z3211,Z7497,Z3211,Z3211⟩⟩,⟨⟨Z577,(R Z4762 u72 72),Z577,Z577⟩,⟨(R u93 Z1529 93),Z5545,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),(R Z6977 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3493,(R Z7629 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z944,Z4907,Z944,Z944⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z7218,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3727,Z7742,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,Z7803,(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),(R (R Z4964 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z5868 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u56 Z2635 56),Z7269,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R Z244 u77 77),Z4118,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1292 93),Z5120,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R (R Z6348 u64 64) u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2986 124),(R (R Z7430 u24 24) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z496,(R (R Z4584 u62 62) u126 126),Z496,Z496⟩,⟨Z1430,Z5424,Z1430,Z1430⟩,⟨(R u44 Z2257 44),Z6620,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3317,Z7527,Z3317,Z3317⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4812 u72 72),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),Z5611,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7071 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3563,(R Z7655 u24 24),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,Z4997,Z1125,Z1125⟩,⟨(R u109 Z1905 109),Z6136,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z7316,Z2770,Z2770⟩⟩,⟨⟨Z293,(R Z4262 u84 84),Z293,Z293⟩,⟨Z1345,Z5147,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z6416,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3030 124),(R (R Z7452 u64 64) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z512,(R (R Z4701 u62 62) u126 126),Z512,Z512⟩,⟨(R u29 Z1468 29),Z5457,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),Z6704,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3376,Z7558,Z3376,Z3376⟩⟩,⟨⟨Z794,(R Z4842 u72 72),Z794,Z794⟩,⟨(R Z1655 u80 80),(R (R Z5661 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),(R Z7108 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R Z7680 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1167,(R (R Z5040 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1962,Z6220,Z1962,Z1962⟩,⟨Z2828,Z7362,Z2828,Z2828⟩⟩,⟨⟨Z368,Z4348,Z368,Z368⟩,⟨Z1370,(R Z5320 u84 84),Z1370,Z1370⟩,⟨Z2182,(R Z6488 u24 24),Z2182,Z2182⟩,⟨(R u124 Z3093 124),(R Z7481 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z548,(R Z4746 u72 72),Z548,Z548⟩,⟨(R u93 Z1495 93),Z5516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6948,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3430,Z7588,Z3430,Z3430⟩⟩,⟨⟨Z906,(R (R (R Z4874 u62 62) u72 72) u126 126),Z906,Z906⟩,⟨Z1735,Z5724,Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z7196 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,Z7707,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z5089,Z1193,Z1193⟩,⟨(R u39 Z1996 39),Z6288,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2895 49),(R Z7409 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,Z4471,Z465,Z465⟩,⟨Z1407,(R Z5373 u84 84),Z1407,Z1407⟩,⟨Z2232,Z6560,Z2232,Z2232⟩,⟨(R Z3235 u64 64),(R Z7504 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4784 u72 72) u84 84),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1552 u126 126),Z5567,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),Z6987,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R Z7635 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z960,Z4911,Z960,Z960⟩,⟨Z1789,Z5778,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z7230 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3733,Z7746,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R Z7811 u64 64),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4972,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z6060,Z1847,Z1847⟩,⟨(R u124 Z2668 124),(R Z7293 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z261,Z4146,Z261,Z261⟩,⟨Z1321,Z5127,Z1321,Z1321⟩,⟨(R u56 Z2046 56),Z6364,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2997 u126 126),(R Z7434 u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z500,(R (R Z4615 u62 62) u126 126),Z500,Z500⟩,⟨(R Z1439 u60 60),Z5434,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6656,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3323,Z7534,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z768 79),(R Z4819 u72 72),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5623 u62 62) u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7083 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,(R (R Z7659 u24 24) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1135,Z5005,Z1135,Z1135⟩,⟨Z1924,Z6156,Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R Z7331 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4280 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1350,Z5160,Z1350,Z1350⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,⟨(R u124 Z3034 124),(R Z7459 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z535 u15 15),(R (R Z4730 u62 62) u126 126),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u29 Z1476 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),(R Z6902 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3393,(R Z7567 u24 24),Z3393,Z3393⟩⟩,⟨⟨(R Z799 u15 15),(R Z4848 u72 72),(R Z799 u15 15),(R Z799 u15 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5670 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z7128,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R (R Z7687 u24 24) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3998 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),(R (R Z5049 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1968,(R Z6235 u80 80),Z1968,Z1968⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7376 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R (R Z4364 u62 62) u126 126),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1382,(R Z5342 u84 84),Z1382,Z1382⟩,⟨(R Z2186 u108 108),Z6504,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7485 u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4753 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1501 29),Z5525,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6955,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,Z7599,Z3454,Z3454⟩⟩,⟨⟨Z927,(R Z4888 u72 72),Z927,Z927⟩,⟨Z1751,Z5737,Z1751,Z1751⟩,⟨(R u113 Z2553 113),(R Z7203 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,Z7725,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4062,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1200,Z5095,Z1200,Z1200⟩,⟨(R u39 Z2001 39),(R (R Z6303 u24 24) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2933 113),(R Z7415 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z476,(R (R Z4508 u62 62) u126 126),Z476,Z476⟩,⟨Z1411,(R Z5383 u84 84),Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z6580,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3246,(R Z7509 u24 24),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4789 u72 72) u84 84),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1557 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6996,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3512,(R Z7640 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R Z983 u84 84),Z4920,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5800 u62 62) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R Z7236 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3741,(R Z7767 u64 64),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7774,(R u1 Z4 1)⟩,⟨Z991,(R (R (R Z4950 u62 62) u84 84) u126 126),Z991,Z991⟩,⟨Z1819,(R (R Z5816 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z7242,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4083,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5106,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6328 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7422 u64 64) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z485,(R (R Z4546 u62 62) u126 126),Z485,Z485⟩,⟨Z1416,(R Z5402 u84 84),Z1416,Z1416⟩,⟨(R u44 Z2244 44),(R Z6599 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3261,Z7514,Z3261,Z3261⟩⟩,⟨⟨Z692,(R (R Z4798 u72 72) u84 84),Z692,Z692⟩,⟨(R u93 Z1581 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,Z7013,Z2469,Z2469⟩,⟨Z3533,(R Z7646 u24 24),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7846,(R u65 Z28 65)⟩,⟨Z1114,Z4980,Z1114,Z1114⟩,⟨(R u68 Z1857 68),Z6088,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2714 113),(R Z7303 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z4168,Z270,Z270⟩,⟨Z1330,Z5137,Z1330,Z1330⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6388,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z3020 u60 60),(R (R Z7443 u64 64) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z505,(R (R Z4666 u62 62) u126 126),Z505,Z505⟩,⟨(R u124 Z1446 124),Z5443,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2300 45),Z6676,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,Z7540,Z3328,Z3328⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4827 u72 72),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1639,Z5637,Z1639,Z1639⟩,⟨(R u113 Z2510 113),Z7089,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R Z7665 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1143,Z5014,Z1143,Z1143⟩,⟨Z1945,(R Z6188 u24 24),Z1945,Z1945⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7342 u24 24) u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4294 u84 84),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1357,(R (R Z5176 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u44 Z2152 44),(R Z6460 u24 24),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3080 124),(R Z7465 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z541,(R Z4736 u72 72),Z541,Z541⟩,⟨(R u93 Z1485 93),Z5489,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z6935 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R Z7573 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5696 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7173 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,(R Z7696 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4012 u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,(R Z5076 u84 84),Z1179,Z1179⟩,⟨Z1974,Z6256,Z1974,Z1974⟩,⟨(R u56 Z2843 56),(R Z7398 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z5353 u84 84),Z1394,Z1394⟩,⟨(R u44 Z2198 44),Z6528,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7491,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4758 u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1508 29),Z5537,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R Z6973 u24 24),Z2382,Z2382⟩,⟨Z3471,Z7607,Z3471,Z3471⟩⟩,⟨⟨Z934,(R (R (R Z4903 u62 62) u72 72) u126 126),Z934,Z934⟩,⟨Z1760,Z5746,Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z7211,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3719,Z7735,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3767,Z7789,(R u1 Z11 1)⟩,⟨(R (R Z1010 u4 4) u24 24),Z4957,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨Z1824,(R (R Z5852 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z7259,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4114 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5114,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2037 39),(R Z6341 u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7426 u24 24) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z491,Z4551,Z491,Z491⟩,⟨Z1424,(R Z5411 u84 84),Z1424,Z1424⟩,⟨(R u44 Z2251 44),Z6613,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3300,Z7522,Z3300,Z3300⟩⟩,⟨⟨Z714,(R Z4804 u72 72),Z714,Z714⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5606 u62 62) u126 126),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7054,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3539,(R (R Z7651 u24 24) u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1121 u24 24),(R (R Z4989 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,Z6116,Z1871,Z1871⟩,⟨Z2734,(R Z7308 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z290,(R (R Z4183 u62 62) u126 126),Z290,Z290⟩,⟨Z1341,Z5142,Z1341,Z1341⟩,⟨(R u45 Z2084 45),(R Z6404 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3026 124),(R Z7449 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z509,(R (R Z4687 u62 62) u126 126),Z509,Z509⟩,⟨(R u124 Z1455 124),(R (R Z5452 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2305 45),Z6692,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,Z7544,Z3339,Z3339⟩⟩,⟨⟨Z791,(R Z4837 u72 72),Z791,Z791⟩,⟨Z1650,(R (R Z5652 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2514 113),Z7093,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R Z7675 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1147,(R (R Z5027 u62 62) u126 126),Z1147,Z1147⟩,⟨Z1954,Z6204,Z1954,Z1954⟩,⟨(R u56 Z2796 56),Z7353,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z355,(R Z4312 u84 84),Z355,Z355⟩,⟨Z1362,Z5186,Z1362,Z1362⟩,⟨Z2179,(R Z6479 u24 24),Z2179,Z2179⟩,⟨(R u124 Z3087 124),(R Z7477 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4740 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1490 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z6944 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,(R (R Z7577 u24 24) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z894,(R Z4869 u72 72),Z894,Z894⟩,⟨Z1723,Z5710,Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R Z7191 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3649,Z7702,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4030 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1184,(R Z5083 u84 84),Z1184,Z1184⟩,⟨(R u39 Z1984 39),Z6276,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7403 u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4462 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1402,(R Z5368 u84 84),Z1402,Z1402⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,⟨(R Z3232 u64 64),(R Z7501 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4763 u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1531 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6978 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3495,(R Z7631 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z957,Z4908,Z957,Z957⟩,⟨Z1765,(R (R Z5772 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z7227 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3729,Z7743,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,Z7808,(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),Z4965,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1832 44),Z6036,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2647 56),(R Z7271 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z247,(R Z4126 u84 84),Z247,Z247⟩,⟨(R u93 Z1293 93),Z5122,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2042 56),Z6352,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2987 124),(R (R Z7431 u24 24) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z497,Z4587,Z497,Z497⟩,⟨(R Z1436 u60 60),(R (R Z5429 u62 62) u126 126),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u44 Z2260 44),Z6624,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3318,(R Z7530 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4813 u72 72),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5612,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2492 49),(R Z7078 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3564,(R Z7656 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3852,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1132,(R (R Z5000 u62 62) u126 126),Z1132,Z1132⟩,⟨(R u109 Z1906 109),Z6140,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z7319 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z294 u72 72),(R Z4266 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1347,Z5150,Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6420,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),(R Z7453 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z522,(R (R Z4702 u62 62) u126 126),Z522,Z522⟩,⟨(R u29 Z1470 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z6708 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3382,Z7559,Z3382,Z3382⟩⟩,⟨⟨Z795,(R Z4843 u72 72),Z795,Z795⟩,⟨(R Z1656 u80 80),Z5662,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2518 113),(R Z7114 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R (R Z7681 u24 24) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3974 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1169 u24 24),Z5042,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1963,Z6224,Z1963,Z1963⟩,⟨Z2831,Z7364,Z2831,Z2831⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4350,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1375,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1375,Z1375⟩,⟨(R Z2183 u108 108),(R (R Z6492 u24 24) u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3096 124),(R (R Z7482 u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4749 u62 62) u72 72) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1497 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6950,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3434,Z7591,Z3434,Z3434⟩⟩,⟨⟨Z907,(R Z4875 u72 72),Z907,Z907⟩,⟨Z1736,Z5732,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z7199 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3675,Z7708,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4047 u72 72),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1195,Z5090,Z1195,Z1195⟩,⟨(R u39 Z1998 39),(R Z6292 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2921 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z4475,Z471,Z471⟩,⟨Z1408,(R Z5375 u84 84),Z1408,Z1408⟩,⟨Z2233,Z6564,Z2233,Z2233⟩,⟨Z3237,(R Z7506 u24 24),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4786 u72 72) u84 84),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1553,(R (R Z5570 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z6991 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3503,(R Z7637 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z962,Z4912,Z962,Z962⟩,⟨Z1799,(R (R Z5781 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R Z7232 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3735,Z7754,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7814 u64 64),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4973,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1848 68),Z6068,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7296 u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z262,Z4155,Z262,Z262⟩,⟨Z1322,Z5129,Z1322,Z1322⟩,⟨(R u56 Z2047 56),Z6368,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,(R Z7436 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z501,(R (R Z4616 u62 62) u126 126),Z501,Z501⟩,⟨Z1440,Z5436,Z1440,Z1440⟩,⟨(R (R u44 Z2267 44) u60 60),Z6660,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3324,Z7535,Z3324,Z3324⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4821 u72 72),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1629 u64 64),Z5624,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2506 113),Z7084,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3577,(R Z7661 u24 24),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3857,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1136,Z5006,Z1136,Z1136⟩,⟨Z1936,(R Z6168 u64 64),Z1936,Z1936⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7332 u24 24),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4286 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1353,(R (R Z5163 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u44 Z2139 44),Z6444,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 Z3035 124),(R (R Z7460 u64 64) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z536,(R (R Z4731 u62 62) u126 126),Z536,Z536⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z6912,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,(R Z7568 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R Z802 u15 15),(R Z4850 u72 72),(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z7131,Z2522,Z2522⟩,⟨Z3633,Z7688,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4002 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),Z5050,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1969,Z6240,Z1969,Z1969⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7387 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4378,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1383,(R Z5343 u84 84),Z1383,Z1383⟩,⟨Z2187,Z6512,Z2187,Z2187⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7486 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4754 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1502 29),Z5527,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R Z6959 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,Z7601,Z3455,Z3455⟩⟩,⟨⟨Z928,(R Z4889 u72 72),Z928,Z928⟩,⟨Z1752,Z5738,Z1752,Z1752⟩,⟨(R u113 Z2554 113),Z7204,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,(R Z7726 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z4066,(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1229,(R (R Z5100 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u39 Z2002 39),(R Z6308 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2934 113),(R Z7417 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4527,Z478,Z478⟩,⟨Z1412,(R Z5385 u84 84),Z1412,Z1412⟩,⟨(R Z2238 u108 108),Z6584,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3254,(R Z7510 u24 24),Z3254,Z3254⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4790 u72 72) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1564 29),Z5580,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7003,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3527,(R Z7641 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R Z984 u84 84),(R Z4937 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1814 u103 103),Z5801,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3756,Z7770,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7782,(R u1 Z5 1)⟩,⟨Z993,Z4953,Z993,Z993⟩,⟨(R u44 Z1820 44),(R (R Z5841 u62 62) u126 126),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2614 113),(R Z7247 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4098,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5108,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z2034 39),(R Z6332 u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7423 u24 24) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z486,(R (R Z4547 u62 62) u126 126),Z486,Z486⟩,⟨Z1418,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1418,Z1418⟩,⟨(R u44 Z2246 44),(R Z6600 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3263,Z7518,Z3263,Z3263⟩⟩,⟨⟨Z694,(R Z4800 u72 72),Z694,Z694⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5599,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2475,Z7022,Z2475,Z2475⟩,⟨Z3534,(R Z7647 u24 24),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1116 u24 24),Z4981,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u68 Z1860 68),Z6092,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2719 113),(R Z7304 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,Z4170,Z281,Z281⟩,⟨Z1335,Z5138,Z1335,Z1335⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6392,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3022 u60 60),(R Z7444 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z506,(R (R Z4667 u62 62) u126 126),Z506,Z506⟩,⟨(R u124 Z1449 124),Z5445,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2301 45),Z6680,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,Z7541,Z3333,Z3333⟩⟩,⟨⟨Z788,(R Z4831 u72 72),Z788,Z788⟩,⟨Z1641,(R (R Z5641 u62 62) u126 126),Z1641,Z1641⟩,⟨(R u113 Z2511 113),Z7090,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R (R Z7666 u24 24) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1144,(R (R Z5019 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1946,Z6192,Z1946,Z1946⟩,⟨(R u56 Z2791 56),Z7344,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨Z2156,(R Z6464 u24 24),Z2156,Z2156⟩,⟨(R u124 Z3082 124),(R Z7466 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z542,(R Z4737 u72 72),Z542,Z542⟩,⟨(R u93 Z1486 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z6938 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,(R Z7574 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4862 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5700 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7187 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,Z7697,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4023 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,(R Z5077 u84 84),Z1180,Z1180⟩,⟨Z1975,Z6260,Z1975,Z1975⟩,⟨(R u56 Z2846 56),(R (R Z7399 u24 24) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4442,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z5354 u84 84),Z1395,Z1395⟩,⟨(R u44 Z2199 44),(R Z6532 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7492,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4759 u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1527 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z6974 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,Z7608,Z3488,Z3488⟩⟩,⟨⟨Z936,(R Z4905 u84 84),Z936,Z936⟩,⟨Z1761,(R (R Z5752 u62 62) u126 126),Z1761,Z1761⟩,⟨Z2575,(R Z7215 u24 24),Z2575,Z2575⟩,⟨Z3725,Z7738,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,Z7792,(R u1 Z12 1)⟩,⟨(R (R Z1014 u4 4) u24 24),Z4959,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u44 Z1826 44),(R (R Z5855 u62 62) u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2626,Z7266,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4115 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5116,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6343 u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2975 124),(R (R Z7428 u24 24) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z492,Z4556,Z492,Z492⟩,⟨Z1425,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1425,Z1425⟩,⟨(R u44 Z2253 44),Z6615,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3309 124),Z7523,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4806 u72 72),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),Z5607,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),(R Z7068 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3540,(R Z7652 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,Z4990,Z1122,Z1122⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6128,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2750 56),Z7311,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z291,(R (R Z4184 u62 62) u126 126),Z291,Z291⟩,⟨Z1343,Z5143,Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z6408,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3028 124),(R Z7450 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z510,(R (R Z4688 u62 62) u126 126),Z510,Z510⟩,⟨(R u124 Z1458 124),Z5453,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2306 45),Z6696,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,(R Z7545 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z792,(R Z4838 u72 72),Z792,Z792⟩,⟨(R Z1653 u80 80),Z5654,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2515 113),(R Z7094 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R (R Z7677 u24 24) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z5028,Z1148,Z1148⟩,⟨Z1956,Z6212,Z1956,Z1956⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7356,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z357,Z4326,Z357,Z357⟩,⟨Z1368,(R (R Z5192 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2180,(R Z6480 u24 24),Z2180,Z2180⟩,⟨(R u124 Z3089 124),(R (R Z7478 u64 64) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z546,(R Z4742 u72 72),Z546,Z546⟩,⟨(R u93 Z1492 93),Z5502,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R (R Z6945 u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3425,Z7579,Z3425,Z3425⟩⟩,⟨⟨Z897,(R Z4870 u72 72),Z897,Z897⟩,⟨Z1733,(R (R Z5715 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u49 Z2531 49),(R Z7192 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,(R Z7704 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R (R (R Z5086 u62 62) u84 84) u126 126),Z1186,Z1186⟩,⟨(R u39 Z1987 39),Z6280,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7405 u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4464 u62 62) u126 126),Z459,Z459⟩,⟨Z1403,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1403,Z1403⟩,⟨Z2230,Z6552,Z2230,Z2230⟩,⟨(R Z3233 u64 64),(R Z7502 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4766 u62 62) u72 72) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1532 93),Z5558,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z6982,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3496,(R Z7633 u24 24),Z3496,Z3496⟩⟩,⟨⟨Z958,Z4909,Z958,Z958⟩,⟨(R u39 Z1770 39),Z5774,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),(R Z7228 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3730,Z7744,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7809,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4967,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1835 44),Z6048,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2652 u60 60),Z7285,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z249,Z4130,Z249,Z249⟩,⟨Z1304,(R (R Z5125 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u56 Z2044 56),(R Z6356 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2988 124),(R (R Z7432 u24 24) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z498,Z4595,Z498,Z498⟩,⟨(R Z1437 u60 60),Z5430,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6625 u64 64),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3319,Z7531,Z3319,Z3319⟩⟩,⟨⟨(R Z722 u77 77),(R Z4815 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1606,(R (R Z5615 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2496 49),(R Z7080 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3566,(R Z7657 u24 24),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,Z5002,Z1133,Z1133⟩,⟨(R u109 Z1917 109),Z6148,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7320 u24 24),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4268 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1348,(R (R Z5155 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3032 124),(R Z7455 u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4703 u62 62) u126 126),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1474 29),Z5463,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6712 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,Z7562,Z3385,Z3385⟩⟩,⟨⟨Z796,(R Z4844 u72 72),Z796,Z796⟩,⟨(R Z1657 u80 80),Z5666,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2519 113),Z7119,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R (R Z7684 u24 24) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3978 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),(R (R Z5045 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1965,Z6228,Z1965,Z1965⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7369 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R (R Z4362 u62 62) u126 126),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1380,(R Z5335 u84 84),Z1380,Z1380⟩,⟨(R Z2184 u108 108),Z6496,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7483 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4750 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5521,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2338 45),Z6951,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,(R Z7596 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z908,(R Z4884 u72 72),Z908,Z908⟩,⟨Z1737,Z5733,Z1737,Z1737⟩,⟨(R u113 Z2551 113),(R Z7200 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3679,Z7710,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4050,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1196,Z5091,Z1196,Z1196⟩,⟨(R u39 Z1999 39),(R Z6296 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2927 113),(R (R Z7411 u24 24) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,Z4492,Z472,Z472⟩,⟨Z1409,(R Z5376 u84 84),Z1409,Z1409⟩,⟨Z2235,(R Z6568 u64 64),Z2235,Z2235⟩,⟨Z3242,(R Z7507 u24 24),Z3242,Z3242⟩⟩,⟨⟨Z594,(R (R Z4787 u72 72) u84 84),Z594,Z594⟩,⟨(R u29 Z1554 29),Z5571,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6992,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3505,(R Z7638 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z979,Z4916,Z979,Z979⟩,⟨Z1800,(R (R Z5788 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R Z7234 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3738,Z7761,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7816 u64 64),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4974,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z6072,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z7298 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,Z4162,Z263,Z263⟩,⟨Z1323,Z5131,Z1323,Z1323⟩,⟨(R u56 Z2049 56),Z6372,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3015,(R Z7438 u80 80),Z3015,Z3015⟩⟩,⟨⟨Z502,Z4620,Z502,Z502⟩,⟨Z1442,Z5438,Z1442,Z1442⟩,⟨(R (R u44 Z2268 44) u60 60),Z6664,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3325,Z7536,Z3325,Z3325⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R (R Z4824 u62 62) u72 72) u126 126),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5632,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z7085,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,(R Z7662 u24 24),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,Z5007,Z1137,Z1137⟩,⟨Z1937,(R Z6176 u80 80),Z1937,Z1937⟩,⟨(R Z2785 u126 126),(R Z7334 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z300,(R Z4288 u84 84),Z300,Z300⟩,⟨Z1354,Z5164,Z1354,Z1354⟩,⟨(R u44 Z2140 44),(R Z6448 u64 64),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3044,(R Z7462 u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4732 u62 62) u126 126),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1480 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2319 109),(R Z6920 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3397,(R Z7569 u24 24),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4854 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5678 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z7139,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,Z7689,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4006 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1175,(R (R Z5056 u62 62) u126 126),Z1175,Z1175⟩,⟨Z1971,Z6244,Z1971,Z1971⟩,⟨(R (R Z2838 u103 103) u120 120),Z7390,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z406,(R (R Z4414 u62 62) u126 126),Z406,Z406⟩,⟨Z1386,(R Z5345 u84 84),Z1386,Z1386⟩,⟨(R Z2188 u108 108),Z6516,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7487 u64 64) u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z562,(R Z4755 u72 72),Z562,Z562⟩,⟨(R u29 Z1503 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6962,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,Z7602,Z3456,Z3456⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4892 u62 62) u72 72) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1753,(R (R Z5741 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z7206,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3686,(R Z7729 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4070,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5101,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z2003 39),(R Z6312 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2939 113),(R Z7419 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z481,Z4530,Z481,Z481⟩,⟨Z1413,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1413,Z1413⟩,⟨(R Z2239 u108 108),Z6588,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3255,(R (R Z7511 u24 24) u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4792 u72 72) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z7010,Z2435,Z2435⟩,⟨Z3528,(R (R Z7642 u24 24) u64 64),Z3528,Z3528⟩⟩,⟨⟨(R Z985 u84 84),(R Z4941 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1815,Z5802,Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z7238,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3758,Z7771,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,Z7783,(R u1 Z8 1)⟩,⟨Z998,Z4954,Z998,Z998⟩,⟨Z1821,Z5842,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z7248,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨(R u39 Z2035 39),(R Z6336 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7424 u24 24) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z488,(R (R Z4548 u62 62) u126 126),Z488,Z488⟩,⟨Z1419,(R Z5407 u84 84),Z1419,Z1419⟩,⟨(R u44 Z2247 44),Z6608,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3296 124),Z7519,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z695,(R Z4802 u72 72),Z695,Z695⟩,⟨(R u93 Z1583 93),Z5601,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),Z7029,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3536,(R Z7648 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1118 u24 24),Z4982,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u68 Z1863 68),(R Z6100 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2720 113),(R Z7305 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z282,Z4172,Z282,Z282⟩,⟨Z1336,Z5139,Z1336,Z1336⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6396,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3023 u60 60),(R Z7445 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z507,(R (R Z4668 u62 62) u126 126),Z507,Z507⟩,⟨Z1451,Z5447,Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z6684,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,Z7542,Z3335,Z3335⟩⟩,⟨⟨Z789,(R Z4833 u72 72),Z789,Z789⟩,⟨Z1645,(R (R Z5645 u62 62) u126 126),Z1645,Z1645⟩,⟨(R u113 Z2512 113),Z7091,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R Z7673 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1145,Z5022,Z1145,Z1145⟩,⟨Z1948,Z6196,Z1948,Z1948⟩,⟨(R u56 (R u39 Z2793 39) 56),Z7349,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1359,(R (R Z5181 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2170,(R Z6472 u24 24),Z2170,Z2170⟩,⟨(R u124 Z3083 124),(R (R Z7467 u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4738 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1488 93),Z5493,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6941 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3418,(R Z7575 u24 24),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5701,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7189 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,Z7699,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4024 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1181,(R Z5079 u84 84),Z1181,Z1181⟩,⟨Z1976,Z6264,Z1976,Z1976⟩,⟨(R u56 Z2852 56),(R Z7400 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R Z5357 u84 84),Z1396,Z1396⟩,⟨Z2209,Z6536,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7493,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4761 u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1528 93),Z5541,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6976 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3489,Z7625,Z3489,Z3489⟩⟩,⟨⟨Z941,Z4906,Z941,Z941⟩,⟨Z1762,(R (R Z5759 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z7216,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3726,(R Z7740 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R Z7795 u64 64),(R u1 Z18 1)⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨(R u44 Z1829 44),(R (R Z5862 u62 62) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2628,Z7268,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4116 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5117,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2039 39),(R Z6344 u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2976 124),(R (R Z7429 u24 24) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z495,(R (R Z4583 u62 62) u126 126),Z495,Z495⟩,⟨Z1427,Z5419,Z1427,Z1427⟩,⟨(R u44 Z2255 44),Z6616,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7525,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R Z4811 u62 62) u72 72) u126 126),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5610,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7069 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3543,(R Z7654 u24 24),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨Z1124,Z4995,Z1124,Z1124⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6132,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2759 u62 62),Z7312,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z292,(R Z4254 u84 84),Z292,Z292⟩,⟨Z1344,(R (R Z5146 u62 62) u126 126),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6412,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3029 124),(R Z7451 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z511,Z4692,Z511,Z511⟩,⟨(R Z1460 u84 84),Z5455,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2310 45),(R Z6700 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3375,Z7553,Z3375,Z3375⟩⟩,⟨⟨Z793,(R Z4840 u72 72),Z793,Z793⟩,⟨Z1654,Z5658,Z1654,Z1654⟩,⟨(R u113 Z2516 113),Z7098,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,(R Z7678 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1160,Z5037,Z1160,Z1160⟩,⟨Z1957,Z6216,Z1957,Z1957⟩,⟨(R u39 Z2807 39),(R Z7361 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z362,Z4332,Z362,Z362⟩,⟨Z1369,(R Z5318 u84 84),Z1369,Z1369⟩,⟨Z2181,(R Z6484 u24 24),Z2181,Z2181⟩,⟨(R u124 Z3091 124),(R Z7479 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z547,(R Z4744 u72 72),Z547,Z547⟩,⟨(R u93 Z1493 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R Z6947 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3427,Z7580,Z3427,Z3427⟩⟩,⟨⟨Z905,(R Z4871 u72 72),Z905,Z905⟩,⟨Z1734,(R (R Z5723 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u49 Z2532 49),(R Z7194 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3671,Z7706,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,(R Z5087 u84 84),Z1190,Z1190⟩,⟨(R u39 Z1989 39),Z6284,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2893,(R Z7407 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z460,Z4470,Z460,Z460⟩,⟨Z1406,(R Z5372 u84 84),Z1406,Z1406⟩,⟨Z2231,Z6556,Z2231,Z2231⟩,⟨(R Z3234 u64 64),(R Z7503 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4767 u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1534 93),Z5566,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6983,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3498,(R Z7634 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z959,Z4910,Z959,Z959⟩,⟨(R u39 Z1783 39),(R (R Z5777 u62 62) u126 126),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2587 49),(R Z7229 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3732,Z7745,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z7810,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z4968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z6052,Z1845,Z1845⟩,⟨(R u124 Z2662 124),(R Z7286 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z257,Z4138,Z257,Z257⟩,⟨Z1307,Z5126,Z1307,Z1307⟩,⟨Z2045,Z6360,Z2045,Z2045⟩,⟨Z2992,(R (R (R Z7433 u24 24) u64 64) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z499,(R (R Z4614 u62 62) u126 126),Z499,Z499⟩,⟨(R Z1438 u60 60),Z5432,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6628 u64 64),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3320,Z7533,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z767 79),(R Z4817 u72 72),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1627 u24 24),Z5618,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2499 49),Z7082,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3572,(R Z7658 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,Z5003,Z1134,Z1134⟩,⟨(R Z1920 u103 103),Z6152,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7323,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4274 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1349,Z5158,Z1349,Z1349⟩,⟨Z2133,Z6436,Z2133,Z2133⟩,⟨(R u124 Z3033 124),(R Z7457 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z534 u15 15),(R (R Z4704 u62 62) u126 126),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1475 29),Z5464,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z6887,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3392,(R Z7565 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z797,(R (R (R Z4847 u62 62) u72 72) u126 126),Z797,Z797⟩,⟨(R Z1658 u80 80),Z5667,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2520 113),Z7124,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3620,(R (R Z7686 u24 24) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3986 u72 72) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1171 u24 24),Z5046,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1967,(R Z6232 u64 64),Z1967,Z1967⟩,⟨(R Z2835 u120 120),Z7375,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4363 u62 62) u126 126),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1381,(R Z5340 u84 84),Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z6500,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3100 124),(R Z7484 u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4752 u72 72) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z5523,Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6954,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,Z7597,Z3452,Z3452⟩⟩,⟨⟨Z926,(R (R (R Z4887 u62 62) u72 72) u126 126),Z926,Z926⟩,⟨Z1749,(R (R Z5736 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,(R Z7711 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),(R Z4058 u84 84),(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1198,Z5093,Z1198,Z1198⟩,⟨(R u39 Z2000 39),(R Z6300 u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2928 113),(R Z7412 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,(R (R Z4506 u62 62) u126 126),Z475,Z475⟩,⟨Z1410,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z6572,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3245,(R Z7508 u24 24),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4788 u72 72) u84 84),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1555 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6995,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3506,(R Z7639 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z980,(R (R Z4919 u62 62) u126 126),Z980,Z980⟩,⟨(R Z1812 u103 103),Z5797,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7235 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3739,Z7764,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,Z7835,(R u65 Z26 65)⟩,⟨Z1091,(R (R Z4977 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u68 Z1851 68),Z6080,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2688 49),(R Z7299 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z267,Z4163,Z267,Z267⟩,⟨Z1327,Z5133,Z1327,Z1327⟩,⟨(R u56 Z2050 56),Z6380,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3018,(R Z7440 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z503,Z4651,Z503,Z503⟩,⟨(R u124 Z1443 124),(R (R Z5441 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2297 45),Z6668,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3326,Z7537,Z3326,Z3326⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4825 u72 72),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5633,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z7086,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3582,(R Z7663 u24 24),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3866,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1140,(R (R Z5010 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1940,Z6180,Z1940,Z1940⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7335 u24 24),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u39 Z307 39),(R Z4290 u84 84),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1355,Z5172,Z1355,Z1355⟩,⟨(R u44 Z2150 44),(R Z6452 u24 24),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3051,(R Z7463 u80 80),Z3051,Z3051⟩⟩,⟨⟨(R Z538 u15 15),(R Z4733 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1483 29),Z5480,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),(R Z6932 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R Z7570 u24 24),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4857 u62 62) u72 72) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5691 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z7147,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3637,Z7691,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4007 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,(R Z5073 u84 84),Z1177,Z1177⟩,⟨Z1972,(R Z6248 u24 24),Z1972,Z1972⟩,⟨(R Z2839 u103 103),(R Z7396 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4416 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R Z5347 u84 84),Z1389,Z1389⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7488 u64 64) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z565,(R Z4756 u72 72),Z565,Z565⟩,⟨(R u29 Z1505 29),Z5531,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R Z6971 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R Z7604 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4896 u62 62) u72 72) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,Z5742,Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z7207,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3688,(R Z7731 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),Z4074,(R (R (R u68 Z192 68) u72 72) u84 84),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5103,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2030,(R Z6316 u80 80),Z2030,Z2030⟩,⟨Z2942,(R Z7420 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z482,Z4534,Z482,Z482⟩,⟨Z1414,(R Z5397 u84 84),Z1414,Z1414⟩,⟨(R Z2240 u108 108),Z6592,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3258,Z7512,Z3258,Z3258⟩⟩,⟨⟨Z671,(R (R Z4794 u72 72) u84 84),Z671,Z671⟩,⟨(R u29 Z1568 29),Z5591,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u44 Z2453 44),Z7011,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3530,(R Z7643 u24 24),Z3530,Z3530⟩⟩,⟨⟨(R Z986 u84 84),(R Z4943 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z5805 u62 62) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),Z7239,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3759,Z7772,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32996 ok32996)
