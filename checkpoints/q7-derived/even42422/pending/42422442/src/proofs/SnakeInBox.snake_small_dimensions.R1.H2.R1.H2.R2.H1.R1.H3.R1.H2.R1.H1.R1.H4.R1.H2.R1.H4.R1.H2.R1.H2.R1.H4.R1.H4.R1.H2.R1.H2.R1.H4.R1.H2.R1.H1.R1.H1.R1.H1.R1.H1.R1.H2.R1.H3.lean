import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 95668786282536) (lf 127005875364007) (lf 127005875364007)) (node (lf 13356277897) (lf 882796796832153638) (lf 13356277897) (lf 13356277897)) (node (lf 7449976939) (lf 1107975676206186532) (lf 7449976939) (lf 7449976939))) (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 131955623329876) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 2097240) (lf 7986913395) (lf 7986913395))) (node (node (lf 6420178585566483398790) (lf 1335420) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 8855301938875533361192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 140747018272782) (lf 1728715) (lf 1728715)) (lf 66527500640313)) (node (node (lf 10067542152) (lf 7526983229984559317008) (lf 10067542152) (lf 10067542152)) (node (lf 4362592311) (lf 8265105215404137693238) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 10066984982) (lf 7047258149) (lf 7047258149)) (lf 3359007))) (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 116559775957036) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 1269848) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 91265371144230) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 92918464454789) (lf 1116999919636250640) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 7527028273677414498334) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098995421161226388) (lf 1062924286098341896) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434528969722038816768052) (lf 127550328799288) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 92369916493864) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 7895990184446622285868) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 8707601874500905631764) (lf 1826911) (lf 1826911)) (lf 1711436585126035516)) (node (node (lf 1581215) (lf 9150359758868735950864) (lf 1581215) (lf 1581215)) (node (lf 864796144030826654) (lf 9150666036628746534988) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369543845) (lf 8707754997987748134934) (lf 15369543845) (lf 15369543845)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 100067638165556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464460) (lf 107762541953080) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 720952) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 12080930868) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864371) (lf 8264961087021922041886) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804653068487) (lf 9395896332) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147495) (lf 1153055658179723332) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136283269) (lf 918839888039215168) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 1008900882853265452) (lf 516147) (lf 516147)) (node (lf 1585320401457315920) (lf 891794094777892884) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1157561459784024256)) (node (node (lf 1466531) (lf 8855256889685120040976) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 85221547114508) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1153012775078117412) (lf 15638257831) (lf 15638257831)) (lf 3359035))) (node (node (node (lf 1543577607) (lf 3342711) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856010252) (lf 12214829110) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62128917192781) (lf 140750776483867) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 129755660517446) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 8264916056523206393896) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549304248956297300) (lf 7305586271203111387150) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1117028513516142806) (lf 140753863868496) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 12282224791) (lf 95667175669776) (lf 12282224791) (lf 12282224791)) (node (lf 1400987) (lf 7822338320538517733428) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 7231862349700968775702) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 8412526040113757855906) (lf 1080943083728535568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 85222217941014) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 1062939679261130788) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3178841) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 112161460944936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13289160840) (lf 137999850078246) (lf 13289160840) (lf 13289160840)) (node (lf 16040943819) (lf 1153049058962374692) (lf 16040943819) (lf 16040943819))) (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (node (lf 11142328842320922066958) (lf 131955757547606) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327403610133) (lf 7305658325498614562824) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 135255500439656) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 810737553727979550) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418967) (lf 918826691282436136) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 6051207677487115059220) (lf 1663131) (lf 1663131)) (lf 141303956300009)) (node (node (lf 1269899) (lf 6420223621556246741008) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1008906380411404342) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 130851950936086) (lf 7852564549) (lf 7852564549)) (lf 3490079))) (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 136350985551916) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 15838961772) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 140748628885542) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187977) (lf 10603749406) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 756691607138664478) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587159) (lf 1107960283043332104) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641205973) (lf 135247849783352) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 810742499248603180) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 747678907909849108) (lf 778327) (lf 778327)) (lf 210014640521278)) (node (node (lf 1581201) (lf 7822203192758487072784) (lf 1581201) (lf 1581201)) (node (lf 1441187619047702584) (lf 1080980467123880020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 140747555340310) (lf 7047274567) (lf 7047274567)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 117659824472116) (lf 11745452171) (lf 11745452171)) (node (lf 13624729743) (lf 10402594872) (lf 13624729743) (lf 13624729743)) (node (lf 7449927727) (lf 16509747256) (lf 7449927727) (lf 7449927727))) (node (node (lf 112709673787531) (lf 12214362166) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 8855355976573503766558) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917328870719638) (lf 130851279847436) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896983) (lf 1044943972181147718) (lf 7986896983) (lf 7986896983))) (node (node (lf 47832446984211) (lf 105564056027200) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564861) (lf 8264961095818015064110) (lf 1564861) (lf 1564861)) (node (lf 140752589668572) (lf 1107966880112902164) (lf 140752589668572) (lf 140752589668572)) (lf 3260675)) (node (node (lf 55528894341157) (lf 7822284257551779889168) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565911115702338) (lf 10403037198) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577781959) (lf 11006509092) (lf 16577781959) (lf 16577781959)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 103915460010125) (lf 123158187999296) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271053890756684) (lf 138004547862616) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1657386792662171728) (lf 720976) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9961448974183116652550) (lf 14362001475) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 9150368779262130241576) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 91268994875406) (lf 778315) (lf 778315)) (node (lf 1117028512710705334) (lf 140753058463832) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14429905047) (lf 112159850332176) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 8265105214304626065460) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 9002749780780306956310) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 1468220762288046086) (lf 1130531059885998102) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 136905372803301) (lf 882795692824231972) (lf 136905372803301) (lf 136905372803301)) (lf 3260743)))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 131952670539816) (lf 22542605918217) (lf 22542605918217)) (node (lf 15570862216) (lf 1269816) (lf 15570862216) (lf 15570862216)) (node (lf 68727060930667) (lf 11140726822) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9740061023700435124228) (lf 774708755769425936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 136354475212896) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 9127460872) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 17181818990) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 774711505823563816) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 954855488301465640) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 9002686729286012026900) (lf 6510321741) (lf 6510321741)) (lf 136905708437736)) (node (node (lf 10551960982613777399830) (lf 7822176171160722800656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 954868682440998976) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 82469278122006) (lf 16443580645) (lf 16443580645)) (lf 3260709))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 105564793733166) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 16375832692) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 1044926379995103270) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5033287691) (lf 13087604776) (lf 5033287691) (lf 5033287691)) (node (lf 12148170899) (lf 7822194193255813709854) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 82472767504396) (lf 65426915254295) (lf 65426915254295)) (node (lf 1117027414004498644) (lf 140753058463800) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10182981059645083369476) (lf 864790095440904244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 8855256905078282829868) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 107762072190996) (lf 1843423) (lf 1843423)) (lf 141303956250817)) (node (node (lf 123158188507280) (lf 6715425569931664982032) (lf 123158188507280) (lf 123158188507280)) (node (lf 17248559295) (lf 10402988040) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 140747555405846) (lf 7449927719) (lf 7449927719)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 12080611380) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 138005219033144) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 13154058308) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 9150539910550412492830) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 891789697939456012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113038991888536552793096246) (lf 9076843028238220197958) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10256777031044682629126) (lf 1080976073842098252) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056381) (lf 8265105211006091182126) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 9002902902068126203924) (lf 876647) (lf 876647)) (lf 3326211)) (node (node (lf 99517413531813) (lf 8855355968876922372112) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 85222083723284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 130852890460196) (lf 66528037642281) (lf 66528037642281)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 116561923440716) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 1130533264412213352) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 16375513168) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731956871) (lf 15033983072) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 7822230227550390878248) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 9530114062) (lf 1810643) (lf 1810643)) (node (lf 66528440393817) (lf 140753998102616) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 100615985488007) (lf 131951059927056) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 7896071254737473241142) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 7305658333195195957270) (lf 1925283) (lf 1925283)) (lf 3326223)) (node (node (lf 88859811120682653817520134) (lf 112160789856286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761479) (lf 11007123492) (lf 1761479) (lf 1761479)) (node (lf 136904835899561) (lf 9076680879959936892964) (lf 136904835899561) (lf 136904835899561)) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 13288824902) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 135251071254566) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731907719) (lf 918841536031588368) (lf 9731907719) (lf 9731907719)) (node (lf 855780147877691534) (lf 16644014200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 130851011411976) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867061) (lf 108857557303352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 864783498371137576) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 1008898683830009896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 7231862348601457147924) (lf 15101305045) (lf 15101305045)) (lf 2056427)) (node (node (lf 14966579351) (lf 6641602564839673528336) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 1116998269026631744) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 140747555143702) (lf 15906676933) (lf 15906676933)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 2097179) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1153049059096592422) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 8855220868584682405918) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 90169349013516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 140753863868472) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 963870386754863158) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511308769138242388008) (lf 8265006130714777223212) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1843297) (lf 127553281785876) (lf 1843297) (lf 1843297)) (lf 141303889133760)) (node (node (lf 417827) (lf 8855247882485865283600) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1130484879725854732) (lf 581699) (lf 581699)) (node (lf 108203214782563847118569510) (lf 7305658340891777351716) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3227961))) (node (node (node (lf 13221798021) (lf 3309941) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 117659958689846) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130855441318030) (lf 140750642249755) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040911023) (lf 17181474884) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 13690830915) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 9150548917749667250206) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769429) (lf 1107962482066653196) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775440055) (lf 17180590160) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10671546515) (lf 123158389555296) (lf 10671546515) (lf 10671546515)) (node (lf 2056383) (lf 7896026217641687826484) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 9003056024455457079316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3449251)) (node (node (lf 125906229469349) (lf 954842294161932304) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369674949) (lf 1130493676490096662) (lf 15369674949) (lf 15369674949)) (node (lf 13282196226605860044840) (lf 882795691481956388) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3195205))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 136353133035596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 1130538762775740532) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990184) (lf 15838576728) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222795) (lf 16107724912) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 8264961092519480180776) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 135249460641806) (lf 1827027) (lf 1827027)) (lf 66528440164409)) (node (node (lf 1237141) (lf 6420178585559972954128) (lf 1237141) (lf 1237141)) (node (lf 12953559213) (lf 864791192335286326) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 8707610882799672016918) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 127005338443943) (lf 131951999451166) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503909063) (lf 1130538757407031332) (lf 15503909063) (lf 15503909063)) (node (lf 16175145129) (lf 9002902910864219226148) (lf 16175145129) (lf 16175145129)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 6715398561535624495238) (lf 98967321215016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15637995657) (lf 891803996086911014) (lf 15637995657) (lf 15637995657)) (node (lf 16040960235) (lf 140748494929956) (lf 16040960235) (lf 16040960235))) (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 136353669906516) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610195) (lf 90169080578056) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896947) (lf 129757942218856) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 1015875) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 7822338313941447966760) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056403) (lf 1044913185855569934) (lf 2056403) (lf 2056403)) (lf 13872496543863466033208)) (node (node (lf 253979) (lf 7822131135164449013776) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 8855401025763917086774) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 10067050518) (lf 7852630117) (lf 7852630117)) (lf 3408159))) (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 10920940896786378440740) (lf 117659287601196) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679437) (lf 2056280) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 1044926379994841126) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11342520453) (lf 89619862355984) (lf 11342520453) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 8264898036627138740254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653250196) (lf 140746615619592) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320661) (lf 134148203872312) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 8264925065921484406828) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338135) (lf 9076536755975767752724) (lf 6510338135) (lf 6510338135)) (lf 14020088509751603462204)) (node (node (lf 1843359) (lf 774698309066784784) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 1080976069077368908) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 82469278318614) (lf 1892455) (lf 1892455)) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 105565196386356) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 138001863180344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211051) (lf 15570108472) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797121270329483274) (lf 12080144436) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64324987412517) (lf 7822284265248361283614) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976533143) (lf 9395961868) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 108857557385286) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087049461892) (lf 954868685058244672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516139) (lf 1080958476891324460) (lf 516139) (lf 516139)) (node (lf 1585320401323098192) (lf 81369766494228) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3187075)) (node (node (lf 1351717) (lf 9150404794865009737744) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 137998105247756) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 11006312484) (lf 16577847527) (lf 16577847527)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 112163071557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 17180524571) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913489) (lf 130855172161606) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17043571204107) (lf 14228676692) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098977826827436180) (lf 6641611585233067819048) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778333) (lf 675618015336906766) (lf 778333) (lf 778333)) (node (lf 1117028513516142774) (lf 140753998102608) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 14429708439) (lf 98965710602256) (lf 14429708439) (lf 14429708439)) (node (lf 2056363) (lf 8855355988668131672116) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 738672808166719510) (lf 1876131) (lf 1876131)) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 1116971880747565072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 137998776074262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016103) (lf 1098968476816965668) (lf 16712016103) (lf 16712016103)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3211609) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 116559507521576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556637982856) (lf 1130534359494672422) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 11140530214) (lf 16040943787) (lf 16040943787))) (node (node (lf 22541129293831) (lf 13087408144) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594852366) (lf 136353804124246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 8707610875103090622472) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 17181769832) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 918841536971112478) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 8265096200508301541416) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956932425629850) (lf 6124994653782087483412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956283625)) (node (node (lf 1302559) (lf 6641584550441164013584) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 7822338327135587500096) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 135249997512726) (lf 7852564517) (lf 7852564517)) (lf 3522847))) (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 11543740460) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 16846258284) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 891803991590617126) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1384585) (lf 13087522846) (lf 1384585) (lf 1384585)) (node (lf 7717953587) (lf 6420241643651337650206) (lf 7717953587) (lf 7717953587)) (node (lf 52232775720983) (lf 140746615816200) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905641205941) (lf 17180590136) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 94568939749420) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 7084369473998944649260) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054815) (lf 8560036929110215540756) (lf 6376054815) (lf 6376054815)) (lf 210014103650366)) (node (node (lf 1843345) (lf 8855220860888101011472) (lf 1843345) (lf 1843345)) (node (lf 175926223028284) (lf 9150593984532266614870) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274535) (lf 1044917583902081046) (lf 7047274535) (lf 7047274535)) (lf 3457327))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 123157382692916) (lf 15772016811) (lf 15772016811)) (node (lf 16040681615) (lf 16845045816) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 2097208) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552835723) (lf 13087719478) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 918821193724297246) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 134149814779916) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798679) (lf 1098987168514900038) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836371463) (lf 954875276826345507) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 9150404811357684154414) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 1153029266679037972) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 88255274414894044227608610) (lf 8855301925681393827856) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953868503918561476612) (lf 747682760227078164) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781927) (lf 11006574628) (lf 16577781927) (lf 16577781927)) (lf 3375425))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 131954281152576) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791060496) (lf 138004682096728) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1657386792527921232) (lf 15570108496) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 96216999387275) (lf 14362894422) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 783718702461075496) (lf 31339772796967) (lf 31339772796967)) (node (lf 778267) (lf 747675608838094862) (lf 778267) (lf 778267)) (node (lf 1112522164304265398) (lf 140753326932056) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488019) (lf 116557896908816) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 9150593965840568942644) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 9076536757075279380502) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 30239724216359) (lf 98966650126366) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468229558381068294) (lf 1130538756467507222) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16175145189) (lf 8560172045895129923620) (lf 16175145189) (lf 16175145189)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 136350717116456) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 2056248) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 11140792358) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1188972292462395396) (lf 878297594512916496) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 105015105872015) (lf 15033401440) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470319253) (lf 9127526408) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 17181868148) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 783718705078321192) (lf 9731956873) (lf 9731956873)) (node (lf 855784546461073558) (lf 8265105207707556298792) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389402717) (lf 6125057704176870785044) (lf 8389402717) (lf 8389402717)) (lf 140754200477928)) (node (node (lf 10551960982613777399822) (lf 8855193839290336739344) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 8855401031261475225664) (lf 516127) (lf 516127)) (node (lf 15638241477) (lf 1044917583901818902) (lf 15638241477) (lf 15638241477)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 112161863598126) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 16846323828) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1062940778773020710) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 11543085091) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 8264916051025648255006) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 7305586270103599759372) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117027414004498612) (lf 1099008059235991608) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1243039680132456452) (lf 1080962877555081268) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 11511056563710617616424) (lf 9150404810258172526636) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1827031) (lf 108861583835156) (lf 1827031) (lf 1827031)) (lf 141303956119745)) (node (node (lf 303139) (lf 7084360451406527102992) (lf 303139) (lf 303139)) (node (lf 17248559293) (lf 16845438984) (lf 17248559293) (lf 17248559293)) (node (lf 7986798663) (lf 9003056025554968707094) (lf 7986798663) (lf 7986798663)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 105565330604086) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845455) (lf 17180327963) (lf 16040845455) (lf 16040845455)) (node (lf 132507192058031) (lf 127556503011396) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 13087801408) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 954849990743326750) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 9076689873965052117004) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775538391) (lf 127550328864848) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10256777044239291965458) (lf 963886879429279828) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564851) (lf 8855401021365870575662) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 140747421122580) (lf 942183) (lf 942183)) (lf 3350935)) (node (node (lf 95119098552453) (lf 918813497142902800) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295867589) (lf 137998642118676) (lf 14295867589) (lf 14295867589)) (node (lf 13282196226605860044900) (lf 134151425392676) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 117661435084876) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 1130534363923857512) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 16509747280) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671497359) (lf 16107044899) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508503) (lf 8264952085320225423400) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 9530179598) (lf 1810635) (lf 1810635)) (node (lf 66528440393785) (lf 9076897090125446414440) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 118208171532423) (lf 136349106503696) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 8265006136212335362102) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 747680006884605974) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 88859811120685952352403462) (lf 116558836432926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892551) (lf 16845668388) (lf 1892551) (lf 1892551)) (node (lf 15638241449) (lf 1153029267752779812) (lf 15638241449) (lf 15638241449)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 100067101294636) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 16845946950) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 17181229094) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11342520455) (lf 963877532305375248) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 6420223629252828135454) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364932) (lf 134149546344456) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528305913909) (lf 1044943972181000248) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 954855490918711336) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220062870) (lf 1080956277868068904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 7305649324896429572116) (lf 15101305037) (lf 15101305037)) (lf 1711436585663037532)) (node (node (lf 12819095695) (lf 6715389541134645952528) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 8855392030659290234956) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 891795194960723990) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3260777) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464516) (lf 2097307) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994218401956012) (lf 13153894456) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13624270987) (lf 11677491246) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 8264952079822667284510) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164807) (lf 91268860657676) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027413064843444) (lf 140753998102584) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12147925125) (lf 963877534855512118) (lf 12147925125) (lf 12147925125)) (node (lf 516157) (lf 9150449846254446313516) (lf 516157) (lf 516157)) (node (lf 12986944728738600517712) (lf 129752305074196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303889002688)) (node (node (lf 1351843) (lf 9150395787665754980368) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 10403020812) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 747687704002871332) (lf 16040927463) (lf 16040927463)) (lf 3277113))) (node (node (node (lf 7231862348606289805445) (lf 3162487) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532865973856059428) (lf 123157516910646) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130856783528078) (lf 108857020432411) (lf 130856783528078) (lf 130856783528078)) (node (lf 1080995317913796782) (lf 13288210502) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891648401546) (lf 13691805772) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 9150593953745941037086) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549291054346977364) (lf 1153051256375050252) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775308983) (lf 1099005860212703312) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282159251) (lf 86871082516496) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 8264961099116549947444) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1153055654958497812) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 99517413499013) (lf 9150548910053085855760) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295801989) (lf 1130494776001740822) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860028456) (lf 891802890870915108) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 13691224140) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 76974940848136) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541484) (lf 15972810840) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671480967) (lf 16644333688) (lf 10671480967) (lf 10671480967)) (node (lf 65424633159703) (lf 8855256902879259574312) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 17181032462) (lf 1827019) (lf 1827019)) (lf 66528306077785)) (node (node (lf 10134659209) (lf 6641539514444890226704) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 7822338321638029361206) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 10066788374) (lf 7315726437) (lf 7315726437)) (lf 3211543)) (node (node (lf 100616656707719) (lf 136350046027806) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430036103) (lf 11141341222) (lf 14430036103) (lf 14430036103)) (node (lf 16712016041) (lf 1044925280483475492) (lf 16712016041) (lf 16712016041)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 8486322024707362447522) (lf 100066832859176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15637979273) (lf 1130512369261789222) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 9003056033251550101540) (lf 15906726091) (lf 15906726091))) (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 14228095060) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610181) (lf 8707601867903835865096) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 130857453863016) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 1597564) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 8855355982071061905448) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 140747018534926) (lf 1728667) (lf 1728667)) (lf 141303956300021)) (node (node (lf 1302683) (lf 9150296708473952649232) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 8855446061760190873654) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 127553416003606) (lf 7315693637) (lf 7315693637)) (lf 3440927))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 123156845821996) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162635) (lf 15570526312) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016382146554406048989228) (lf 1062940778772758566) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1122437) (lf 107212048400400) (lf 1122437) (lf 1122437)) (node (lf 1466419) (lf 8855193846986918133790) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 891787498379329544) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 127550328864824) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 7084360466799689891884) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 91269397528596) (lf 794719) (lf 794719)) (lf 210014640652382)) (node (node (lf 15100797073) (lf 6715398548333900709904) (lf 15100797073) (lf 15100797073)) (node (lf 1441187619047702584) (lf 9150593983432754987092) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 1044917583902015510) (lf 7449944167) (lf 7449944167)) (lf 3391789))) (node (node (node (lf 78582687194285503361908741) (lf 3211631) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11611234443) (lf 112162266251316) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 108862053597240) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 15972810808) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797121270329483268) (lf 13087703092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 64324987412501) (lf 8855301933377975222302) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 127552744914956) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 1107994367903793222) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 7084369475098456277038) (lf 417835) (lf 417835)) (node (lf 17248821471) (lf 1044916484390191124) (lf 17248821471) (lf 17248821471)) (lf 3195139)) (node (node (lf 29140078370853) (lf 819734305340571664) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1130537656284774412) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 107763145932836) (lf 16040911047) (lf 16040911047)) (lf 3506491))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125925) (lf 116561118134336) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418129) (lf 17181925456) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 135253218738246) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 25840603766799) (lf 14362001443) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 7527055300772736909352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 9076473702282449567758) (lf 761939) (lf 761939)) (node (lf 1117028513516011702) (lf 1099005860212703320) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12282159239) (lf 100065222246416) (lf 12282159239) (lf 12282159239)) (node (lf 2056347) (lf 8265096207105371308084) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 8560027923010472411158) (lf 1925351) (lf 1925351)) (lf 3260681)) (node (node (lf 8412526037914533249156) (lf 92369580261406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1107975676205924388) (lf 136904835915945) (lf 136904835915945)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3277145) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (node (lf 127556637982856) (lf 1130538757541249062) (lf 127556637982856) (lf 127556637982856)) (node (lf 9224444023324234301610) (lf 107763280150566) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740061023700435124228) (lf 878288798419763216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594819598) (lf 14362312790) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400632852) (lf 1153012773199069192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 130857722298476) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023080250851340) (lf 1008913529518686238) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802505322663) (lf 8855392010868080934952) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 82473304375316) (lf 1810525) (lf 1810525)) (lf 1153058410315284712)) (node (node (lf 10551816850382935736334) (lf 6715371526736136437776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516151) (lf 8855355995265201438784) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 17181098006) (lf 6778560549) (lf 6778560549)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919873962120) (lf 98967723868206) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 15973179502) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 8560181054193896308774) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1138699) (lf 11275624488) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 7084324430306089467934) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 1153049057083326472) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641074869) (lf 1099005860212703288) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1243039678052057092) (lf 810743601377476654) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023605) (lf 7822239236948668891180) (lf 66524816023605) (lf 66524816023605)) (node (lf 778271) (lf 9002758786880050085908) (lf 778271) (lf 778271)) (lf 1720439936224313406)) (node (node (lf 1843393) (lf 9150368766067990708240) (lf 1843393) (lf 1843393)) (node (lf 175926223028280) (lf 1008923972597448790) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986864231) (lf 1062931982679998486) (lf 7986864231) (lf 7986864231)) (lf 3506479))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 15771984011) (lf 131953475846196) (lf 15771984011) (lf 15771984011)) (node (lf 16040845511) (lf 138004279394360) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 108864805060676) (lf 16175194347) (lf 16175194347))) (node (node (lf 95117487743109) (lf 12885426211) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 7896161313535881281566) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 17181016076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798647) (lf 140750776631366) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 963882483530252364) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 8855355985369596788782) (lf 1548459) (lf 1548459)) (node (lf 876645) (lf 891794095985967124) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 88255274378863047984037892) (lf 9150449830861283524624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 10403086356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 127554355527716) (lf 15503777959) (lf 15503777959)) (lf 3408193))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271052884082704) (lf 138005084799064) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 132507192107241) (lf 15838576720) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 15033720928) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 7084360464600666636328) (lf 65424767508531) (lf 65424767508531)) (node (lf 12765570287955020955674) (lf 9529917454) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2039929) (lf 1108019656671527000) (lf 2039929) (lf 2039929))) (node (node (lf 118208171532435) (lf 117657408552976) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 1008905280899776564) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 91269531746326) (lf 1990891) (lf 1990891)) (lf 3162383)) (node (node (lf 56628003282983) (lf 100066161770526) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504384708614) (lf 747687708499165220) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 8781532974780047196196) (lf 132506789388457) (lf 132506789388457)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 11275305000) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328511995280900106) (lf 13154607172) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792478765) (lf 127554489745446) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1188972292932182022) (lf 810737552788455440) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 131404458746023) (lf 136355548954736) (lf 131404458746023) (lf 131404458746023)) (node (lf 134705007206597) (lf 127552476479496) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415221) (lf 17181884534) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731940489) (lf 810740295393411107) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161190) (lf 8855446054063609479208) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369941) (lf 90169885884436) (lf 8389369941) (lf 8389369941)) (lf 140754200461544)) (node (node (lf 86441664369572064459407374) (lf 9150341744470226436112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 963875881695756352) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 1062931982679736342) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 127554691580040) (lf 116559910174766) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306960629957) (lf 16510050422) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 8781695105466144456742) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 9150359766565317345310) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 675616915825278988) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117027414004367540) (lf 140753326932024) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12147925139) (lf 98966986260532) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289750364200) (lf 7822284272944942678060) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14967038111) (lf 9932767252) (lf 14967038111) (lf 14967038111)) (lf 141303419248833)) (node (node (lf 319523) (lf 7527082309176361648144) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 137997836550152) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 9076843001849941131286) (lf 7986798631) (lf 7986798631)) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 112162400469046) (lf 59926403964965) (lf 59926403964965)) (node (lf 130856783528134) (lf 1130531062973005892) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194287) (lf 129755526299716) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 13690830883) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 8265105202209998159902) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526426882133) (lf 140746884251660) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775538359) (lf 134148203937872) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10256777044238822162438) (lf 963886881576763476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 9150593962542034059310) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 1044916484390453268) (lf 843843) (lf 843843)) (lf 3375365)) (node (node (lf 125905692598437) (lf 7896161305839299887120) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369609413) (lf 1130531059751780372) (lf 15369609413) (lf 15369609413)) (node (lf 13282160193960349040680) (lf 135250937036836) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 123158993305676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 1130537662458789992) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731837160) (lf 2097232) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745239183) (lf 16107462768) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 9150395800859894513704) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 127552879132686) (lf 2056413) (lf 2056413)) (lf 66528440295513)) (node (node (lf 118209782210711) (lf 9664692240) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 8855301946572114755638) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 747680007421476886) (lf 1990819) (lf 1990819)) (lf 3195157)) (node (node (lf 100617059377319) (lf 117658348077086) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630343) (lf 137999715598372) (lf 1630343) (lf 1630343)) (node (lf 16712081641) (lf 891802892078989348) (lf 16712081641) (lf 16712081641)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 105564659515436) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925323) (lf 1269840) (lf 1925323) (lf 1925323)) (node (lf 68726792429645) (lf 891803990382542886) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1122439) (lf 1080971122617221136) (lf 1122439) (lf 1122439)) (node (lf 1071952929991475342) (lf 6641584558137745408030) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990909030104334484) (lf 17180983304) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329300533) (lf 1098987168514752568) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3422740499) (lf 963862690173468712) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 1116985074887098408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 738671708655091732) (lf 14832804045) (lf 14832804045)) (lf 1711436585663037500)) (node (node (lf 8191210140077751713934) (lf 7084324422609508073488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 9150539935839179931724) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 891795195497594902) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 3020251147) (lf 136351119769646) (lf 3020251147) (lf 3020251147)) (node (lf 990904631520952460) (lf 2097403) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1067481769849749676) (lf 13288128568) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 9150395795362336374814) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 9395699724) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 140750642348100) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1116992774085738550) (lf 14295408773) (lf 14295408773)) (node (lf 499755) (lf 8855392013067104190508) (lf 499755) (lf 499755)) (node (lf 1585320401457348696) (lf 134150351650836) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141303352131776)) (node (node (lf 1368227) (lf 810727106085814288) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 16845471756) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 8707610890496253411364) (lf 16577798375) (lf 16577798375)) (lf 3309881))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 131953610063926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130856783495310) (lf 1130531063107223622) (lf 130856783495310) (lf 130856783495310)) (node (lf 1974385) (lf 13288276038) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 14227767331) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846776247694688404) (lf 1008893186271871006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1549304248486510676) (lf 81373390077966) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 135805995245751) (lf 1108013059601662032) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429642899) (lf 92368640737296) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 8265006135112823734324) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 6125057705276382412822) (lf 1925349) (lf 1925349)) (lf 3383707)) (node (node (lf 125906229502117) (lf 963849493416689680) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 10403102742) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 90165859516452) (lf 136905372803303) (lf 136905372803303)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 78074452492296) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541480) (lf 16375513176) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 16643981379) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 7527136365566029725736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 78071231610894) (lf 2056415) (lf 2056415)) (lf 66528306077753)) (node (node (lf 1237129) (lf 6715326490739862650896) (lf 1237129) (lf 1237129)) (node (lf 105565801316524) (lf 8855355989767643299894) (lf 105565801316524) (lf 105565801316524)) (node (lf 7852597349) (lf 107762206408726) (lf 7852597349) (lf 7852597349)) (lf 3277079)) (node (node (lf 127005875314855) (lf 10604216350) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777927) (lf 16845684774) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052579048063144) (lf 1071946878650351652) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 105564391079976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15570878660) (lf 91269867700262) (lf 15570878660) (lf 15570878660)) (node (lf 15906726059) (lf 9076843009546522525732) (lf 15906726059) (lf 15906726059))) (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 123159664394326) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972254741) (lf 91268592222216) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 134155988795496) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 756694358199435294) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418983) (lf 9150503887250951602216) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 1153055654555844622) (lf 2056395) (lf 2056395)) (lf 136905775554793)) (node (node (lf 1269907) (lf 711647914283483152) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 9150593966940080570422) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 129752439291926) (lf 7315693605) (lf 7315693605)) (lf 3473695))) (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 131952938975276) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 16846225512) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 1098969576328593446) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11342585993) (lf 10940039198) (lf 11342585993) (lf 11342585993)) (node (lf 3691421747) (lf 9150341752166807830558) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254355) (lf 74772696924168) (lf 65426915254355) (lf 65426915254355)) (node (lf 134706483601589) (lf 134148203937848) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161207443) (lf 918828892922937388) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 8855247897879028072492) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510338079) (lf 7305658332095684329492) (lf 6510338079) (lf 6510338079)) (lf 210014640652350)) (node (node (lf 15101075615) (lf 7527055287578597376016) (lf 15101075615) (lf 15101075615)) (node (lf 1441187619047702584) (lf 1008922873085821012) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 1107967979624726550) (lf 7986815079) (lf 7986815079)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 116560312827956) (lf 15772000427) (lf 15772000427)) (node (lf 16040681671) (lf 138001997414456) (lf 16040681671) (lf 16040681671)) (node (lf 7449960495) (lf 16375513144) (lf 7449960495) (lf 7449960495))) (node (node (lf 95117487743115) (lf 12215148598) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 864777998195752990) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 129751768203276) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440148023) (lf 140750776565830) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 47830836371475) (lf 1116998271643877440) (lf 47830836371475) (lf 47830836371475)) (node (lf 11584834534455200006170) (lf 7896026214343152943150) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821469) (lf 1098959680723943444) (lf 17248821469) (lf 17248821469)) (lf 3219847)) (node (node (lf 29140078338053) (lf 7527136352371890192400) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 108862657576996) (lf 16040911015) (lf 16040911015)) (lf 3522875))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125901) (lf 117660629778496) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 138004279394392) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171752) (lf 17181491270) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 25840603750411) (lf 14362632278) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098981675319459988) (lf 8264925063722461151272) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761883) (lf 90169483231246) (lf 761883) (lf 761883)) (node (lf 9150697582724241866934) (lf 1108013059601662040) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 105562780467216) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150015983770) (lf 9150539922645040398388) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 8707601875600417259542) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229559387742274) (lf 137998776336406) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15638257833) (lf 140748494667812) (lf 15638257833) (lf 15638257833)) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3293529) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 123156577386536) (lf 31338833174565) (lf 31338833174565)) (node (lf 15570878600) (lf 458779) (lf 15570878600) (lf 15570878600)) (node (lf 1941613) (lf 108862791794726) (lf 1941613) (lf 1941613))) (node (node (lf 1188959098322862084) (lf 756694357259911184) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218744414351) (lf 131956428636256) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 9127264264) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 17181802604) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 107212987924510) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322647) (lf 9150539916047970631720) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 675621311724306452) (lf 6510321749) (lf 6510321749)) (lf 140754200477940)) (node (node (lf 10551960965571011592206) (lf 7084306408210998558736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 918839885421969472) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 82468741251094) (lf 15906709733) (lf 15906709733)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3260771) (lf 1089541) (lf 1089541)) (node (lf 127554691580068) (lf 100067235512366) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947084) (lf 16846274670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 91265371340838) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885804043) (lf 11274838056) (lf 2885804043) (lf 2885804043)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 78074720927756) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 1108013059601662008) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1243039680132456466) (lf 819754099167117364) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 66524279119913) (lf 8264961094718503436332) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101321431) (lf 9932570644) (lf 15101321431) (lf 15101321431)) (lf 141303956250849)) (node (node (lf 15101075601) (lf 783705508321542160) (lf 15101075601) (lf 15101075601)) (node (lf 175926223011896) (lf 1117015861212676192) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449927751) (lf 1098960780235833366) (lf 7449927751) (lf 7449927751)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 136351522422836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966907023) (lf 138005084799032) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 13153992772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112709673787525) (lf 12886237248) (lf 112709673787525) (lf 112709673787525)) (node (lf 93091568025198314593337380) (lf 8855392005370522796062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 76971719983116) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 9003056051943247773766) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 1080976068271767587) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548443) (lf 8855392014166615818286) (lf 1548443) (lf 1548443)) (node (lf 827459) (lf 8560181044298291658772) (lf 827459) (lf 827459)) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 864770301614358544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 16845537300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841)) (lf 3473729))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884109) (lf 12885917760) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271053890756624) (lf 138005219033176) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419363565) (lf 15972810832) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96216999387271) (lf 15033172035) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 7527082322370501181480) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 108861181181966) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 140753863868504) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118209782145171) (lf 123154966773776) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 1080962874937835572) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 747680005273993238) (lf 1925315) (lf 1925315)) (lf 3244303)) (node (node (lf 88859811084653856798556166) (lf 105563719991326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 1130494776941264932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 9002893903664964468772) (lf 16712016101) (lf 16712016101)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 95669054717996) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679563) (lf 16845930564) (lf 1679563) (lf 1679563)) (node (lf 68727060930661) (lf 134151559610406) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1188972292932182020) (lf 819744752043212816) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 131403384938639) (lf 16107143280) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 129751499767816) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867093) (lf 891820483057057848) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724123619464) (lf 819747502097350696) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974220161174) (lf 9150593959243499175976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369933) (lf 738671706507608084) (lf 8389369933) (lf 8389369933)) (lf 2056435)) (node (node (lf 10671546511) (lf 756683910557270032) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 1098960780235571222) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 127554691563656) (lf 117659421818926) (lf 127554691563656) (lf 127554691563656)) (node (lf 121509793800333) (lf 16846340214) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152620) (lf 9003056034351061729318) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 9076473701182937939980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9150688575524852891828) (lf 1108019656671526968) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295408787) (lf 864791194952532022) (lf 14295408787) (lf 14295408787)) (node (lf 11511308769138242404392) (lf 7896071249239915102252) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826975) (lf 9932832788) (lf 1826975) (lf 1826975)) (lf 141303889133792)) (node (node (lf 352291) (lf 7822230214356251344912) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1130538755527983112) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 91270471270436) (lf 6912794663) (lf 6912794663)) (lf 3211577))) (node (node (node (lf 13221666949) (lf 3228021) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 116560447045686) (lf 59926403915789) (lf 59926403915789)) (node (lf 122059348295822) (lf 1130538759554515012) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040943791) (lf 134153572876356) (lf 16040943791) (lf 16040943791))) (node (node (lf 918813498284261508) (lf 13691543628) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996881045) (lf 8855401012569777553438) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 1044912086343942156) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775440087) (lf 135247849783376) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10256777044239291965446) (lf 1117010368419266646) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564827) (lf 1008901982364893230) (lf 1564827) (lf 1564827)) (node (lf 942187) (lf 1098959680724205588) (lf 942187) (lf 942187)) (lf 3416479)) (node (node (lf 99517145063557) (lf 9150539902853831098384) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758931077) (lf 1130533258775068692) (lf 13758931077) (lf 13758931077)) (node (lf 13282196222757368004648) (lf 17181212708) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178821))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 131955086458956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 1130537662727225452) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837160) (lf 15570108504) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671480971) (lf 16107044931) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258023) (lf 810740300225347624) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 129751902421006) (lf 1810587) (lf 1810587)) (lf 66528440295481)) (node (node (lf 7896026205551422750854) (lf 6198817656675055681552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 9150449851752004452406) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 8560036930209727168534) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 96218610196615) (lf 123155906297886) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 1130512369127571492) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803241) (lf 8560181053094384680996) (lf 136905372803241) (lf 136905372803241)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 112161729380396) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663115) (lf 2056272) (lf 1663115) (lf 1663115)) (node (lf 68726792429613) (lf 91264834273318) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731907717) (lf 1116982327450206224) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260750) (lf 7084306415907579953182) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 74772696727560) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329169461) (lf 5906235448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 1080956280485314600) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 7822203208151649861676) (lf 35737953558581) (lf 35737953558581)) (node (lf 123160135106764) (lf 8560027921910960783380) (lf 123160135106764) (lf 123160135106764)) (lf 1711436585662906428)) (node (node (lf 1302673) (lf 7527046280379342618640) (lf 1302673) (lf 1302673)) (node (lf 12819226783) (lf 954875279510765644) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 8560181045397803286550) (lf 16443547813) (lf 16443547813)) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 7181017131) (lf 11677958190) (lf 7181017131) (lf 7181017131)) (node (lf 1062962225558880396) (lf 107756703383579) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080994217999302828) (lf 655416) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1155085) (lf 12080021539) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 7896026205547059920926) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 108861046964236) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147507) (lf 1153049061109858372) (lf 8121147507) (lf 8121147507))) (node (node (lf 14295670933) (lf 1116999922186387510) (lf 14295670933) (lf 14295670933)) (node (lf 499739) (lf 9150593961442522431532) (lf 499739) (lf 499739)) (node (lf 1585320401457348688) (lf 17181081620) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1157561459784024256)) (node (node (lf 1400995) (lf 7822239221555506102288) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 85221546852364) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 9002758795676143108132) (lf 15638257863) (lf 15638257863)) (lf 3326265))) (node (node (node (lf 1006706695) (lf 3309943) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 136351656640566) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770662473870) (lf 1130538759688732742) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946281) (lf 127556637229126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891648401540) (lf 14228414548) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098981675319574692) (lf 9150666011339979096094) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248956297302) (lf 82472901722126) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 135805189939383) (lf 140753326932048) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546503) (lf 94567664025616) (lf 10671546503) (lf 10671546503)) (node (lf 2056371) (lf 864790092823658548) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 90170020102166) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 6641602578041397330052) (lf 9150593946049359642640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 16845553686) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145191) (lf 1044925280483213348) (lf 16175145191) (lf 16175145191)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 123159530176596) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 6124994647185017716744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663525096) (lf 16509747288) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745353871) (lf 16644595832) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 8265006128515753967656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 1044913185855307790) (lf 1826971) (lf 1826971)) (lf 66528305946681)) (node (node (lf 1220745) (lf 7084261372214724771856) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 9150539923744552026166) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 108861718052886) (lf 7047258181) (lf 7047258181)) (lf 3326231)) (node (node (lf 100617059360903) (lf 94569274638376) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995717) (lf 137999849816102) (lf 15637995717) (lf 15637995717)) (node (lf 1925227) (lf 1098968476817227812) (lf 1925227) (lf 1925227)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p34808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9cc13d824501ad3f9e05980d69fcb062406b4f5f88ea1a4242ac86910a93a267af8e889fc706fc122802c9f9301947e44fe185e207c27efc0230aed3f762db83eb87720faa776ceed0dfa1bec7544eed9d6e1c047764fdb855e0d9a7ecc6f30de23a927ebc1bd0b8e15da7eac7970ebd3f4e29884569fa301cc7d549b79fa226f434b89b69fa31a6434d89d89f9f21a43b04fcd8f2e20d23fec81b0ff93f2e7dd87f69f930ee41f580911f8f1f8c433875e9f8b090c14c480190ca20027e1c5770e2e1a2c2854fc18b7617f2436c3470f9621ec3e0486387060e9a3abc86d0eae207c29e47598eb2218a7dfc36f0e393ef6289871a879b0edc1e643e787720f9a7ddc8670fc53ee627b850908793ede0d981cc9f6b0dcc38e4fb18e2e3ec27d9c3b70afe0f327d8c6870a153ebe1638581007e073a7d6c57f0bad3eae12180b90201037e0b185350339036e06d801701bd3ea67cd853c9f4f14741e9843c9f4b17d433f474b87061d2a7d1c3750c421c827d0c36f0a26148c7cfc53f1f370eac7cac823104a1f423a3c4b9100a1e123a2c0130e8e1d127c7c53f1f131cac7bbcefb10393cee2628f3a9d1339dc72186f91d113d7e7af8e410dee39fa7afc7010dea39227adc5810399002e005810b1f35002e08580650016396a24ac48f092a142a7a9c53903613cee1888f8899d702e414781008f770adc1b347b78a3a11023bbc6ad0e21002e0058f948e970dbc1d5400d8f1e1eda005c1bd0eee042c045805f19e200347278ceb06220c2c1828e731c7e307460f83c100ba05e40b4815b1a6a39a437c844908a2113c1ff8e6f1cd616b40058dc90b4201647cc80b906ce3cec32e86790bb209ac41d81e70e960af43dd83349e77307460f8e7507661cf439c85470e22142c3438f3a99d7042c0068e4f00be33c42e681bd0116040c044805d1ec2082414b828f05260ffc7348e3f1cde09f40cb8c1d183e0f047c78e6a801b042c2e681bd0eee022c044805d19d63d8410383111ce638fc1e381791a6a39a437c8411001a3dda675c10b00be33c40cb8c1d183e06f43bb808b0206022414782931eb60c440fa83051c7e39cc1b383c702f234d473484870df210440068dc90b2a33ac15e81e104d60de40d88e6d0a7210b47a94ceb801200046758334801b16340068001090e0b1c1e78f5f0669340e53c80c1145133fe67f8d030dee33f267fc6f90dea33fa7cec8490f751dde08587771f3701846c04777821601943bb8e5a9f330efc0dd805900593e5e239850a9f1b0b5416c836680170b1c0054ceb82621dd43db400b801600042d287010b023e323bbc2e90216040c031805f00ba1ddc7b08ceb032e040401383f102ed1dde3bb8f958216018c7084f938b3210d41f14f918a3a142a3bbc7770216022c081805f011233c47278e691f220ffc7354f419e8204c23bac8690ee93e4614b8e6f183a307c71f8293051e065c174805d037a1734104827d0782173c7c7c7010b4a08dc02c8449089e03e40168125024e0d9c2858f8f1cda15ec32f86010bae192c41a884390ce210a7c7c0590b4210d413583e303ce146442cc37703611d3e3a788589f1b175c0e7878f106d3e2e405878f90d21e3a7c4c6850dcd1e5609083668ea71d4c3ca40bd831202f27c3c10303613d6e085808b02f2018c032805f00ba0034004800119e2396c7088d351c7e39a422881bd0b9a121c73782091f0e39ac1138dc90b1a0b1c7ad83ce9f0f0034000857f0b4a1c042eb8f3d079d3e1641d880d909220327a5c2cb16cd1e067a587809efb06f47be4f838a363e0620b843c9eff074c0164f7d841217042e6840c9ef7009c0bb4f6b9ed61e027bcc641053d1dde174810b00c2018c032805d001a00240008e5b1b0238440bc81bd0b9a34d47348209090e04b43bb874b0fba0f3c2bf858d1cd63dde1138dc88ebb1e043ae8f75903a14fa7b9c5cb04113dc60de820a9edf068c4f74f6d81fe0a7a7b5c87b10393da609b813d00593d9e121829e9ecb147424e4f639e9a14fa7b0c1bd0b9a082a7afc7d910d21eda7aec51b08793d6e0988f598fba3d5e4248776908321744204f558d0a1ac27a0cf410ee93d4e006800109c23d0c1e54f5190d21f627a7c5cd0411200e43d88028f4b21bc3d24f4d9e0a207a7a5c87b10d5201e4128806900b1d644024f498fbe206c3c94f4786f23ca27a2c4dd1e871f647a0c86910153cfe2fd87129e7b1f6443488369e77123c23f4f398d320dcc38f48798c0618da334c8790cd13cde121829a9e6b090c31981d504e53cce2e186e290f321e443d884c9e6305041f084a29e5f3bec4354f2d863a0d6c1514f2b837e07041b34f29848609da793c41b0a153c961a6829a9e270e047894f239e2a0e9a790c1d106f609c23d8c86f0f613c7e1e183c50a153c7623884b89e0f3c1c3354f1b855e3c66121837b06cd3c5e1968699074e1c7478acf050f993c4e15383008f2f219c3cb4f11875e0eb2414c8850fa70e9c3adc75b0fa51d0e3a188290ab13c3e3958f0d91021eae42887aa8f5321ec3d44f0b823e00b2784c473093d3c1e4278f0590de21b2781c183070a0eac0c98f018f963bfe43d87809dfb220c3c4c8250f113bee43d88789df30dec1394ef787560ebe43c887b0f950eb61d7833b0759150e0c18527070a06422a0c54309c6150277ac41d08a9) (ReplayFast.packedGroup 6 0x21766e682171b6d21462e38206906713bc41948498a621aea419c4f308ad20c678f908a82a301bc0a8482f8b564042416c5ab21250fb603883ec904b0dd48034823877e408a40dc3b9202d20663778fd8902f06cc7ad4815835a3dba409c51d1e6106360c1818c8327060c0c941cb8366072a0e7c1b3039d0f261db83c887970edc1e543d1876e0f42407c31f1e2506560c181948323060c0c8418f8306063a0f9c1b503e507be0da81ee87df0ee41f747d58e0a420a3c5c7d50f151f0e41287c28f93209441147518f921d423dfc7c90f7d1dc63e487708ed71f243b547698f921da23aac81b0ea91d3640d874c8ff3206c40747eb90361faa3fac8510fe91e7e428879e8ee721443b945b990ca16e23d7c86f0f5d1d2643787488f8b21ec3e247b390f61eca156c84905591e8642e87a08fe721743fc45b9906616e22acc8310ab11fc641785588fdf20b42ac44ed903213b23e2c81309d91f0e40b84ec8f5f205427644158fe610523d0c7ef08291d563f88414868f1f141a347498f860d1a156c7af055909063d08240808b1d5402240138e92004a3a6c74d00251d463a88012a07f15b431b4fff80e240fa105c1bd04153d7e0dd8ffe8b0f1c5c7af403b8b0e00ea7eec0711fb9037e0c280de9f5f08747d74f93877e3e4a675c07d19d504a60c381288d231c5c348424f837e093a103c1bd040d08160de820483cf06ec0f341e5837607920f0c1bb03c1078e0dd81e2840706f410143e3877e0f8a306c7190c190aee0e082ba88ff0f1423f41df8376077a0cec18503393dce0408f729ec302147b050a586b60d5418a4fcd88e6131a13dc159005907c62d581b51f9a07c213ac275069a09ea851c4f308b5428632a8678a01f039c0a7479980da06d48278799201d41661db857f20b1427e0209020a13b01342034f1b87363c6a3cec7c90f39415e10b9056a137106c2205099882e110284bc5c30dc142563018ef490c3180c2bb477f80823eb479e90208da31b44430877ea127085c37b80971f9b3f342eb4f73837a0c447b950918a021342830d06102a9423e20b8454a0430edc2bf9020a11b062c0d8508b9f62142c093847e9ffb048c2854497892e3ff21e7c3b7079d4226223850aa10f06d40f85057836a16ac82b5085820a02427fac081037a0c447fa50838b2e3d52840c5a907d541fe0198092a0fb03e4016507b8b5240ba83cc6050a1541de2cb90758c0618d2260cfcf012512ee26084baa0e7113c28548698c0220ae3258559108a21a4415500d80da4032838c51d093d003e00780e88aaf192c2ab86d09f1f14947c7445d892e060222cc45909f61172433c58909161a823b6c8670ed9211e42e88468f8321ec3e08346a0df046c836c487008204c2835c5310a9141a634286e087db12bc1f650678c0619b431c50658596122c09843ed877208542db83ed05de40fa5afc1bd16bd128e36d83188943128427884a2a0a701c482950638236121c0aa84dd20c31dfc3e48810a0bf1b6c26643eda06e0fb282ec50109f6131a82dc34d05314166020848702360f3c0aa87d70ef3219c3bc505785de07c282ac501098d1f7e3f587df0da1414e81e9037012d414620b845a812f06d404b47d98fb2121c434880b09c118963008624a09f046c0aa504d8ad215ac0165037a06e1faa825c4370866142a25dc4bb0a151df6299850a899f1df442484cea093013c06b5047860e0c341b34fe18a963f22430c7c910c1217e434882b0ab11f7e40d885e841306f4104474f8e9e1f7a42dc86710b516d60da8063012f16d47f04095812a000404b5045876e00dc1e7504384960d9a7e7cfcf0fb1410601b902aa07f06d42db81f0a07b0ee42d984ad07d940ee02b8180a0733d443f2503790361e6a81ac4fb087540ce2e18f33206315b432d502f87d63eec41a502d8ada1ac2815c3b70b1212141e750298ed21f243f683ea87d30ee41f450278a6206c2267c3b90fd20fa2266c4cd09f2133a812c4730995408e342859d0aed408624383cea03f40640aa501d806e024a80dc04f1fcd404e17d901282a30ee41f681512033402c3f450178b6612d41f65001a00201943b3c83d01260c6e40d876686330c641a9831a9f5f06cc7d750158d620acc31f5013836a403a808c1b505e2085c0f88fcd0bb11dbe42e876ea01f16ac03681f0a01b06d408d82ef03e205543ccc799201721243be42e783ae0504171c2e706960b8a804c1830a4a0e4c3948efd03213d3e29983f1098d2d7e0428f4e9653058c29a84ca964b2ca45af837516492ca61b7836b06da2ca2664c3850a4e3ea235dc41708ad1ad66628cc10cc6332231fc6bb0abe1ad231dc63f0aba18ea803c51701823e8c310825f200b21cc3d3c8510f4d400e22e845501760402800c5a90bad3ffe2d081e69ffb12442854ffb81660352787c6850d653b4e342859d0d65082e1ce839f04153a8e1cd83129d4315d40164e9f9d3e3a847518ed29db7156c76ac55d0cb53a8674f8ea09d471bfc76d47e39e1e0a2a0e6c8670fc60faa01dc1b30076095c0e64e9f9d463b5437e8e9e9d471c0437d8ea29ff31a147994e6f81660402374c0b301b11b9637285670dd1197e7368e6f0cbe39aa7fbc1bd1feb172c1054ff3872e3d9a7f8c3bf0a32146c1f14fef910a1f1e1a387d50f8d3fb61808feb90fe1ed643287b49fd3)) (q (ReplayFast.packedGroup 6 0xd4c170510d80fa00b2885c6450cd1442643a87c90a7519a6334872aa20f135c2a0510587261ca4881cefd0325440643e8f051e7143fe1ad8272a1fb0d5413950fb8a2a1a5c38f50f99e5e1c7a87bc7030eb31d6443f50f58f86220a25bc471096d43ce3678728a1e30e34877c6c50e51201e40388828feb167c0f0442f90e61fd421750ed84e2091c31a50eb80aa077a6b8c1450d7a0c5a66dc1f5053132263108cda990316540f04c7f9ae23204038806f18fd32066b88c8900da32026b8c06100c601946b84fc780c616dc0498fc707dd3d1624380411e8a0f3a874c5950096078a868d0d105920032810c59120413c2e03d8f0a8243048415d44dd80fa1372005c00b012540862dd86710e1617f2260c4c120553f3e019907f1f9e408285cc48b21713e3600b80b91f1a07920f8c07d03e1439e2d587011f5943963e087a304bd42b601990aca1c701440f150e18f960eaa86fc22703c91a2634482baa1bb168402c908aa1b701542cf82db03c943662d0805907c5435e0188fc8a10b093c1b3478d824611fa2d8c03100be4212005c00b0129073e2d881ce839b07343c65097844e425a839c44920e543560888ffaa1a30b2486850d38b1a0f32868c58b039d405e2c69016a19f16bc018810b1f91433609f82e09fab10643064791855e0c5a006c00d066916c63c8813083df16c40318109050602447ea81eea197020484b50c98b9a081a1f5c5af00ca00c408583eb1f8e023a81cc42307d640e41e650c780820b1c0e750c5855e0e6c18b50c389de132a860c37b1e5142fe0ae8128a17b16540f1477d88e61df285bc51d213142c6021858d215a0b1c3f08753039d42b624383ce86730b1c7d7800d0671429e25783eea12f17042ca908b8412081c0f28f1b03c5418e2d081e4a0b316840f150578096077a81bc53320a1403e29984c68f233d5c3c8444580c6086483f443f887e13cc2224dff808237fa4efc5cd01ea081a4edc9db13be134c4eb48518c6219e2416cf81082e13bc22a44dd852e171c7b841f1852e2142035c81d0a7901a6673806909ba08a403b85c104120ba40bf817d03e201ac81b47e78a7a1dbe3d7881e89bb20b40358dc907ca101c026876f202237346e5846f0b520fac3f48fbb101a20d46b08dcf0b3210e41f1848102fa13742578d5e8edf1dbc6fd882d00d601a43f385c700ee02ac0bf817d0412347c6b282e9095e42bc1f447e7a01e20b23b7c82d07ca101c807882d00d2171c03585a907d61f9c3b7804d077e0f9403b80ab02fe05f4103827d01d202b4432908aa01f0f9422c4f3d8cc63742703c2af05b920b66e38dcb00d202ac5af85cd05d210044168dcc9bdf092c2bb482d905a05fc6e4817d1bdd380627c850108b537be6e28dc31abe34542bf8067213e41643ee8f51096242d47ab88371bae41bc1658dd31bde37642e985a51ba120b638086fb105937a635686ab07c536ee24c83e29ad70cac4dd4d178a6e0672437c60b016a093a416c6ed10de41a46f1446f8e02370a0f9cf3d0ba501a60348ce682a31c246eb40699b6e05f44168dc91abe0ee4055817f00d2101420180a90b6e3f746e287e50fce1fa43f68f510fe6402c406879d03e612bc68a815108de381a416cdc902fa05fc03481f18806371a034c85d00d2357c8568db680d336dc42e806903e220b482b8dcc83e301a46e58dc7080207c468b8dcc9a4316ec2c7866d0bf907ce03481b502fa05fc6ee8d631a3a0bbc08d804103e6403c3a2446f8dda37246dd8e0108de109c32e8d6b09b611642438fc10b1e34826b5c4af1ad634242de90b10bf936ee26b84d913aa20cc432849c82a316dc1dc8069036a046c020874501c60542416cdbb1bba37ec6b1882d1bd1415e43786ed0e021bec6ed8de30b9241a281ec4271f6520b6177882c9bd337d42008de89c0f121c26e4e019fba3f2c2354dff890e0f2a6f8c5910b7a1c1c2fe4ded882e10ea6f5c80d0fd1346681e84ad1a3135862bd86650ba5348e2cc83e29a331fa440684de8fb301b482b47998fb2427a0f8c1f11bd6381c6b290b71a3e0bec83141f18b561e642bf877f03e2342417d8d228f3335846f88d1905f612c43cc4d178b5637b441a879702fe16ac68b90571ac21dfc6844df38a3212726f7c6631ba237546e98dd91bad37b62eb85d90afa15fc3318def1bda37cc6ecc6850e0a425a68bcddf0b5637746ec8d17214e427c3bf85c90fae1bb437d87971bc6421c34282e90dcd37f628d843a905b15fc4168e010b5607c484386ed0dfa1e5c6ff88350d0a3d6c84b86631bf942ee09c81289e2715f437e85d6807b00f478950b98b120f3a856d0ad1b8542de6fd84b11c0d42d66e584b11ba942ce29b839d033942c62c985911ac235a4020902a9ad7358c2568d6aa15f1fa4805904ea15b0bbc79850ab882e42a605b80d6a14f376468b8ddf1bba21bc3bf50938b7a1c1c834508b837a171c104802d21070ad4094485d90ba370a2edc78b09d917662ed854b0bb140de6af8dcb095e0fa43f4900b209e34526f2c599213136ee6ee8dfb042e36ea437c86f1bca1bd46ef482f8dee20ba811c41b01793cb61cd8f2ca02f10a41e65011820e32e2803c7cb07513f6677f81909edf107c22d4f5b8afe1752798cfdd206e3ffa789c4291f6521ee38a86850e2521be37c87011c0d219627c850108ad) (q (ReplayFast.packedGroup 6 0x2f8608a809900752f466248bd117c2061c27f84f70a0a06242028403093a31042648c4512a7121c257895512a602740165067a0ce477600a80470075419e612906717f6085c6085067830e06240de807720ce00b48edc3c1080d47660c381890ade15c4016486189b227ea2c5c49910c1073e2c582cd039d475e1b0834f0312035c06d805104e547560c38189037a021401651d384e6474628484f70312036c06a80530875473603e91cca39f088404a51cd810a115a8e5c52d032546f602a91bca3933c041d450c9810a43228e3c7a70f9d3f1e2578fc6957f00ec1b084ff06ae14145dd91c7179204145d8807500ee01e45ee82991832308426484af17f62f741ab835d030a304418982ef157e03945a351c780e601fc03e807b176230645fd8bdd18420fb460851058782115a863c3c108a9419e0c38189077e0134016504d8caa0a6a815c36106ae06240c2810108a20a6a7d6c0f5022d3d162969104811b1d840464ea188a2045a005c0310015249e03283ee90c30b6c0a143eb8c063f5a01dc03b17760fac6128c2118221c047a28bb100620884005876106363d443c7883d10c20efc1e08c15183216a47d648618e02249c60a857f2056439c7d68ea118622fec2d185a5186a165c34281bd10c230b2493c18703123e644938bf1005a16040de85d70b562fea7a2c3eb184a3d140dd81bd17f608bc8264f4587d630946108c1120ce1c040c38189005a0efc1e08c15183215fc0bf817d179a2f742578f44a0cf01340258049182a2fc45e6821d216141360dd88ad04262fc280bc3bf1f730f042064ea18b4e1bd42eb49b58afe160460a805917e1252e0ed8270924f016402b8bf11f5e2f323ebc187031215cc75043eb8a12061c27b818907d61f5c01683bf183a10f45dd83bf182a10a446d47d7807606ec1a7836104e215c42c789270c6d17fe0c3818920990fae1f58c15136a0834017801b003a00ec2c78bbb183a3ee421490170bfe19b483a45ff984230541db858f09ee0d742828c2d124e17f461d870b0e1230c424d8691186a1624242902b0d0215dc2d6894b0fae17fc3a150178a1213fc2dd85bf08a92c0e2b2863c936b0fac60a802f0076163c1b0834f184226d4336860316062ec4025804904e22fc45e686390b1a121c21183d10fc21d4c8638c10960726d401d858f0c0619b41f58089184230545dd84f70a0a30747dc8429202e18e45e6805b093a074c2438b02936b30841f58c15005e2eec4da8bb1183a10a480b8bcd20ce37fa80bc02f00aa2fc480b90678fc21da400549b587d630546108049179a121c28284f7093a012c5dd8c1d1f7210a45818bf1179a0d841a7835706ba06240c280a104520a6c60882dd02020b1c5e4810713690fae01d8bbb06c20d3c02c8271009a2ec42c783d707fe307460c83eb20ce30b2493c673187500ee4938c291776471c60a804d176201645f8802f0076471610d8c108077471401d51c7977630a4493850909ee14141e3842d0886471c12b8bf100aa2f34610849d090e29c28e3c4f70a120f1c2218bbb185210b41a7836104ee287a8e2c7930636002a8e1c527233547062e08206a37f0f0422f4927869e0d8413b850909ee30a45dd91bf08822fc412b8927085630728dfcbbb185214240c384f7031206ec7cc802d0886305421688daa37b061c0c481e30376158401651bb870a0ea2493c1870312249c494802ca373173404290dca36f07d411a51b5827e06028d9c5f70302015411b51b18c4e18b42bb51af878a0f0426451ad8b32165c24d51ab8a2644d28d4c5350db605d426551a78e32182428551a5837e06f414c417387ae10420b6c16d02e600b28d1c47309394686124829ea33f14948778f770a7943be1c690eea33b140427d84caa337064c130cf6b0a790976130833d04b9466677d8eff072645a40c9864101c2117a848c5332122117a8cbc4730a660fc47a784c920131af40a29008a32b07d414e5155814e4552892c34d069207dc89251938ada1ae28c8c59f03cd0a860fb822c853b0a841aa829ca31f14cc0ae84caa31b03d48c5c655053d46260fa8318a30f18fc749518583ea460e852829aa3030e9c8bfc3af0e5145f672387f51b8545ee3d48284a2f3172c10251778a263ce28bac23b104945ce23d8128a2e301f4101516f96be11628b6c64522d145ae0b48316a2d30e4c296872aa2cf107c05e51658b36078a818c5672061458e28b8720a1cb08ec8724fef8d8a0a9c7f78728a2c3048c3acc68b08fd1c0e38187590e513de60708f78a2bf1f043d1825aa2bb375c74781e18b3607823d6c7890f5943be29290ee9f47145c7d1515b83ce167c388515983ee00b28abc65501ea116a8aac5f7046d454e20f80ed017945460f486bd0631453e0ff8ea2a29b18bc3148576a24714a4891514b870e1ca28a4c32b10c5451e1b9869f0e3d450e0669142a28b19143955143818e00b28a0c1d1045944fe15782e0a27b13ec220513b9e461c7a89cc6bd028a0c6289bc52d21e144d61d38feb9e2a1c82180c3011fd61ca2899c13f093d44c60f482fea25f1ed43c2512d8b8e0812895cefb0e5544a623b8128a24f084470a512581de0a62891c6c30e51448613b911f84e2166c0f2511d9e0e1c6a88dc60f0e4144660e882dea22f11cc26451159fd60bfa889c3f90aed44460f582fea21f) (ReplayFast.packedGroup 6 0xf8a907c68b0aed483603b8202a4170f4c21d424f8172093a8fdc51d23f548260fa80ab0469478e31091e2a40f091c7ea520587023c8a901c5f90cf148062958192904b0dbc7d1882510ee0d0c8ffc75b075547f61ce8366a3bf17e48ef51fb87a637b28fcc14d23ef14ac0c84f078c3211947839162a3eb140421d51638c32458a8f9c3d323e304fc25051ef83b208da8f6c2af02c20c5a8f5c641050d47a61e984a0a3cf15dc8f28201062909e61ad8278a3cb1b5436c8576a3c7030412f51e18c9a19442bb51df815647760e88236a3ab14cc22d51cf86f607748e6c24304e5194e1f884cc8c9f193c32985769f1b06247c6510b8722442a792c3971e492efe1128bbea3570dbc8d550cb844e432a8a2c3912289379620b8de49e3b148c78e518f88f6463a873c21721cd44661bd9118a157013c85550a780de429a4efc08513bd0ab60dc82ac848306dc12047a187761e8220ac3bb08291d561dd8754a1bb14b486e50d3871a434a8e2c53120a1451e2988fe48b63170c2d850df8a2a451a85cc04121713c5e2ca90de903701bc40d4eed86de3c5a753ceed0dde1bdc37a8ea6a07314dc81c4c158b3630525f0c59d17c144ce1e091d4a0b3016482c50e9845643a27afc0591ebd44361c98eff1df614b486e81910d7a051426550ff8a22118429f50f390ee1d6c3a550dd87261ca286bc1f51d45434e29490f2a1671b5436c91b0a1630db41d250678a5a3bfc77d819105e61ca281cc39f01fe0672815c5250a7940a6356849e9bcb379421e4bc3978615dc38b82b31e31406e1588dba978707e43298f368973149c26b814d0972150c272826097832f0c5e0850aa02705d48594fe58a3615223a3c74703210bde77d872b0e4e13ac17b87c09e4b3c941da4fe18a4e14fc7c7881d0c823bfc7f980e103253f7e29e8fcf9eee1ca278ec4d31e39336e1cd8cda9f6f13bc27c8fb38d5a44ca7adc161073a0c4a7a4c35b069607441394dbb85360a7c059910c99c70dec87f82de98930dec0e890ff223131161b790fa98830d541a4863104ed30ee67284ad19c530b620b8c21088130a603e8ff69843308422d4c258eba064a610ce6f00fe115260ec6a50aed0bae1758284982b014413681e6980f10c421a850a9807165c1f54927806e15fc2d4809320021d843af8f511f760f3c26a892697db044480d4be180ae36ea5e6c2e905de0bcc6748cf91793172c1044bc78a3a105c3be4bbf80ee172c86e405d830e062402e409187a61042021c07b02ed00be0178bb117c24774614809d00763f940488439008502460c4826d01a9010e5f88c15008602425ddc63101ad1e4e03f902a8ea700947ef41cd8a1213fc0e6865a81232f2c614818901ae0354211825104da2fc42c683cd1e923eda017cc1d18521e4c60c802f01122f2c204809100762eec8678c2d0b7630ec28484ff0b62073607e8456812330a43a98793183201945e58189039a10e406e8fe504a209b40818bf101221d843c78fe11f6d1e4e1fa8792902f19b432d479387821d4c8ea8bfb00c600bc5e58c29030e062401d802d039a0ffc0dd8c1517e2163404987611ea21e3c8698fb70846300a3a9c0150076013c5e6805117e2014c60a8bcb182242c461041ef8c6a034c31b402f805e309202ec1bb00a200b2017cc1d03de00bc603805d00a6013c5e58c15179a1d4c5e4805f1f9e30823a9c111179630a42288c2d0b4a198c7ad88371ea21e3c5df875301b50176603802f078207bc5e58c2923aa1e4c622881700ba2f1c048405d830e062402e8063005a06ec5f6481783de301c3c98c45005e0f048ea80891796070c1188c410122017c40b4c459852062408180d50ea63d245df4817902e0242620cc29178f1d847a88bbe902f061c0c4805d00c600b45e38111111d1e4e01783c123aa301c0f78bcb031203747f282510206310440b879306360244031805f02222f1a620cc29031203741368bf0980f07bc0e68c28805f00bc0f749b5a05e3c4a017cbcb1852062460c80650b5200bc0e680910ec20c6c7a8878f107a1d4c5df80dd136a175432e863a977f108c21c8fb318291d4e5e58c2904a209b440b8bf0839b06245df402f80ca30a40c48103039a00bc01b80d7087230520e6c103179630a40c481cd01ae0354211843904a209b460a8fb317e21f843a98816839b040c2d48bcb00a22fc40e68053182a26d42d49038839b036c12881cd102d300e12880dc977f00bc01b8035182a2fc421c826d01b907be0f78c190076017455f8bcb184a16a486b85a92052473c5df45b18c0619bc32d41ef86ae00ec03f8361010a0a640418023179630a45fd8bc9184a2eec5ee8c1d0b5600c40f785b1185a1d843af831b0c0617147a88797107a00f48098c15186a208c618857d0baa197432d4c019ec61c825e8cf4d0e412f2e49c8c2892ab30941108c10927324e4106850909fe25544a9803b176247345fd82151821254e028895292ab24e45d891c517e1219e28484ff08b5003e00781548e9f1d3c43349538b3609b40f1493982fa05fc83391dd09fe14145e884050806132449c8c1917ba141427b849d184206240c38077037a00b42578955179a121c60a493989fe1414264835706ba0c4c5ee895305de308460c84af013a061c0c48939127600b24a9c50509ee12740c381891796301c60189531801)))) (q (q (ReplayFast.packedGroup 6 0x51418e52eda25a4bb2978c86509914bbe8bc8f610406020426652ed9ec245c422c52e1855e47ac78d871725c10bf6142834505f90b961ad82e4a5d70dbc38f4b2389d61ca2559cab315c22c8a974c1e906313db632a8f6ca5cf1af486e52e5828a194a95fc641257d4b8e0bc9038a5134a2439352e1855e3c6c1cd871923cd4b7e35692dd827e0b8a96dc5c30dd5307694d8c1d05c509e61bd827905b94b662fa840ea5af23c42bb52d58d56076417152d38d4a1c42968c3f308114b3e125923ca3a3474426452cd81ca33ea965c3f1081136660728d98a59314ac78142f585ea2a4a963c1d705b94b160eb82e28467028c11952c387fe10fa858d0b114494b063188272a57f038482852bd80a6127295dcae701ca2a8a95cc6bd0e1d4ade8c7802ca56b05dc0c052b3a27a06c2958c5fb0e294abe0be91b6967f0fc422c4b2f967e2cba94bcb5f099949fe0b3901b87ee1332099c35306b6406a097c133000a04ba17ac2f506de0e1c93f82af252e0eaa954d0dd25473bf40c8529787361f2c77f8efb24ee27dc2968d71a1ba35c40c852838a6e195491c444389e21404221527f85ea040c0d8838706de0eac3e58efb14b6434c89e8a86a4cf04fc1589294a47303fc8285233838248ea912c387255d3de68b48f79239544f60b19038a2373c1488d511189de44f23a0c35305b90bd651c82f50e961f3478287cb1df60e0c39e911106de2a3c32292250e4e296c90e86bd0e1e1d02888ca39070e0bd41b783ab0f961f347828efb0e7a040c888921d247248cc0d85239a232296c91c8a0ea4670dbc1c383ab0f963bec3e68f05243a4a0c0e0835305620e1c1d587cb1df6296c47890d3150e499406f521d8d26490c38f8a9109c643c452d42f585ea487451c9225870e0dbc1d587cb1dfe2b844fb836f070e0eac3e58efb055e0e747ad816103d20c5c35e87290a4206740709296a43b28e488882f4a4331c641238366a3d70dec0ee86ab05bd44461c1836f07561f2c3e68eff1df63c14888928d25514446157839d1eb6058418b86bd0b961ca429084e3033a1c7c07d86932232081a6ccc1831dfe1ea491987c085eb0bd451c4b3f967e44dc55942f5a43a0dbc1d587cb1dfe0bd4629c9f715c314b490c42f5a22248741b783ab0f9a296c3e5922505ea038429b87a9144a29d411d90510c820bde17b828685eb2b84888921d06de0eac3e68a5b0f963bec869922505ea314c09a813b144a23c44768a75150e08ec8bd853505ee1904932905098a717dc1b783ab0f9a3c1492187cb0f4a0b8c0e18a25047645ec17b825b0c82183c33c42f5a43a0dbc1d58a5b0f961ecc3d4873b15220c9c95186c51a02314c94481970f820a1417a8d9895c3444490e836f07561f3452d92250f961ea457080e10a6e289453a8a0f047641440f591ea95c3296c570927f22f52b86570832524ce45c467652af90d621dc3e9d0670fa54ab61b79274a55717d43885111a2223e1a954d1cb13ed44468888a38a527057c13d51118e961f3c3cf87cd1e0a1f2c77d911101c20dec1b79293027e29fc52d922d0a2a434c9218721150e183c06f8c4902fe0d4c50782df064a07ac0e182230b9e4a961f8840ea5271d2c3e68f05222203841bd836f2526490c170835301be296c3a587cb1df6434c543529386de1d2c3e68f0525264a92888d11114714a4e1bd81d1252544463a587cd1e0a1f2c90e836f23be4a942fa92430e221af452d9111141d4a9639d92a4a54f186c11d825a8e831d0454883271c954a9693d8e4aa5471d2c3e587a9051608ec51252a18d4a0b8294fc37b06ce0b740ed8fe2a53b1aac2f48714a537077494cc6ab05c54a5e8bd8a24a52b0564894526581f64992949c2dd05c63d24349860f0e394a461d2928f9e020642888c7b30f5207ac1929110a51b28e407289f6a5170a943e05289868a0a0417f5287871e064a83ec0fd20f94a160c382b11e314a0e0ed813b05c54a0667691711c154806072838f240149ee940927b162d4a061988325170d44468888345050949fe0f58a0ea2f70e0c3a5823b22f61f2a93ec6b105c149ee1938af8a4f306c493bc1612071482e28e920aa4eb3c041d552098bf24822939c2e324e3416425051f3a3e629fa937c145030149b60b181b0a4d7180c139526986f60d6c1698270a4834904390526796464974597526581ee00b2931c5fb217949862fd8710a4bf0fb4733525d83d60c94705525b86b60d341b08deea4b30d6c1a682dea4af076492ac0ab046d494e2b1856106b60d3412482e105be0154928c135005946fe1e191bea49f05e4170524d8a120d6c1a69246a4970acc348524999ee041464b474f8e9e42e2923c2df05c2491602a81e2a4871a4c356871f2483145453f523f8e4247fe8ff8876a47b1074306523b856200b291cc3251c9548de1bd8f191e560acc2bb52358a3a0f4c8fa849aa4670a1417a818ca46308e412f51d18a021152284c29b244e0a7a27bc4f70a124744220522f80a61042916ca91188a29fa6f7cf2b1bde0d9a915c38507022b02914c0511ff548761c1921ca44f01f410452259e0a3e8c512522387c61042910cfab1cde3c8290fc51714e948761c08b48a4370acc1b351db877e476a90cc0e503252d565aa80e515b5485e13c82e4a42b0fd4204521386ce3cac1238576a18f0f0c863521180a6) (ReplayFast.packedGroup 6 0xe3c97e8a8ea3d717042fe51798a5a0e4c1578315187645c635e8145255108162de93270dc500e601c8205072e0e7c7c34bc9899a01dc5e4512f8c8245a288cc6c31e892f0e1f98458840b081498e4b518bba1c4a102c039072a0d541a9837b02062f0c10281d11e4209cc5a882dc983b2a3c51c932b13ed2d460e88f6116a210e40bf840896a3412400f8f7102fe170411b420580720e545e181e9040a45c490685c1072a0e649468b51141d2f0e01c835306f62f0c01c8395183a296a7fbc6310cf53e3623c86d30d4a492a7a4d14d19f348f42bb4ce1882e3d0260eca0f00720ec470d81eb14712f0e0e8912f04592e06385873685eb05f426641cd872614b4045d2a322d100e617a8a69011600e40e6837b076a06f44788c1d19c2090c1bd81d104e6183c0178bc296272e1c3618b80839b022c01c8b13040207fc0de81cd239e23c498a87170e3215da0e6c1cd19c30dec5ddc73707692c4e0458039039a06841bd83b504861cdc32a8ff30a1203842e58bbb0726472c3c4888316252eee5518ac115b60ca43628e4896272a4489b8a5a839b00e404581bd039a07fc1008b130e3215bc98a4b13855e47ac1bd8b13062e05e417086a525ad2c4e478931e839b00e41bd83b50e62022c1218b5f16260a7c2e382090206090c67080250cae1d4c38b81cd246d2c4e045803906f60ed439881a10486489c5dd8b1299cb060416d87109627489c2e085cb0ad203840de907d056204d4942918f0a0604a40be8ae715462be458986cf1e892eee2b2855b06f64c42045c37b00720ed45dd8f37011632ba670c015003e0dec0ee827304e218cc06b4caf8caa1cda63ec393261d022e1bd83b518fa0abc18a808b187531f652d89f707164c3a61dc2af06252eee01c824326312d5664e807319f52d265dd8270807300e498e4203a4ca345a01cc37b076a00e410181d103422d2415781fb22320dec15782dd11e205e409d813f026a0c5c7f187d504e52d260e8837b076a3d845a482370b823dc403e808103a20dec081928d13ee296c61d911905ba2d54385813f15221ac434284cd150e05343638ce49877005400f835b05663d24790858f01ae18ac3a94b499ec2040c7fb807724424a344fb8a5b02fa1334543814d18763382101c0390342080a2ffcc7d195e042c678428389de13cc22f420386f60ed47c68203055e17fc18b8a0f0b96081c03e8025219206f45a4828316aa17f45d8c67108b12d561bd933685074a3463e828319d92d26157837b263e1c2490c8a0f12ab25545d845ff855e3e341bd808102f2056c10382dd141e15a42e081db1fc617fc1b38ae797662b566098221184d080e86481e9040a44b48bc820322e217040408ad525de2d2256acae719f22d440728b55158242441948ad5249f1b1c7244cf995f24aec66f928105e633e2573c73115ce4a345a84f8da41a01dc15793229c1f31f463d810719212fee35882de979b105c22f4b5198fa4a04141c22119e900e601c81d1015608b201cca39050600e2486cb5118250a0e0d08103055e0c4c0be831506f60ed40b2817902d2056c16e82e11bb2283c4868c131c1639141419312921b07740818b51179a383c5fd8ce9253e03944864e0f842a31f41418c98979b3e340804b5197fa08545d9408b855e0dec382924e807300e451c808b14b51d3e7d58e6f04ed022e0d0837b076a0af40458a0f03d64ccc705408b8dda1cc45738b51190e382c04582211c2a1c243858e191c2e384c1798d190d0235b4707817907fe34943a78e0c8073027401c8a388b6316c4266403982fa06841bd83b500722f3299dc6c51e892f3699d8bcd257603945aa8ac103d60ca47054bcd99da337c679933d179a1be45c3533d99da337c5e68f4515814cee3988ae716a24a34674403982060684080837b1fa239bc13881dd04ee05fc0be83b5057a00e499d86730e6d4cee081810101761cdc3378f410dca3a245484f4187e214cc22a40398dda1cc45738b511ada34947098cbb17fa046c01c8f8d1c2e12247a084e0a6730d6c13851d18a66474299bc1dd0b220b7a98fc2af263d4cd63208458a6670ca454853318b7a1b8a997cbc702ed2e1623f850a96a307ac5c24b4996922d4455b932d8a560e4c869814d25452e165c28ac126570e3c97e4ae795ce2c5457c8aa307124bf2994c39122454c9e2af85fca64b0b4c1b35323840e172c0be8316a6431a4c388531fa3d6479298ec2f514d14c6e0238270a63303fc14c53178d7a1cb298ac1031e364a140c4802f157e00b430780d323ad4c4e608931319d94a7e1bd8367253e04ec7f1531386ce01ec7d5531183b609cc0f78270a61f090c14c8f3701c2190497d91caa61b3d14985c0e123154c1614f82990b8e4bfe03b8208a25f05fc16e4c1d872e090c79081d1225e3074982512f83a20dec12182730c1e00bc1178f370be2179430192ff0e2e48da60ec2431e42011c0e8837b04e607e40bf82dd183a180c0994303a25e0c0a984c02d019618d2983ccc3192604146794bc3a39e18a45e15305846e1c2c88c82e305660ac402792ff1b754c0e38b8576a60308dc1178ff780ee3fda97fc1d10be2179438585770c06338a17ac3a305e94bf63228ae125f73bf48b452f98a52451297bc2431ed9473e31791ce9edb0e7c7b652f58db605d418b52f386b60b7218ec1e90d7a)) (q (ReplayFast.packedGroup 6 0xa341a18288a74f1b6c0b484a3219213329d2c05103c947ce8f992f4a7474c7c2808fa6a7431a4c387539f82d24e762999024a73714dc81250b18d521c5259cc8851df61d6c9bb90b116713de61c98f78a7330dcc559932d10d62a1c8b190df14ea2f1c53f51f9871647e29b7c39f26dd4e5e2de86eaa0c7016483153958072292a9c9c5910d654e4611c87c0a71f4e3c5ad832b16e54e3e190832516b94e363548576a717014402782dc96272c4c5d5c6c50d9e2eaa9a1d3430f954e261b6825a84bf0db412f53878c0a117a9c2c2e100aa0b7a9c1c01d22b14e06015801d01a94dfe296839303214df61cb83b4a0cf0e4c833537b82fe4de28e5c39323954de68ac804b05b94dde1ba87cb267e29a29bac65520a1323610b8c8c874b0e041d2425584aa1c729b9c5950b220b8a9b8c3f125e314cc978536d8c82038414e536ba2de0a729b1c473263f0f4c7b2531d8b2e18da963c8290e55494e1249166a49b06fc0de829aa49341f49b65243a00a1c72881d169072614b488151bd843e323a8acc2dd26aa078a8a7d07d0532459c8ac50438b3618da01cc03926392c5e367872c8073068401c4b15855e1aac35291e685d71c64821403995260bac58a8b170caa00e258bc2eb12b30e5c1bb8bba80732c544ac82af263e0bac1cb837700722c5c106924305c20b7c923817902fe16548a78ae7237a494c1b3524386ea0abc1758693152223b447889f722f235c4100886b1f4643ec38e8a7514fe183c35786a70aee092c7ea4b1592b20abc98f82eb072e0ddc1da80390e6227dc92182e105be04ec0bc817f229e435c75183172696491c8de90bd24a6411c5738c2b0c362c52921c375055e490c6b8886a92b306844ac52418cae19642bb51f386be2f1a663c4730a3a0f4c24d495992b20bac1cb8377076a1cdc4ac89f7263e331c5494ab39df644bc1c581831dfe3bec8e58b0b01c22acc3e04cc785d60e5c1ba8a5b0716493466392410c822a3c29691690c3621f43348f0508ca1c8453a851523e54906175839706ee49348f1837511da23c4547861b24920a7c14e91a106b607dc016813505c1331e17583970072296c926838b06ea040c9b18a8f0a5a186c9248cc70c8219a48b4846510fa17fc53a8f0502fe47a4920524991e223b41c580e123963d143c186bd0d9e3c1454391630e42463c53a851520fa204c53f4cc7872e0ddc14f835b05c24d2c0bf9249198d49361c5837503060bac921886b10ee3bfc77d91cb22d22c2c07086410f8e2ace11c829e92b32a4c175931f156619541bb82eb072e0ed4398924d0d2608344ac80e126d549361ba82eb0072040c9b580e11522296c4fb913710fa3c1432a8fa30e3e1c7414f8a750a1a183c963909895670ddc1758397076a1cc4559865505d600e45488a0f14b64d949b4832901c2392414e85cb0dc6157c9265363a6ce4d8a559d36526d6283c0708a9114b60ca47248ff90d0a2acc14e416b82e205ac016536f81fe40e47cb808105314db614e91a103fe00b258bc2eb072e06841758a0f13ee07d48bc4b0b871a14b486e82f9032125661bb8397234a0a7c14e91a106b60b8409d8135027e2c2c4ac915916312c2e58581f711e200b2585cb0b0d2e2c5a9b5d36526d33d144fb521b8e2e486a9b3c04f00a20b8a963c35b0492035402792c6a6cb2a443628a5a9f2f3e5c14f53639ff6035400f824923423e5e14c85c70411383e28e8f968bff383c2ff8105021233029b0c5f90cf94d7e1d7935d86da0eaa9adc1e906254d66170935526af3ec4358511388b6116420e9112a5eb0e7497a50e3a6aa438c16e4d718a5a0e4c77f8efb1ae14d5616e859f05c14d4e35e84d0833306644185351855e0e7418a534fa2ce00b2989c41708b6193498951fd855e47f29a6cae1068f1e241a3534b85be166c9235349845e08dc03b8f70a68f03947a253458b9211529a1cefb21b90bae175931ca58b07a418a520da41a1c8217bc3910f520bda175c2eb0f5b1eb451c51e382764b12175ca3907220ddc5498039144a0dd411d82eb034227dc946818315c21e0c3c387a50e921eac8f182a5050a29d416f82e103d2070c0bf825904b602fc307843f20b24d062fc8234a67f0e1c1d5528987123bec3d992890f814cf609c82e0a67708ec12c533780a63fea3d6c1a10f594cce2fa871485d70bac98e53279cde00547fd532387221914145521d8a3a10ea906c4e30e553bf635586a523c136668648458965f14dc8284ab38b961b8a175c1a105d630723d6d20d13ed0bae51c928d05d60e5498f823b072227dc8bc8ae103d21eb2175ca3906ee00e41c88a5b251a0bac1da873115662cbc4fb837504763664570886b0f12220c90e4b2f95ba4cec5d74ab395663bf459742eba51a296c98f8a9313ee0ec40c182eb1c95314e2fb867e85d708ec1c8837518a61e0c3c387490f560baa98fc03914494c6e35e8712a63305e416e5315843a3852842c5070176107484247ad8f5a0a1233ac5970b2219d2989c45b0ca215dc8d893118b3a10ea987c50309ea127297ec73107691d1e2958746a54739bc00a8fe6a24f4a8c6e6912719294a8e9518219043e36da96bc07300ee0a6295dc165229d43f687e83b4a553327470d82111bad4a8e6418213190d4a7e1f190d900a609c2940c37b03b64c6a925c5c70cb5488690c865aa41b) (q (ReplayFast.packedGroup 6 0x8c0804345868a0a949ad82849edb0de41da4ba78d362e9a607c0d304e12e5e347847b0575055e0ab8a0e96e71b149a14157981e055c7c34b5b96e62d749dd8b5a96e72dcc9dd937696e72e5c1918b72975707d41cd8c7c859f0a9c1674b8789de428a13dc1f507363cda0bac387258d055e0ab817504863db413d815702ea303c07f824319b61cf41cf80df14b61b945d5427b82ae05d49468c0f170e0e7c12192b7222a074c93b917b053207e4113914f0ae6459c13d5115a22a055a95bc26922294a361cf80ff2349453e39e80df0dd61c4a88ad03902fa40662fd8236970f055c0ba92f702ea055c60790190e7e090c88a8271037649dc0ea839f11e22e1a88ac15702ea090c7b68c0f20321cec0ab839f030a05d4121911511e2453c8e680ff1ece0a6430181f7207205f40ac82370b1e07bc984514f82ea055c60790190e7606141cf911524ee23c412181d5170f45ec7b3829903f2089c8a7839f24821a3406f8b8717572eac74a4b879d122e1a8a7c39f030a0bac9818366a03323c480c817502ae090c13881d303aa06ec794839f030a45ec7b3829907d60ae48a7517b81fe055a80cc17502ae303c97b8157073e061439e911511e2406288acc3d1e55406639e8157073e05d4121901901fe3d9c14c90390cae05f488a91cd046e17c431a511583aa089c43d9240a033055c0ba824301a6032c13d42b98e2e0ae41b3427b873e40e407f829903ee09ea79ac0270032035a607c15702ea00e41cb81a1181e292c4fb8a9123060e4c63e8a5b26ca07a41538323222a4372616ceff1df63de2607c37926fa0e5c01c92fd11e223b452589f715262a3c8c1837314b62acc996886b150e437c8b18a7f14ea303c79a8ff324821c5c36986a327320d742c34c0f88e6147407e80f91ed23c247b2870507c24ada0abc157141d2ca61b593c0962f14a458b415782ae2ca451c93950722040c5498a9113ee4a349b483730d322b8436187830f122a1c78288831e721c748b4850d243e183c320853318592ca601c8a4b02ae05d451c810303620e4454989f70a5a2b8499587830f122a3c78288830bee1cc459486410cee18c490f917a965314b498d872c82af055c5074289854e4f0a0abc28903421cec594415382ae00240a94b2983420a2401c8a4b14d22a441968e4a851328e414490190072292c5498a5b06e61d2c153831f0f961f3477d8f0521a6437c5438a7f08e62ca460786bd25114f2e18f8b88a52b0dcc8b15019834229a2440c1611a2d0a260d082891472220439e4f3183a6028c11b4881952605842fb8e91073a00e44788a4b14d21d2c68b80f701f61f3478290df14fe3da40c080a304060ad494a428982ea0a242fb8e910cfe23c44404e91837606f411748818c5218bc8f2871285130e7417481611472062c6c68a8f0c8a3a4468b80e108a2399c0378f3105121eac44092f907d240640ab53c9808e035a9e3c55b0cb54f1615a8316a7871b1494453c1870e4efe19683a884731b1411c53bb863e0c9c5b55377865a2e1a898c4750dd53fbe11793bb046908e61c68323054e060c29690dd1e8a3fbc43f80e104721ed48988298a61b1a14371530b872a0ed2957c5bf0aed465677d9144983b07d47964175952605d450789f7183a4abc9858a2514d24ddc4128eff14ea195420b91cb01c246548ea8a5b265a2a1a985c9f714d20e145128a3915c23bfc9bb52af944a4abc1cb89f723064c2c2fb8731076a1c4c1a686bd26194c2e52d89f7072614b401c8a4b06e6060c54893651fde4da411c930aa2f70dcc8bd52af93ee28e41c7823b251a00e4525837303062b843c187870e921eac15282a7050a296c0f48395062a1af49b44c1d82ea3074507522d8bf608d260ec10303622a3c4fb8c1d2306296c512861b0072292c1b98397005e2acc9cc886b0a0613d438c8c2b21be18dc98e8599093629fa8c1c39b03ea48b43c4888321ba45a435e8641230548b61c9852d23960644070814516732ce466d517b8bee1cc438987150d7a1a4c39687231f6b1904307867696730d6c86b42f78caa4652146d2af21ad05d654981a1141e00e47da8a4b14d20a34548832d075a1f2c3e68efb1e0a48b479c84e314d20e1c878914b2246296c35e8a870a6a05d4812428d94d2289401c8a4b05ee0c7c52d816114d200e45258373104a4ddc99f8a751df61ea43e68f0521be29fc146927714710a361c3839d04760a3468b8a8701c214a4142915122950bde5128a690072292c1b98825070e4ddc59c8a7522f6296c8698a8705ee4a0c51c42f784760bdc9dcc4170c823d028bdc0391496289453483ad0f9a3c1486f8a7f070e2ce42fb917b147207d4725822f046a4ee47af817f0e0a12828bdc03914960eb43e68f0521be29fc4128a75070e14dc1468a870a52452c39586bd0c824144070917b03d2065c18c52b9856a435a7dac1a1272a28945348a8f0c364ae4548832d0d320eb478a8fb4a57306845478a25272a0dcc39e8a690c364cfc9bb87cd1df63c14390871d09c61a4c95c914aa77b038466d53bb809646429dcc1f5214a46240cb8cda9fdb0e343678fed21a51f1e3e388770e394ea62cd93a8a76f07fc14c53b5860a0a629d9c27300a24ec62ca81e4a75f0adc9d6c6a30b0d4eae0bf8410a753012c0f251f39dfe3bec6b8835b1ef10a360c291f28513) (ReplayFast.packedGroup 6 0x28a29acc38727c9485e7a6871e849f078c2fc840f03c617e4127823703b2075ca0886790c1e00bc224844f07e60f042088f9321b2189c8d88fc325a5093e0f185f9081e078c2fc86790c1e00bc1e083f328160ddca08823527de189c8d88ad124360a3c1274ad1872a0e5c7b041e383c64b64568508580b2485a568c1e3210a4d64568840b0cf221446914ad1a8164d6484281e30ce617aca0c80e1076206849fd841708aa3d0427e84ff0a425104a228acd1e8a2b4426b8ad98d8a2962568ca5f265a2a2a566cad109ae13645664ad195a2134c56c54458a7a207477f91cb288727ec8cf89eca8830dec78d93ffa7e61d3a9acc1e3081e42147fd81e326b219cc2f5909927f70f8c20453e9856205da979d0c7246542160f1840f210a076c1bd867304ea09cc02792f2a10b078c207853903c6006c00e86730bbe17ac84292cf0aee0acc39d837727d2015c02c82dca7d3078c204508580360074a1081850a6e115477a857705661cec1bb839921094d6627793e8a69726548cf898ca58750f49ac4fdf8a4a3f7a483c91d120e4cb448b41e3889e112429c92c30e6217d420886790b32183c017943f07c621440f183c1036203fca0190c927fe5002961c3f107e6113c22483c10a724b0ca05837717f651049fd8673082216647c983e3287a4d2a9fdd44107e201fc2278449078219e42f583ff27f551068998792a7f70ddc1d881a127f613d428f843f01663fec73792331e314fee5fd943d26b204d49fd802d0e9e02e4923921b0d61502e29c873aa5870fc41f9807f089e11241e08539027651041bb901500764b0c33c940b05ba016420852c38ce617ac9615441827614e4a0181b0a87b0ac4a1e543f87e24d5aa05c01b00320acca1e91b10a3d4d5e00c85f5082205cc2cc851f26ae0d441bd940b0a154d5e2fa9356a69721448d88fb126954d5e00c817300ae016428f943d05b94b0e00c90152586147ca1e935900aa4d5aa1ec35f05662e12a1dcff5098d50e60dd81bd046150460dd941080b7075c02d5437920e466c48c5435819e00b285dc2b1217550ce2898a14a863158c2b8863ca17f0ac485f4b038ab62c0aa17c48f20e550b61c283aaa85709d41398fe906b64e2aa14c6af05bd509e289851114f5161e3538586a84b416424e82db0935508e20883d307b218f2a10c017002a0402a0fc13f0939507617182e106f6078a99ec6a72679484e1bd9212a83704fca0152c3a58619e29abd35705bd5066289850f1509505e1b78a8d282b135c54c5251a4a20b8aa09c4d709b229f2928c04f24a150460de822ca81f2f8416f5055a0aa1152a06c123024e0602908c5992421502e31e856d08fd3d8e2938f62a8134f248248180a80f0db41b78a2a9ed73dac0c842618a4e09840c85405818227c2a01c1970301500609d813524c9485e1bd805300ae485a9ffd127115938569ff8e0b1c2a088464353ffa7fe325410b8c8ea7ff086410a8e42a7fb15dc926938ea7f704d409d907c85cb3fa413a8273009e0b929fcc2b1026a04a29fbc4491f854fd60b184c8a7e701ec03e8c3aa7e317e49f7d3df046d4fb62898511159524ae1b6836f12554fae28992ea971f144c2888b8ea4773cac91d836693b71f2429f49d58a72276c26b84d913a940569c59367202a165c2c8867897f706ec0e08bfaa7d313cc22a53e78d264f961b791ff25d54f8e03d807303012fee2ba856317f54f86622836f1e454f7e86c8410a7bb3c147d153db8a4e0e1461251c9a392064a9c6c38f238549f628985110a1e2e7a8cdc527070a466a22fc50108bd33f69aa927c999f1f242a049a386da0dbc4d1410599fa327c0828cce9ef33bec77f824307363de2010c021002a050a8a8c6a327191ede20b80d10f6d20a622d850b08ea4902396c3871052448a143c52d1dfe3bec3d481910e5a0a1c0a29150a7b307146eb4ed59f8216ec76a53d783ea03d414c53d59e5e1c829e8c16503fe0c62776c3851dd9341e2c78878974f0dbc78147c78f8e2e9c5b647c78d321f1a682cceb208d34066828d010dfe341a9c7d0a327a215da852c1f5214a336a677c0811ee12bfe2578cee95f30dac7814043a41e010a579d38f15f22bcc18f8afea7974f2c5b653d38cca39d2092c3090249483e013802102013c7e78f920f0a154f463a9802b02014f3e2288406a79b07146e14d3d85920b1c69e4125824a1a329e1c1d7014608b2346c68d05754e560c189f6a573056c95c51f39052434a7f6c6ad21991eb60a68fec82af00e452587ad02ae29a45b2c32b1c951eb65b2837926fa1eb258bc38d162d2b861c88ae096cb2d949ca515d873647ca5b2d3c302ae00e45478a25038a457430d8a928f8f1a5c5b2425386e2094c16482bf0f8d4f0e10681569ddb186c77653c1824a1a22944c7cb26b94436299910c96473bec5919288810f0fec04353bb86d60eaa9ccc36f0e410a2677d828909d643c29bbc4790a154da63698479098d4d9636986d722993f0e2e48fc2a6b708ec1b887488e470dcc39153498ab6166c9a451718dae0fe426650d7873607d41c9852d21ae45c418a531b9e0a1c74984c7a50e920b0c12d530390f2180c9e352c58f061e1c3a487ab054a4b1414252c79f621ae2607c1d3181d4ade78083a4a51b049c28546b78b3a1ada8bdc5f70469453e2cd8634a22b167435850a38052))))) (q (q (q (ReplayFast.packedGroup 6 0x45e600f801501b945665e185f50cf1438e00c813b256942fe09f8fb728de1152430c86113e52f0e29c8bc30e7540b6157829d073644cc78c91a101b9405629990c7005a3ef609a90be8247048c0c04d179df64ca267ccc91042238425e1c1a900852a7e47189050d2e23fa4eec59d07c52756072938c92fb207477d916892370acc353869090df2a6c554874b153d219e07292868fff24743fdc4d312350cce27e850708b5047e5d8840e811714cc264404386660dec3ff866f28a2193432886550c821fec68b91dd07621cc408f8043081e405c20883f107ea113422390c91c2a50cc43383d302e60f542bb871705661f5c1b38fe308fa04d4094850b028a10dc04589dc90cf0deca28864d0ca250ac0ee90d90aee04fc35381708fff1fec1998d170762010c33c88510c1e00bc3ff845907820dec5e18411229a0acc90d826505ba2f8492c47ff86f600a40dd81c128c6412416e47fb8a72047c19980430ce22e1c22c83c10b7e06c41d8873106f619cca288e0107e20fd42f583ff10ce3d2467c921b1bda507ca0c824506f64054a1581db1fc604d4094814502b62754983897d0726098225bd0d92421117e27c845e8667047c29c90e3066614e4021811f096e19c439d8377027e0604207901708220fc41fa83d907b61feca1c823523c21a9c81647fba8ca45641578176896f04fc0c08459170e3804041849f093a1ab439d8377076211641e083d307fe0f6c06d8679269600ec01393828667047c29c90e3096e4d3c08f853903620e8c1bb83b1066513de00f801501a90cce5fd86550cde010c32e8539081e405c20883f107ea11342239179084613dc1ea91e1243621bc4ea82bd28c24c1c7de82351ec20ba4199408b959a149c1c9808a86670ccc2368e6886671fec3ff8f9d0ed20ccc04a8c9ea2f3436406d851f00764b0ca1e940e9ed73dac29f502d83020b8404082af27d13ef6a30930712b927769839178900717342bb44b7a69e047c0218539081e10441f883e503621cc433c860f237e40b4828852113aa5064983853d096e207c7de89e30d86277225bd419260e14f440e881f10063ef44ee84b713b13ef67828fbd12e61a5c4b5502d8b3243641f1902d2881508e595932d166d502e1c2935ca533436494c83e2a69f19c40218459170e19cc2fa83f107fe37b406d934f13ab17fc4ea534f81b639a49838e791ca2109c4b44cf9838233e29a5d4232862181c9a7521187c62f842af871105be0abc3755179a2f24d2a8dfc439242133e61ad82b319f142167b984c69a2f047c7a942e5849a18320b8c37b28a2338c17081dd28bd047e8df81710086502c1bd866f28a219343388537030a4b6420883f5202e111c77e90850e22338c0ee91e11f861c5c15982e1092e0b9421b827706aa3f8c08f8d1685cb436417251bf808646fca0554619cee324c1108e409e9315dc1238f48a37f14dc82891bf178617d422d8411083a51843569470a8570deca155471827e51be28084f3093d05c602181710cde14dc22d841d20a219cc20885990c79518686c94610d4a1aac2bb801b07c5276e4ed88829f9f3f3c29f4171a81605c42fb9411046a47bc923546d8f963bec3935247881e405c33c90a11dfa19347eb92471ec151ae292914a91030e744405467883e115a0b8d40b008617d433c90a10ca205c470a88ad0bea104480b90591dfa5186171912d02f2345a896c35306920b7a0b8d12d040e0e740b88d16a8bf0acc8f0545b8a4a0e1c1b68f9ea8af14941c38f9ea8a306eca2b42e586f60b92a0dc451081d491e36a87108087010c2288b038ce2103a0f1c3871f1d010e58181e30086491c9fec41725e718c49055247a83614e4021873b248e0e5c8e7945b0ce618a4307802f25e5491e02185390e76491c339860f005e18bc314941b07624bce1bd9460a48f010c0f1941b06f61d3c09f93e2a40713f42838454a1c71cc40d8404380862c0e398941b1ea50a3611a807d28a1010ea0d81e30a72480c02181b106ee0ec409f80f901fa19e4307802f03022c0c20b851d0c5a189c14690e30562491a871c2e105ba1a9c87184f909fa50941b38ceb0469438e863845527fa17341fc823528ca05da146c2af051a0b74871905908792c0e307802f1606517c15782b128d205dc11b853303ae4bcaa2fc2eb26aa18f29c1d1db28bd010e29c81e32406506c0d883770762010a997c51312e9491e1af82af265d010e33c860f005e04fc207818128460fc438c86071fb6010a901c53903c619cc39d83b106ee506ca3392cf0bbe17ac9019469248e1a9c09f938327f951a61ad82af0a11519e2fc81e3283614e409f93730ce6508439d837722b20d6c159923d0bbe4e3aa32c019056204e48ac541ba836078aa31c1bb037e09c24bec97d233e2612a30c40f202e01fc1f98fab24364ff285dc4772175161e1598586a8bf1044a1183db0e32181c91d51fd830a47f2a2ec0530941502e0d0940aa02b405406b545b86f603e412190c104e6014406b54598dc61342a2bc1bf04e551561b7933ea8a7166c31e5451846a19e45818f70a89f183c01750bf88f642faa26c38326b9512e1b6933ea8933e8c51f5179a2f225daa23c393238551160b48c3aa05b165c816863c849f16442ca82de83c7078c2fc91dd049d2e46289850f1721510602b82e2a7f73c049ae53ef86da) (ReplayFast.packedGroup 6 0x6ec2ca85e5012e1c6438b85770f3630dc2fd893b09fa140c36786c5098e255a49dc35f06b20c5427e8503098e24ea3cdc5fb0e2e1b840b486e28eff08ac5d945e58e321c5c1e092ae8bc3019483d458b87823f0a1f6c0590b15025e1af8359062608ac10684fd0a0606ec11a85950efe24fc2d185e50bc216ec2df84d1012e2edc6288c0d17d6317c1f68c6e812f31fc1ac835f0626304c60d836306b20a6c04b8bdb18160bcc25a8b470c8a2e0a04bc0970f361fac95a8bde968f2d2c3618b46927f06ec1af8359062608ac11a85950efe1c6438b9307176a15da49dc93b0d8624fa5dac3c106be0d64189820d0bf62f945da8bff17c6312c6238bcf18852f9627e8503078213445f28bdb180a302460684ad05e624ea5f2c3c109fa140c2688c5717d62f9c8298be498af0f04177893b127e1b0c5db8c5f18ae31bc5e7c0371f8d1dfe38c871709fa16f437591af0aed08ae1158c27269e0894106879717fa304c2d587d917be3f7461b82f11ffe306c6098c370dee308c3bf8401182d1dfe3bf817b179d3f7660990e7106e3d447dd87190a0e0d9427e84f50376308c7ee8c1b078217247e193070b36167c60b8c1f18564b4c61950e78376439a9a7c225045608340dd8835184e2ff460990e7a69e30dc61185ab1e2630cc38c90e70e02305c2ec88230b864d5e6178663183d4d3e2d586f70bb2175c2bf8c17260e308c60f90530cc6306c9a5c5c5185d4c1e38c871703760efc2d08576a5a7160c242842707914b3e398937ca587118430c8bc2a56b01bc25a83eea2cb0d6c9da502b870e144c8b2433d89b2143c815428b87060eac19e828aa53319147c7525988ce039492c5287870a149c7cf527186ea186c5e152598a4e144c6125251864e0e927c8c4171f21215635088551015491e02b804d0301488e1078e1aa43f1c2472552118d7a45fe1c3852922fe51524edc52513b6452a6f0c5270a7e3ddc86e4dbd967a18845cd4ca18a5e445a645c4f90a9132166de8c851942083c6454dbd9bc2086c10a8dbc9bc337841088e249f9f14947e751b38a3a126a87ec37921f940d628d90350a913c2628c8f08a3431cc49995079a35a18d438c9078a33314941b7853f103a207c77d8f0522961c7c35e9320a2cb0dbc8158fdf103e209c782875b25d61bcc1d450cd855e4332099c2b3248204ca7f5c36f0c363fac9ae515988e60fc404583d302fa1022896c1c51b9144162f08678a1c70dac196872ca17f0e4c891505f86d64efa82ac52309ae14f2816c07d2381405e1c88fde924f01944934ff98e0a3fe280ac513243d3f8607c92529f13195c9674efd86c200bc307834f04ed36ee1c98fe099c749346dd4c018a5a466225cc6c709712f0e2898c00968b028c8d9497d87b642ec016491394e6134c5384907871a2d1215cc187057121be2928f890a791ffe29990548893467c530426786ea1c7a08fc513120903ce07986712836047a0b8c16920bd047e07986710cde010c29c81a9023e50e411a91ef248e1cea08fc0f30c9a19c43378bc3023e0deca2891db1dfa05c43888ce303ba47920b8c0f3008619c45e1811f06f619bca28811701a205c44be86511dfa40543884171827e1ab47db891302e1047e0798043022e2f0c4be819f035219543388641123a506413380c9023e3854292886f0a7a4a94483840f202e11241fa87ff0059241e0798043033e19c408f8e151786045c13380c9120e103c80b841107ea3bf482c925090df20744138efb0eb645a4437411f81e61954864811e84cf2f0c02180f3123a045c4be86510caa19c48bc80dd040e00a40158efd0e2240549d3840f0822099c94c5015a54a1bac2af922292fb007400d8efd26cd247609f86ad24e24b7a48cc349062d244e1e191048ff7149c4be853c8ea748947d144b79f462872133c13b02f20c6461d85c9069212dc20840f39786010c133828d01e617dca1c917b22aa19e40eb91a101e203b408887fb08921d4a3fdc02d1f320f04416475381ea3d84207428d8bea2142079cbc30bea010c5e1873104ce19e414680ed01e203d407980e10c1e00bc20b853906663854a198753274e4a1c224840f0782113c9ab802d123a1feca1b4753808603d4307841717861cc43a985331f1a431c22a83f923622444490891912260dd487987208ea7010c07880f30c5a189c871916525be103c80b841107e6113c7c9890727ee4b4c8d84333a192103a146c0430cf246845e1426797860a3413385f723b9099e5e185f500862f0c398828d0cf218a4317826701da03c407a80f306f60444a318333055e4a1c911837b0276076c16e4449826a056c0c043338c1e00bc19990150742112496f922288930dec132921b27be1ab485f87770b921baa199d2a521c5099e307802f06f611641998117033e254c06680c704ce1124864875306a60e8489682dd0e0a05e418c4753878248ec90d83fd0ea511261998459205a4daa146cbc3008611242fb917b22aa19e40eb9159010a468407a80ed051a4a1c9f851598cf247bc31e856f2872116477a80f501e203b427c828d005a48cc09a815b025111268ac8673254a2f0c021819f22b219cc8d080f101da183c017853924b24a1c207844f089250fc9085287827e1ab48da92df0942056c7cc5259a1c6459496f92119a4610428d0cb871c02045c7d991bf0821)) (q (ReplayFast.packedGroup 6 0xabc5d3c39506252d2e233889892170e4443748cb870e3f7a462c4670a7d22c645888d30efe2f6c28988f90352068444585251156119c4a69271117a36ec45b48b196962314485836f119622c41958ba697cf207c78290de95ab0cac1d648cb8fa21f2446589b507820efc47888eb0a26148c29f8ad5080e17d447c4b4b919626d41df88f111d6144c29194550f9a1f4478287c925d614f434984d323e2238a465c8cb16962f6e4da88f096971494289836f074626d45a592eb0d262f6c1d287cb1df6452c35e870f17cb1c442fa873c97b70c9448588b097af118c29f4b4b90d63bec2928b4a91970f040b888ca97ab05142a14ba7870e0ea25a5d14b0d7a2d2a54fcf770a7526d61e083bf174e10248ed85f5136a14642a3817f0ae6158435883bf153e238c7608eef090e356a4dacba723b614c44da86710a912f4e0d18100974f14c41e083c308ae03844da856f0ad2196c07f81ad120a22ac469852d174d2f3e7978c44978b1ae438a41f383e639725dcc52f09912ede1cb8fc490970e5c79b477190961dc4074442d84ae10b2494c4b5196910b621689289707333c43a4b6181ea42925a5c3c1078a403a5a3c52707163daa56ac3c1077e119c20480a9111526d629890c692af06dc0dc8748929b0e3c92c492786ee4b3a485c3c1077e17ec055840c911b02ac2fe482f89ae253423180a91135208e1df83c101521022245c88d08c6242a1e8c48b07a1200e023922e83e739fc25a8d82807b07cc01e46078c06181c14f479b9efa0e6c8e0476186ea186c28987208deb1bf457a46ef843a38f2311c6fd21a1178630193c70c69168e2e488228aa3016404b91332371025e04b8c1e84571b5c2634097812e08ac2d083bf0e321c5c2008b4b0456025c2009203184608ac04b8401260e170c2a88c1b18262ff43118c368aa3025c1158405184d025e5d9809704564c1c2a885cd1835154604b85510bc2306a2a8c097183608ac98385a1077e1c64283836509fa13d40dd8fc30b8a1e6c6098bfd00c620bc61b409787ca1c6411583bf0e2e16845a58bb30dde154411593070b46025c6158953177a00c437a8ad51f911bd62dd8c2f121a433a377c551012e042c4da45518aa22ecc04b822b20b2183c1b1835104ee1bd4377822b260e025c8318059077e141c27e835f0a0606ec22b865900e6043c05981011f32500494981288deb480c377c4010455188e10b90528aa3022411593070aa217845c1840e8aa3022411593070b9e126e1f9840e8457126c0448551045610422cac6610c49126e2ca849b0456306a24dc49b0aa3165460d449b8936309c5d9855118560f0438c87170376166c9a585768aa3305c2d28c1f0cc6025c2bf85510ba620dc7a8803d0dde427c3118b4721b6200a377c0970a0e13f427a850316c1188e2d28c1f0cc615fc2a885d3106e3d4485c8485079205fc49345518782188c38b81bb0dda1d842a886fb0dea31dc63c8bb712ae17248a6455187821c64283836509fa13d40dd8c6918da166c377855089370f0460f87190e2e06ec5e28bb30936315463985c50aee167c63a8c6725a61f747ab817d02fe2fa45ea8c4d059641ba24dcc1703762f3c1e6859f186606ec5e783cd0b3e140c27a849b183e109c332860f0c462f4c33c8bb918d52f4e5eb848b090a05fc5e94bd7812e432432a8b9a979f307c1e087190e2e06ec61785c50aee167c5fe85ab1866308c96986fb1ea220dc6b04bc5983e188c5e7859f0cc2190430784f50a06305c33c8c33084e2f146114bcf87821c6438b81bb07e615da5e2c49b177312145cd49578e32514a2cacc1f182e188c1f280970e32141c38b84fd0376255c5dc85950b7615dc00e90bd178a2f3c32d845703e203fc6158359084e31f44854bcf8ce230f25e2c7190cda18d25e0cbfd042e304a5dcc3e5080d2ede38c914e976b0e442898fde970716ec9014b6198d2254c5e04b4b9fae480a5a3c09718ee254c5e249b5977a254c615495787ca480a493c097084e10a4401cbd712a62ee23bfc5f523b51d862cf87608b6b08542da4761812e1c5c86d930f0d61188e04b850709ea10f44a9843a8bc308ac61345519f8631ba115c1bb0b2a179204bcc1f0bc2025c0dd822b0b3e1542115c77f012e089c10681bb0456188c40185cd079a4c1c2bc8c270cca175441b8f510ec2305a401c5e118351d8601b903c8c47188c2cd8c2a8c47178404b81bb0aa3306c1e6c7190e2e0f04401422b8efe178404b822704561c6438b81bb0b464c1c1e6855118ba31c41e0859b0aed154604b82270efe168c983822b03760f342d385e10e32141c1b284fd09ea06ec60d8c3718560f042cd8fc2879b0f343328c26879b168c10687190e2e305c1e691ef1f7215da1e6c50709ea183c21d854b0aa200dc21383cd0fb63d4442088370c46309c2ec8761189e1c0463647618d2e1a6427a850309362d822f0c22b0bc22eca37bc5132331178604b8227184e025c10687190e2e1d841df85a1260e3f5c2e58c130bc2249c38086f718dd249e9ab85d88f37198c6174761924e305c619857f006e019410687170b3e407480087610dda3d4435884810f3524fe38b85cb06221baa493c5a900ca083449389b51885249e10685a900ca249c817893e92771c5c49d493f8b523c4c625493b8b961b823cdc57f2089025e11582350bce) (q (ReplayFast.packedGroup 6 0x25c16f82dd0e320e5c1da824f0e6e2e0498e86ab11f2411404b87190e2e08bc74881f90aed41164ff817f15cd093e1cb8377076a1cc41bb835f012e0b7416f871702fe04fc358824f0b2e495c57388f913fd40f61178101122140be04b8363113209c43378c76a03b0abc4558717012e226460182de803f007c00a80d6a01f14cc1f886baa01b04fc7844d378a2a1eba699c38524ea219a686cd371a1a12bc69950018a220e147ffc6211f913f8e97884591fbb051432081cc9faf16447aa4fcd8a463dd27e5c52710cd3f261b7923e8eaf1494287875721bd3f1e1f8808a9047090c7b382991e52208c13847718ee2192a132c26504d60d9a6b6c2f305de3862178cd8b05e235b27e2c0a5013a00b27e1c8651e9d3ee62348fcb21010076059804f003931c62b282af0ace156c6384f7f8c0617142bb4f7d9f62125435c4f7786de50b27bac50f0a793dae2968f6987263bfc77d91cb0e56038432091c49e930d7c1a8809705ba1ae2785c52f1f9905960ad81651115206e028826905b246423efc81b096a1f7a00ec01d1e1504ce00e813292fb00744be4f15803a484a789c01d1e913bbe00e92329da70074a004ec1803a48ea414c01d10513a8600e915082d700740b54e7f803a4a4a736c01d26c9397600e9248962b007458a4def803a49026adc01d2625346600e911299ff00748f04203803a080a67cc01d20f9338e00e92649983007491b4cb5803a37ba63fc01d24b531e600e92e098ef00746714c75803a42ca02ec01d00b90fae00e83ea980700746014c73803a4532638c01d23cd193e00e864e98df00748f2416d803a05b2626c01d1ed1311e00e91b0986f00748a14c23803a3f8a609c01d1fad15de00e8576805b0074016474186ee1d025fcc5130a4a3f7c29e833b242d226e289852511352fde02790d497b3025c623821d17ed24fe04b84a5095a12bc5fc893f17b12fce04b8bf297ff186c6154bf58a4a21ac43a8efb0f921cac331853e97df3cbc86e4bdf8d264d625edc0471ff524165ed890517e92f6e04b821d042e2fba5d8c5ab20192d66382863f1da61272482c21d04262ffa27ec50309fa132c1af8359062e304c5ef8905184526d604b8c1317e60b2461949518e164e4a482cc3705e612c45ac48ff8b1e23c247cc09717e62ef412b8c2a91e319cc31b48eb80ca3462436c86d074d238e750867891b71c5c99848d38ab61b8245ec74b1e022b8245bc4671f3d22c600e827704e602cc7bf48ab803a0e6c12182af1e364a140c48efd271600b49f993b6914b0d6c1a682dc84bb071412e488b803a0324a1a4823803a166c1f5442d803a017401d43c586620eb21e0c36b1f5100764da83c1003a208c0d843c197b60f0421683c511fe40ac48243c1878223fc1e2c8b112090f061e083c509ae2ff4475448b8d86452a216c01d11a5047e1c385250a2631aa01ec4670a8100962bf803c803b06a444581a1004a00744da88f109160e5c121811f11f2119c216448b917a00942454573872a1e422b7c525228915a6233856187224a621e1c4d9233d009601281a9116e22942b785690ac20f042b981a1271e23fc455888b117a03947a28bb119fd0096452801d004a0f041e18ff301c2068447f88ab1e8a1b0c22a853311d522de0d4801d06f24df40d0856f0ad215842b988b6914b15bc2b485610ae606a439881a1114a22de44588bd271e4b3445548a5803a22861bc937c913b14945eb485d8d863782417cdcd192a086c721410190ba04041079314905b1cc42fa87128eff060c1c9934c891723e499588aa885b22ac2938c2d1ee90efe28991090ec100760d48025077e00741e09381105900ae2fa867c803b007401580dd09161dfc8ed90e91b9215bc2b0863d077e39b4660842d1c9d1dfe1e083bf0811122e1df83c1081226d447880250786313422a8f4108b214dc0708823113a122c3bf88ff105e511a44dc7570e4122661b188a4912733e46e4488d9e5e3e8a080ce0b0426390a012cbdb0c8222dc0128c4d03c60404469453b89a614ea080c025116e190447140259046149445b888d0c820f0401283c30056236c44c85110caa224c1c8872b11061f244a8810108ae14cc44d90550efe22824a8c64111b6223445b88990caa224c1c8851110de0f041df83c508121dfc4508bfd105d236e23188b711b5238e0d08950916f0f0c1df88b708764874446877f0a1a223432088ff11c6136432a890b117931569ea9168916f22343078631111a190448288b70a4a144c1ba86550e4222f4435839122552d2e1c183aa921f03848e548a5812e09ca446c8a507820efc44648a58c8215bc2b4865b121e22941e089b5077e102405481b0914b06a41e083bf114a1022487c3c1078614dc07f8456914b05f40bf9039116223e445289b511e20efc1e2846712a22d2c7b28c551b76243a5a5c56f0ac20efc9c08637087d25466268f8f072622aa44ecb4b113a118c4a8488d881215a42b083c1077e22342034b4b88c22d2a636c36f22c531ae1b78fa898d30c7c1b592b723f1317e1bb83b498af144c1b78cc898ab143c4714c519f2a0ea2627ceff23f1313628888da8e831d041da4c4b812e422a622c39d23d9310e35691f0985f3c548dd4c1b86ee44fa606c64101c21af48484c0b8e7e055a604c36f227530161b98f2321bd2ff629a93f497d7) (ReplayFast.packedGroup 6 0x2246289853c8c6f149439545658c1e46aa1ccd00f08fd0bee28993e4837f006c467402386ea4b0a00dc01b00460bec1a481c103760b7c16e8179037e06f411787071d22040445642fb837e008c00d8395069215ac2ba81c103761b8c98c81bd045d0bc60bd822f845e0bec1788d7a85f70bec6b68e0a845f39246b68d8a837f008c00d8395069207040dd81bf122e0b740bf9410837f0d240de81c1037606fc16f81010e1608460de81bb1bae488c72541bf837e0e5449e85750ad61b8c0dd8dd51b861be46e541bf872a24f40df820f0762392a0dfc575072a15ac37181bd1c32382c37c8e128047006c1cc88a7037e006c1ca88c1118e06a40c1801b06fe0a9c108878315c2008c448421180360dfc9ad88b4837f006c1cb88b880470a9c0c1935b0f062b840d488868037006c11780230ac615d435988c1112a30ca011c22f00360d442b88563076a1cc431b8565037e3a440118211124115962b885630c6e15d44a88905136a15946154905936a248a117c01b06a207040dd822f120a0ed438582de920b006c1a881c10376223e16e813f17f508be00d81bf1d2222b2108cbff123d06fe0de81bb120a309a00dc01b116900a639586610a7d008e0de81bb2079006e1088029037e008c0e08367003600ea014c3b3042208bc00d8ccd0376095c6eb401b803600a408a80d4842308bc4479411037a06ec10892a912210846a08801b005222b44aa8211035203524aac1bd0376095c5ee492d9692320a108c1bd037632ec63d82111971223e0df81c107660d9c0d48954845f00bc795822f111d23c62b88563037a06ec08088f11909225e6e98e170422326a44ac9010d3223ea447c377111e0ecc44a8c19035206ec448817d038a24b444b83211bcd30661bb888f112a06ec0de81a9112207145eecc831703370c5a4c2151b6d227e6e18c8f0422382a44ac1a91129223e5a4888f06ee158c2ba83b3113e2e04359489f9702029c44f8e92970317ec7484b49837a06ec116888f8352223a117c02f1e562d2400d8029020603540de81bb045e50445c08cb9197632f410788ac970350440de81bb115a224c0858c8f1906083c643422fa86215c42b186370206006c01480d506ee158c0de81bf0aea0ecc0bf81a127461ae48d0822f17024134851422f837a06fc0dd80e117ba0a641174bdd97ba37245fbcd3d1c7d2f7680881071a7a32f25c0cd0111f52d261d98e8e92ab006c011802901aa00ea451c1bf03820de4a28944f06cd227e44f88a30d3222521a1c379003606fc0dd80291692514212fc87310ee1e9c3ad825f06860e9a49ac9010c3622d2484c531121124ce48081ad118225544678933170224d25d3c31f07592e061b5838527761f3478288f5228e458c46b4955919e1cbc1b5838707561f2c3e68f05120224d447a852d22c63da446b4933918224cc49ac1a3114d24ce39781bd070a14b4a2a87cb1dfe3bec9bf8729028a1af418c88c7063e0bec714492d837a07045d349098e5e152247cc5f71d211f7e190832b126d1b860b484a28603131c26486bd028a0c022d9c56b037a15d43708318801b0b1c0068fae8acb24d430d8932845f2424072892c834f1f2c2718fd882671c242fe40a386920c4a02ec0a303a608b2021c0431dfa069c1cb928504860ddc1ae938b18ee0ed411782e105ba0744810805d25ae2e040dd88ab12aa3fe432084ff0a0a061409941db89fe1414263413393ca28140e6932d028a13445064043834e0e5c12183771e563c640ed81330b66076c1cb81a704860ddc90d822f250a0ed413682e30b2e1f7c08888f918ee4a04021839706ee0ed411781db04da0b8c121921b0b2e069c78c85b30a721f7c47c928518ee034c94087370b2e0e5c1bb83b5259e1c2c31a91dd0aca51a247cc0b304da0b8c2cb82430c0619bc0f793e31d811f7e14f83eb053116ce0ed8397034e3c641bb8f2b048616cc099cef903ba014409945b383b60e5c1218377034e08bc942826d05c6165c2d980cb01a610e43158ec118ee330496b8b810b76102a2d9c22f03b609b417185970b660e5c31a860702221f7c0d680388fbf06b44b745b383b60e5c12183772436069c79583b50e6a473c32780391fe604444b741db834e3c6c1cb8f1904860ddc790827103b616cc77780f91f2d16ce1bb824304e20e5c0d390c10b36486c7958def1fe601f4425422f8486069c1bb8397045e49a477e8366845f069c1cb928504860ddc1da804f18ee08bc77c81dd03a20b4c16d836700ba2e0447c86711f821bb438481791822306461a8c3117ba16cc34082f30fbd23e61cb8243045e3be41bb81a705a60d9c02e88f9170301fc042829891f3090c1178ef906ee0e5c0d382d306ce017496b840e845f069c307802f1e360e5c121822f0ab618cc5f6829911f208240d4801e91f308bc2c7817f23b920be41788f9043a46f247ccc83093308846e1422f872e069c307802f1e320ddc795804f0265069e1cb8377076a0d7c38b8363012e0b7c16e822f113209c42cb81a70d6246fc38593aa834f0ddc1af809705ba0e5c1b1822f04e24e2c16f88990b2e0ed438c87170d5a126409c8c77205e304c39b81a7049e31f4453424f8aee3dfc2dd8406845f06b40d4837706be025c16e82df0e320d8c283871709ea0e5c1178bf701b60a7c14c8c1318064c42117c35f06ee)))) (q (q (ReplayFast.packedGroup 6 0x30da0ddc01b0aed00b600d802c825f006c30185c308a63c7a00dc12f037e06a400d81bf037a22b40dd8101042224c41a1870b015222b40de81bb0c52225c164892c8037006c0de88ad0376040410885630aea070416e82df027e1c2c358401b837e06f445681bb020208442b885630aea0d241a8801b09fa0dec49288ff05e202a447889411c2e1ac44a1889685e30d241a8801b09fa25241bd8925037a22b40dd810104220704384870b062a0b8c49b82f111e2186c2fa894485e306f417844fd86920d4400d81bf037a22b40dd81010422070449883430e120c543ef80a90c510d0e0df88ad128e02a41978628837f08440df81bd115a06ec080820d0ad6158c0e088cf06f20d0c2fe87090e160b7c1d8801b121a26d40be84fc9c3302a40794e17827e382a4a1c94712921a5c4a14e0ba416140498f4211842222b20e7c489007e073a456c8ad015650426f3c36b28ad1f8e1c887e29283252431089409adb08ec9914d498e121aca68cc20f1c71341e7588e290426379a680c5171f9133362928c7e9983149c63f4c858a4e34ca3c9cefb1dfe14b43c9819098ff119c9384c7ba1f242fa628c14526a52f7630c8517070e3f22499c5131f9123e677f8efb26fe1e4e89c90dc8c5306f40dd889e86c707548e64055a0b20154250429d8c521954495853311f20a7407a8792853b11cc14e836316be30d488b43638db60e6c812829f17ba0d341b0836318fd24ae239853307f208aa3c9c9330c5244f432a85330f261b6c49581b10e623c923c9c8f9126618a489e865508e614cc81284c7273e30d43c98c5118f614241ad834d18ff092c9d68cb51d4217a43884c7b86b20d8c28449338a322422495c47316be08ac91348f9a27a19540de924d053a0e5c07a81bb25be24cc0d846298bee42842fb86290caa1b4c74888f908e62e1c8d6892a98a30e5c0d848f98bee195433e872f0e6203d495946298bee1954299902511f21c647c48629083a092c307802f0e261c443bb87311fde0df422d81f505264f041b348f991f211cc29984c707f217dc7508710986b2d7c8424c338cfa180c33f4c3180ee012c2cf8c4a985f0c2c182836698570af460a4c27810a2c5242bc84110ad073e08d81ce98331b5415b8316982711d47c84c038bde42c2260c03709812b9e1348263208d208e08d82f302a9069e1c2935d034e3faa290c9fd21be27ca0d2c187186e3bf20b5c16b033b02a408b416b87363d9c32a839b234a090c14c81ff184e208c61b818706ce0da406680c701a2336c57389e5034a05ac0ce8521142a282450892c3141d2b9e50a8a111412458c8ae886a9047226438c839b1ece090c14c87171826163c1a88823180604545734c0387361c5c44c8f6704860a6460191a51832336c4da8a02984f0e6c1a582b5056e30dc4114c1986f640725ffc32d11692fee36d939e926b0e6c49a4be58e2e3d22132c09704c9122e292848a87a301041e84bdd86a645925dfc39b27ad2d2604b8bbe9647025c8654b15812e425a4aac51920d525463368d0691db0d54476489986a222621e6c1bd07990d163159206850f0e44143425786e24c22129c25704a50d061a08344926b493472e492f87362c52495c5331a31248667f8f12923f0d74a1e49018b1e4d2247dc375254d23d6159933c91db0d8c63f48e781521042348c2b70d21237e2398fc691af45743e548c7a20e230640e8efb217d22e623b849c916b314429e48a38d8a2c8a3d6c2a70f59006e451801a914f3c448b648958a4a442a447c36b116d221e07980388fbf1f7c4988325125d1ace1f88fc28b6706ac39f412f910e23b40978933120216cc46386b3111e237c28a838106de07040dd93e51f920eac34987cd05be3c141bd88b5126a24847d188f50a5e235c3978fe4910f24042d988c70d661af41c0836f110e0eaa447c6bd07020dbc0dd92df12662304476831f074e221e3e58efb28d51ace09785b3118e24040dd86b325be223c4434845908a192a447c1bb25be230418f81bd0376370c11782cd02f234ba443c93311da144c460831f0dcf0dbc902871e8d671acc48088df0a2a2f7a359c12f0e1e04bc1d186b312662f92359c90111be145409785b3118e0e040e081bb05be0dec45a86e711da1cbc35946e7825e0e8c29c8be48d673fac47a412f8b66231c47d86b30d8a04ba359c5b30ad615d4371412f8dce16cc46388fb064e24041c081bb0d660af44438481027e3aa41718d490d2604bc3ba880b111e144c604488f8902129426d488791f624042b1857511be1ac448f46e78b66231c47d83270ad615d4373924f11cd1ace2b185750d66230444a8eb68b67240449588fb12a2229c2d988e702d2223c460895511da06f40e08ea3117222f4443488f837a07040dd8c3b0692223a4aac51306de0cb46178f3892a306f40e08f5a8b6706f40e085b31eb6229a49ecf4d20a916ce29584a5120224ac1b7893d0b6524ae48081bd0dc2239c0e08f5b114e14ac1b7892b127b05141c29275032124ae0de92110631248e3ad94549243239c49588c707022484456832523e5248646383811202237c28a892b124247fc48088b52732099c49a869311ea17dc39787149243231c47388df120215ac2b1857511f61ac437383270d8e247e34b8eb6922f472c9b6916892233dac3e5490589b23dd2443c1ab110d) (ReplayFast.packedGroup 6 0x184e2968385125a145c1b78fc927ca0eac30e86130f963bec8a591690b5a1a04420c64b108e1fba3ddc7170f75004e42087ee800f001c0094751800e1d423f7c0070fdd1566003855890bf001c42f47f1800e1fc23a1c0070e851d36003874c8e8b001c3a24c61917a27d217ec37905f91c8e28a869f0e451ba6700847709f9036640180d90dd23dba62dc631216d095e78293991f7e139c12b4c598a22516a61fc5f70eed25264a48a8a986f0dcc9614857903a207c77d8f050e563ed439046a18c4a215c3504bf59a021c7a415c00706ea0e4c289853f1f1e207440f8efb1e0a437413387210d0216b42c1861510552c2e1b78c84936b119c6dd49499e722922491c2b704c9240e3188fa491fb0e4c0c18ae101ca08ec7a286bd258923de974828491df3bec97348e9862a26d2470d0fb1e5e43ba426c3871dee4512014c0290e95199e4268bf50ccd236687d8f4d120923461c18f9e91231f2c40e886b0752224437f93ea91930e4c0c18eff1df62c2c3e041df83be1fd402a48c3855e435a45dc36f21e20ebc9284869800e14b41c9836b07561f2c77d872b0e5216b417d893300521a5434e8868915f00a4a2a48a986aa35c217ec731261507ae3d987a9070207ac17e488988e6356a3bec1d122a91dbe77f87cb28591c363568cc68bb717ac33f45558c9e1c342f493af0375153e36b86d3037513b605f860f21310ef6239910c87770e1c9af91448773105c7d343b78de21c7a19fc51d0ef9001e61b800711dd004677d8f18800f3ac41db88e90a460cfc454800711ee0044233853f103a3bec2b790d3117649dc46443b7867e22a400388f70022119c89e81a1117623441c19298867f001c47b801108ce0ef41dd81830a4e1dbc29f401191123adc19f801111d2149473640118a4a001c47b83bd0776067c454818307261ebc43e881f0e56451445d8ed321fe2362003c5db067e0edc27688e909a623841dc80070022153c0558401115e310c62c88c30e6223441958c3e8a9f17d479188d908c6318c39889030dee2342008c1831d8222a2003c00711120cfc27688e90a46067c73688a8800f13b447485db067e134c1dc80071e4623642918e9117ad001e2fa86ed0cba0edc00880070aaa153c20088fd1d7e174c41b817f0eea04b46a548fd8e62240c49188d087730cfc27688e909a6238429185db0bea0ee496c840701520f4c44488d908c6316c748853e89db176c1dc83f102e22324292838d1e3213b443e88a91292058c6f78c608bb70cfc47e84d909ae23844748c7308e6022c5fe814502ba05a40b388a91192149c1c5817b0bb613cc20f91a307b600b22edc1830a660ef41dd845701c2176c0ca417b88e6022c0b381690a66131c0bd81c12596103c0c4841f11b6125a792c473201e105c98f801d1f4d3c8e19f84d709a623f44708f1f87a6251a748ce9110393c6e8ce91d489db14940c1839309da25240a2887d25ce133278cc3f10e561ca432086bd0ffd3c4e1fd808a9cdb0ef41dd818321ea39b2788c3f3037d39b61c98e6c9247149428989229e074da420383d50ac53be63498c1a867f30dc4778eb1067d3b4e32080f5206d0cfe19f88d1186e23bc29283bd07761f9c0c18ed2867f30dc4778525077a0eec1c387e7067e3ea2769c1a111513b060cf88889d6f067c4544eb18a26240a49ec513127a3ce2754cf9108ee114a751c73d02ad3a862028ec89d230ef41dd85290f891df620b877d08e606240c3849d02ce0fec88b449d838200b41f0849c9cff3dac8704e6d89da397625890dc9c933c8c7d14e398f962ca270bc3851f9130de0d18c37115137be1f8808b23a24bc423c847b0ce24f3c2b183dd08a5356e1f88bfc9a031a4c390860f246913b60c183bd077613b43c5819099ff14b41c98cf9989a03840c98f450f121af4441912f07e21ffa671c36f237532b630c8fc898f31a5c9f24c47896245fa61bc903188e30dc1b788e918e614b47f180e11e0531d6054818098e70fc44744c7188360702491c3bd0776248c2764c6f81c231361f88fe2988f14ac0c18c471292240c28b8c3711b22444a2a4c478f9a240ca2a8c368e8f1b1c1c5814d0e8d30de0d688d0975f0ddc7ed4ba583aa17b411b4791855e4d54108879090db0e1c11d836d10d92dae7588cad042a38e24dac24306960ad41398f2900a200b2290c52113d525f60e89300913b145c44e494987760ef43d749478bea10423e3c7c716d62e9434f8bae928b144c88090ee92870e6c8c24941870e0dbc815851307521be437f90f928d524de3188f469263144444e492f993a085470d40298fa21f243e58efb070e149428980291265213e1b79456909b21344278efb1e0a4832496c6191a012496298908e9243180c9c341a58b2e18140dd401b8036069200ec01b0039243600d8fc482cb006c0b248ff80363dfa127c01b049d23c600d8c709157006c45548b1803622c2445c01b1115168e00d85a28bcb006c2f248cf803625f2456c01b1241225e00d8f1e9053006c76947df803620a2327c01b1d41162e00d858a8c53006c73f4577803639b22bac01b125d15c600d8dee8ad7006c6ad4563803633fa101c01b040513f600d8cf888a7006c6714351803631e21a1c01b18e90c5600d8c7285e3006c3274211803631ba0b6c01b02d9070600d8c4c837f006c62341bd8036)) (q (ReplayFast.packedGroup 6 0x477411b8235028601f46758181085a0ec475b83668f2b061c3ca5097a1da09d2848c56d05760ec490c4eb782d23fd475b508b8a6617d41f8867d0cfe4da43288314978b21ec5e24f3f9e7e4ac42fd93010b3e153a842d08104ee248431a4a9b95361584552501b9cde01ec80d508184ee166c138507d8f763d8a4ebd0310cb63d8c4eb4b978a062e5c1b3507b8a0e3d02837c479172e48640dd4b4d88ce118c5a6416f82de308c6174cef9ec21c242e08cef09992c1623384631609414e1b98a6ea09b1a5c536504588c2158281fc90d280540f627891f4a05f14cc456856307f2423a7eec13f26c505b684e816c9eff0c940ba4f758ce617747ba4def803e09da0a9c53902a606c40b18fbd26e203dc4868dee923714cc23984c707f2246c456489588ce2252766ca9909b22a12763ca99064e2982758ceb109b227cc7e58a349d6328f47e589fa9bdf065c41481809b630ebc3a54d5b88e646a267dc51314dd2ff60698e908bdb4e6c36b8eb082a714e40d8888902a510ee73a8cfb02123272101c5ed0cf1054e7a9820302a618c420b8533030a0fc4670864d0ca2058c5fe84cd09e2140c44b83d5087526c62998f6918e23f746ad433d80a23f9a0a9c539036249f4817820325ee054c4d8887d0f9a207c292833d0a7a3dfc4d689cd07063c620a9cdef205e3b1c1f8818b094a3b340b18bfd02a636c2763cec708c629c426c8a789d8f0fc40c584a51d8e058c5fe8da902a713348e8847902a60ba4799503b8da6300c456502f8a7206c4101901382c60fc47e3937125b211ec05284529fdf118c3ae4fe3853a14cc1f885f518e24da420383d90ac537be29c8def03613c0e29983f10bea3c0c6704def8406058c6f74ef79dee452a7d8d45512e905b61f885331bde05b407b946693973bfc77d898da3964afc8b44203840614e444481b0840714e44c681b102c6080c81e49b19e0a3ec44d88974936f26dc4b9498d8a7206c41f881710a664da47f18fef227a058c81f8bfd0ca6140423d8f4108ae272c76d80f70d722434958840f131a487a7f7c53903623fbc29983f1099211e4282850309e21334822902f202640ec78b50138a662f348098f32a0773fbc29983f1099211e4266902f2076170c8e850459fde40bc29c83f1036240fe29984c90a0a140c278936922e240ec78b92f0a07713c47b180d32131133e2298e9084070fc40b48fc708f60e7481d820282a7054c03784cea077029481d8408a07b3f1c23c83f1099a3ccc8e8502f9fc639d480ec46308ce29da808c3f123a13fbe29c926c9fc714e439e4e919d22032c01648d186d623427ecc40f0812164c1f149d7848e09da4d8c9d7136e4baa4c6c9b1131a262a4d8c32b064a26c2612c527184931c61f88c709f8b11849434fc38576159c104498386d633223e9c387103a1f4c413497b9306437c4bd4fb598de3d127d8c9c9139e437c4d94f7f89b225044e449d989e2430a4ebc9bb21be275a19ec9d9067a278a7bac60d03753da64c184d91309272e4e589cf1366271c2928c369ec718cc31581ba9d233a440164f498a26143c4ec4c7398e62daa795c4791e653c8e04b9324920f0e1c1c889069e2f114c23d907301153b4e2f18ec18bde06ea75fc47909953ade34487109d6311cc327854f07be46ca748cc23204539fe1f892d89cdb117c04542a182d2431204dc1d101360a82705c8770eb63dda6ddcfc71a03059c6804d5b899a1af47a280e125e1352e12182709a0305740164cd58d3643bc362832321ed31c6801816723a1263618f898c98c30e3c07284d92385314e06d8cd48ad7105c7d8856a89ef42dc9058e0b09ee31c21a2c34503751d3627e829e8393071c0e4874c800f402c003468b8d16049c23f4bd78a4a21324a4c5f71e6100ae0158a8c85f73f2c77f881d0a4e14445eb402b805606b417d48e58abe40fa439c50b0d1e11fa423c3e109410bee01582fb14ce211c1b781a3070e39fc4fa484784fa068c47289f50c2629ca401c38512590bee533802b05f625b2378c8031fcd0bee0d18c61146d00ae17d83a300550bee5438a670de20e1c17d46f194ce22bc54442fb86de0eac3e58efb05f61a4c292811f0e521af437892ab15151e9e79790de8057211c5338a8718a625b44a48d0108c600ac0d08525072e144c54589f5144629cc1ba841711b229f49058bf51f4e183c4358873017e30b43d3923080571cc432a802a9a03197413e81a10a4a27d451188e510552526629896d00862524231824306f229cc318893704e6034c32a8cc7a1423c5c425494986f24b3c02181a10a2627d47b1894898a72a1c4b68c53198d15663aa8558998f1494663474d8e9a1562663ca8918fe288a629c51303422a244da89f495b3144c29f8f4d1f45211e629884714ce331c0d08a8712da2b6451b85250a26288c4fa8a8b06ea3f2c46c878314fa3c145fa4ad9946e18c41bc851312da27d4545838f01ca3f2c7a291c30f062b6437c8f05072a33b49ff894895b32b645454cc7950e25b40d08513190a27d451b8a231f960dd43c18f050e3e323634991a0990b1cc4481479186f606141578161073a220490c88290f2131ce1108c8c98a7314c5334c6386ea2362629c96d03422a1c539889d103a3bfc51b8fcb13e91d76293875d1f95211e544896d14ce06845438a37129a27d230ec72f18a5) (q (ReplayFast.packedGroup 6 0x4861fd840b160a04840a983790b62068457180731fa2105c6708caf0e9e39bc8408fa7275218c481883b50d6205fc8874ae3a01e2c122d8cb05081604840a98379216616c43188b070cfe1d3c7fb930b00fe01ec571902f08f23f1a571c5330abe164c7998ae31bd916c61fd8b05024233841f885b09763085c5d843fb82a60de4205930b160a14cc20b83fb0342508490783b506ae0d647078ce101560fc426e82351852205c03d8dc09a43059c78943fb960a054c2058379076a0d4c1aa8c0f0a661aec21d83fb02fa05fc8b98e90998f4754280841f07e23f1c82e8cc71a012c160a981a10a662c146384cc79fea0172371c6e309992c16582840b0242054c1bc8451034250845848cc700e63f44737874f2102348420383e302fa237a663c1530242102c5828b090342508422883790b62103c9658d210bd60f8c3a7816711bd2c261bc930b09ba0684a108451076a0d547f38277102e08d40be8b08902f180c2dd8816995f3eac7378270972f40c479986b287d7171c1f58def1ee12c262668f2b01152c165828b07881610ea581c24724d51a361ca87ba8817054c1bc840b0486010c3468e1b126e18c40698273198e2c0c20548e983fe23a4216836695d332bc7f9468d82a6102c1cb824302420de429c8abf0d1a05a43dd8aeb160e0cf418a87368d1b054c2058abf02422c1c19e8e1b0cde10361cb824306f241ec1b3840d089713cc7a0440d86f2010c1218397172e14cc839850b0896212c2068fe700321a34263440d81fa03e42998043072e090c1bc827115d213f42068d01057207e4a2c4b0782a6102c7f98b038caa386a575c20121812ba600c81d31f850cf6121837906792afe0178abf15cb183c8eb48e9856e0804474454f88e6153c7a743078a6613342648e6d060e172c2829220954f14442878b9c86670ccc70a412986b604a461145b1881e10242c98fc08817054c20585b1154e01cc4434aa7960a102a2d8c15308160fc4299837916aa01cc0d085b0910f14cc1bc81a118e219bc3a745b182fa400c2d8874e8817054c1f890b90a722a9c70d8887081619c429981a118e1102e2059063105d2b8e27884d0954f054c1f890b9024214e470d8887154e118c5718b0319c12b8e5848aef15ca2c1c8bb8525072200444354aa78a72221c5534aa9a1b23cc46918fe8954f50cc0d08525154e14fc40f8f0515c645dc575875d15512b8e571875d15392a9e574875d154d430e2898a3ea17302ac85c50c18dbe0c6285ecf631b8130a60c084cd028630a48a046e388f21b8a85cc1210a720fc439b90b18bf2103a03cc8a51e4101d603a8079222d0cfe299833ea10b060478981c096ab0fc45aa415d8dba06ea092c3b106f242140b3815d2162025c0e881d3085a308c1b38b97024a3d3a858c237045a179c7b8508587e213347e3903308bd20ce1f8883296ab14cc22c845720ba10745aa4e1b824214e439b465b8c06196a6e0cc2311612d66299900f08ae107c9e44b558b86196a2a7cb59093d04860a9837902424df42a7433d9e8e0cf41394577815648b22a7c54f0bea04840a9854f0e261c5443d85770dae43f42cf88ac92434ecc13b454f8242054c1bc83b506b20d541a981a10a660fc45aa847312560cfc7f691171e9e3fd40be8c030a9e48b4824908512424e9487e4b558242054c1bc930b12fa4bbc29983f126d20ed41aa81a11dea403c070909d0bc63d8c6e0874f00f6487c7408b551b1a497c70d509d8e26103c36b809d1ec61d3a77ac53307e24da471485ef1da64a7c20e8ef52596115c2f0809d0e9d38a6714871492fb17ec4be4e139c8239dc10b8e1292fb1c4c4be87130e2a2f142cf9300a0934a8ca10912091331c5c7b188989c53101c683840e8a9f153c327870e85eb100c17a4e09880a01cc737843e9b83403c7a7901b1a3313c484c4d07809a2772651cf63241531ce6838d19042e08746e04b6b96d631cc65182191c51346668c8e089a931c84175c373149904860a982eb04560482206c24306f2447c7a3422b8a660fc467093690cae15c476983d5080d04860908bb7072e010c121837907e203e40b8822b1fce4124028805304e6183c01793c921621032115c53326d2090c55f9081172e15c4115850882432edc2fd81210156025c11b4bb7a01e1cc484e801f176e3fcc2e38397048614cc1f8865726d205c40dd8ed31f2e075492a42eb82a61cc41bc8d49216614cc1f8936905d601cc3a790b91ec605f48b850b98bc2400a175cd4921660fc40a9873106f20bac670840f1d6f1c242f1901b13ad0bae6a490b31d6e054c398837905d64a8c9d392ef1c2a1c242f78f4f212e11cc86c92caa16706840a950b18e161c242f785e305c641be8378f4e9a932c146a44f3180a60f7484b4d4987e235242074b05814a0fc49b8853328ce3402175cb0505d53ade0a985fb015608d411b80971e6201f475b83f1125605c47b84f318bf602ac79850a58db6194a798c2351a9708dc29983f1201e103486c8473222e3fd47a74a9b8a0a2e5a175d42715361d745004121872e010c121873106f2048400f8fe700323cc402e88b10be207d43078635005e15b415d82ea82430e5c12183791e8e2afc6a590810c6a0d9c2b6860304f6212c15d8121214708940ae8180a13b0e5c12183791e8e420430386349d6f0684a10920f06f2) (ReplayFast.packedGroup 6 0x118423189aa909f119c5c187609097220c78c42bb8a220aea423c0c113cd1346268871090670fc43fd47ff982a19e23fdcefb1dfe14cc600937f21ba1404628474192c2030450b404987e2012236bc417194507ae19281ea8d13025c573465b8082419203ad03100e9080e31782028c470b5c791413d827a211a2f3c4011d4117862698fcc8b631cbc9994589872a2eba112c225186115de38b8c12801b1c04006456786d6414a2aec0210055153e1218cda8a131c1c7eb44f5a266309a274c39b11e10f462c483d089bb040c55f4301871a0c021c4c389114513462ce8f7c84bf0db412f424f8c06093a25bc3852521003610e800c89470874311442f86f622aa19cc21d0671108632886d707f21ffa206c36d1991102e1d790ee87d700844cf43b586de29ea1abc87d0f0643748b4937f05ea472a19ec39307e214cc77f8efb032606440708145167e2194320931709a10c1e2888a3284e30e0c13842e58c3224ca15dcad91f461884274842e84e318844994247896e29ba115c36d10c507760de8f2082f7144c427416d93a219144d3415388420b9203acedb11fd012ea039053164901262fa816d25b100860a9837900420e5c1da8153004214e40248075009503f612188e880eb0de4121863104e624dc06987310caa2ba427e884b0cf203f40c38b148097054c0108049072e090c1bc804b00ea05a43dd8aeb02430c5419e86551fe501d60a980490042012c3988655081a3fca024c5390e6e05ec29c85330e6e054c010807502d2010c0d081210db6409402440758a721cdc03a817b8456008203ac53900ea1cda07cc17911bd01d629981530042010c0d08397048604841bc804908e624ac5db833d0c1e01d4017836709ea41e203ac0fd01f2070419e804300ea3cd47f3868928b901d6021839704860de484082710c6a15b432b82bb1096428c28440498a4a0e5c1218971009243fc4b4404b805e2b9477e4049903a207c6168f05048d00861838153009600841bc8049261601d409f83b50e820d4c0ee82e112361a9c9868f330b7a19f203ac35702a60de4024930b0a660c1c02581a108e63f1c1f88f4f18e2059c792817b0b864c3424f88331f564122024c53302a6012c01083eb1f7a03cc03a8049184600b41f8888716b2459a1f5c15300420c1c02584731f8e0fc40b3817b110e20cc2a7435780960d5c1acc47302d23f1a1abc04b08e600841ab80ab26810d5e29981259ec20494045430782a606840108fe30097054c1bc804b076a0dfc09081a1265e0d5c183886f0c8214cc63843578042012c845430787e226c2025c153034204844ad83f100950bd60a286410d7a038478d404b8726054c0d0812100423d2439889b104c221bc7ef91c3028a3032024c04b0091091e4bd898683cb3a9c772404980922294940402183ca0084299824721924bbc0b49116848f0bd40f2824711be05f422542f58042054c1bc83b107d614e439b824703ca11cc46f8f4f02fa1c2470a424783ca04840a981a10042465c4bb41e5804207940a9837925de0e540b492ef21920c1a0f2c24708160484010815303424cbc17a83f106b22dac639817d014a3f1c26683571db640cc5f581e4889724bc725440b824200840a9824703422574299837907e24da41da83551dea1aec670909d0b76275c40b901b1c1224bc90f424782a60ec40108379048e0fae86492ef02d20c1e7e3830703e20d5a123c539048e1cda1acc3f10a66008476a83571f8e131c0b4820486af14047a042f5932626244ca899112ee191426c87fa848f054c0d0802102420de4123900f19c2257417a8e15013a05f4737917113ad0bd66708eb7201d091e1f8815306f22aa420392cb0e120bd20fec21f1bad076e02683e2834b355410b8d2882df1444822407d8c8a242a010c07d0042054c1bc81a11eda0d541ab835902de06945e392a3161209dc2398533089641e20d2c1530042068403e920f284214cc1bc930b07e202ac614840f00f61d3c40b900282df054c01081a11eda0d641ab835500fa0de40b78bc7254609dc84085e10c6a10747a0416f82a600841bc930b12f904967b0943a80fb01f40a9837900424c2c5cb8cc680fb054c1bc8021261617ec79f887b0aba091c807841d23aa0fac2bb402182a614e4010812502de01f439b416f824a00840a9816f01560ec41bc8ce107e2137481981db045a08d40ea81d10bce41ba0b7c57709ba338203ec379072a05bc370807d03fa1d3c7378caf1ec63bf4491416f8db6065c97a831918320d6c15a807d03fa303c85e4125a01e00860a983790a7242cc01081a52842049403e8caf085a025c682816f0ca504960558124834b102c0a98379004214e425181fd044a08a40d2856723aa107c9e490968acf2c0c92541a58abe3b6c8ea841f279209d40d287370db61c42251c0210a7205a425187368817054c010840b06f20e541f88169060d102e29c8125a45a1cda010d0b302a60de4092920f004201f4675874f1cde32bc7b8842d1e42159c15d83b104c900860108153024a42cc7e880731cde3c841bc874f1202054c1bc8caf085a1d3c90790910c690086116823503a2179c859812507e214cc0a9840b00f64f8c46f802088170de43a7865b200504960558153081604946778d4a8817054c91681248243102c09088a102a50fee67981091925)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a43948f0d05093ae628990d30d9e21f47ef8f0509a62fd45324eb78a4a236254fc4d7153e4ca2750c453165d225630d889495cf25c44ba895f15ce15ba71cc97112ea1d844af4bc7978e194483d403d833e00f24a0c4d7128104e685d8139024e41c2328c651082e15dc2b181bf07be4872176c36d267500f601e82ed1c372c9451f42ed85da00f451e4e0f8a26294201ec03d05da293c5288b258a260eda267d055103a3bec89143a5a4fa29c45928a20807b0bb401e8975265e0edc4b9403d85da383c2ae803d0706144c291836f1f52135c2698fa108c624cc3078e38807b133c1c184811532448c26b86c3110622147ef87c90eb6509c01e8b4b082e0e9454b4e0f8706501c1d587d10f920bb470d85131266183c707802b0bc23e8482a84631c7329e48fd8a829c370e0ca0383ab0f963bec707802b09162a62707c1630706501c1d587cb1df6149439586412021201e36790d3100e3c725ebc32512452d0e3678fce964b118ca2d49a3a1a6286a176c2ed13462c942ae8963145a119c1c18fa114a12c9617689a3145a0e8c5928bd693472d0c2ae802106f61e44291865d074614e439e838718725064707836f116e268a707c97508ce14fc40e9195147d2d0e5a18def915e28fa5a1d40717ad26fe3e58efb0add1a861c38513023e1a840bd42ed85da28ec4dcca3f070e204e28993e528aa1a4c3e58efb168651aa176c2ed0aba204c4df89bd137215741c18dee9c131b549d74def8a2620a24dfc6ed0a4609441c18a510a260dbc7d08fa90d43118c26986a09027204c4df897098731ab47f690cd0e2a1c3c1599396937f204c1768975265e0e0c2ae8829a7ca30e48bf46a186de148c1d593e512661a843e5481385da1574010852304a20e0c376881310522a5a409c52304a20e0c37688131053144c1b7874b1f424f944998fa90f96118c26986a19df6160c8bf872b0d921a82409c37b099e04fc3568fb71fda4334a3792ab05661bac96d9344899f506454284d3202e1af43678c4514c10ff629b8185027e4b7c93386ad0a3a204c24f85772536025c2678ea910ca0ff445642ed85da258c17688289347148c1d58fa90f96134c77d90d3137d20a64af897504e225a44ba8383265e4f9434989a307561f2c77d85370a4a1caca3586410d7a2cbc84787111052100ca0142ed85da29341d18b2516961f2c77d838314a2144c9f2946b18731a4c5a1c6bd25551b36a0394191f510bb61d185390d9a1cf461c8e4b280e2d2c3e58efb070651ac35e8c4505da2d0c28993a127c90bb611d87c105da2972366c6cd005637bc2928383280e509c5a58f9f0f96118c77d90d328d61af46228a549bdf14941c1940716961f2c3e88efb0f92434c395946b0bc2190435e8c4514362d2c11d87cb0f520e0c29b905101c20a142fa81e90eee4d4452b46cd8a4a0e0ca038b4b002300443e54681850a038459743a5a80e4bcc54241758a4a0e041b7851323560e9437381750b061f2c3008efb28d61a04366884083c3094474781e127b137069458d7084ab0a9c1b887cd04aa1ec4167449d8a3a12720b2c165056a222a12ac7cb0f9a1f0478282549b7b239423f4d4b86e64c6a160c15b2789094e11d861b05820afc12990e49a470e6c6b84cef8656283a160d15f0582490c12d4cc784ae1f32657c019002a05da651c597232618f23e3c7c71d7131ee0dc802c98e7170c0dd4c51915a158c88240879f7a021c04c81bc810f031c7de8d0125de021c0de4c31814e4ea2454c0d1213107ee77f88a90f26472c0fd80e11116408c0164c29a2f203740e092bc81470d2c05142b5856a04dc8944c279ebe08da607c88b181d0c0e0a6830323f1304e584944c89db0f8421e4259a71213b412c422384463cb2607c43f08820f8420d802c844707a41114c0da7f60642600c23b289a471c9c442898512401a5f5d0e3150d2f4605385f7236d235e46b83a887130c7c153836b071238e25e7c0a722f52efe078802c976f2d7c22f8533186a39b2491c38723e523be477892281373ef404d48a986b622a22f8c5f103aa08da5d7c32b18092ea6551832515812e5e3e39186848b0264016409b8486026a043c0f1010d02363a2808c83bb04d409d802c8137026c0ee407983a201e20dcc24522a506de0db81b90f812e0e34c837318f52236446912296e70e1c5e791228e5b0cc43964b6b8c8a3152490c5dd062a24825acc519093d2d360de827495c72b8c8fc475386da1d4a59fd0c901c24cd2581c517160521b618f82a710d92c5e5b98b28962b111c3ef4b0991921f2a583ce3b1c7e10a465e4b0581da00b2581c3831ffd2ba65a689a684bb186c3b0900504b92b9e797876095cb09240164ae38f12220c58b4ad98d5a1c5255fc36d1f892aa6a248a1693af36f45d4491b8492246a4e8c35b069a0b824d8c243177d267e3078bd093273e8c4ba49898d9e3f7a4c3d0d313d92506361901686a30d441b2842e876f0dbc1c385252056250444887cd1df63c141db946a8817102c928497d86da287a470c37511c125ee07a8c4c92ef118c56c49379f1206ea497c65526c1248e77d8eff26fe245c0a2929692370e6c7ed490181d603bc01640fd812e03f2478ca1b1f462982474c36f13f922aea058a1891470db44f342f781ea0bda443c39b110d228607a865526d5221e121918c90c7) (ReplayFast.packedGroup 6 0xcf43e54b5585ca021e043802085cb0b944fe4ab58fe214444f78fef12ce2aac043c77d19ca3ef40434aab86ae3c1412347f194c63ef44f887f119ca2aac3be8087a11603cc04f8099010e31ea555c3b5145b287c52a823b182526fe356813f0bea02a463a92ab098a103a481cb531509185630a852707fa0e3c67c47f18a4e00844be8d3312d11afe1de881c8c2b00f413c861513fa4fb41db89fa85cb09c44f3427980460ff4172827914ce00ac54686bf1c32240a35fc513144643cc1338693015203cc999427985ca1afc13c86c1951a0edc54546bf85ca299a156c23b071e149c0c1853d04c2467c7ef886f1136207436086bf0c8e187c3e087f1023a0ab2172c3fd05ca0e3c293900f19c2038432092fb0325228e059802c85cb00f44fa8023007a0ff478189f505ca0d962998365178d1b3628989fc85cb27bc7de88a30d9a0b94a2687cb1dfe3ac458f8f6891472c7c2ae46cd93de14941c186cc85cb2ad426c8ab08517228c7d4402380462a240118a67115e2a3213cc5131519008e1fe803d004629ac4fc8527070609e43e58eff155509e63a58a9680470b941fe803d00460a2c4df8f5316a609e42939407109926fe1c18a2c85170a2c4df874b13f92bf64f3876113f9273e289850f15a5008e17283fd007a27bc5b5853900462e3c39e8afc84f314cc7de8f8d07e22d5405489cf081e03c49658be11da606f486c909504f12bf61c783f116aa02a420780e101e217ec8e08c250896118457e49cf87e22d54054840901e203b486c81dd05c5008e2938021171e2ae44ce89c70046273a5b5cf1d1f7a2c7a574c61b06ea2daa55cc4670eb926e653684d914c90b961728a8907fa26e41728a67071e149c55c941707561f343e88f050f9243fc5459413151a29cc2898bf49573315c54642e587fa26e478e8ab905ca2ba2555c1931556150a574ca97164a2a52172cae9071e0a2c17284d916a6310a172ca7905ca2a62621ca7105ca2a12145c527071e403c67080e10c82064c3c38eff0f561f2c1454ae9871e2ba4a13807c95d32ba48ac941895d3466c555826095732ba455c4b5388e614cc1f880a908120f6c6dd841f01da115a58fc3f10152403c20480f101da3c8a574ca6d09b2465c5324ab987fa0e3c537851304c2470c555c14501c24dc24dcc03d07fa3c744f789b913f10d961b2833e93730e0c4dc8a2d93e20b944fe49b9870627ec4fe85131fd624cc63c89e70c1e1edc4f94615807a27ba2b9c0a91cfd0ff651680119c3600f400881a913d228fc28986150aba0ddc2b98d9907f925e61578fec8ae74cb41c984d304c215cc7ef4615947e18544bc89e893530ddc7868fec92f3149c0d487310a26258450b8375072625dc51991a10bea3c0c3568857146e178451a4615947e18540d48f2090c7218c5744615947e2aac55c852518fe06a44bc40119c3628fc008837b14620e1c5a98c430c2a366451746159c3628fc0088a31070e2d4c4d482e9163e28fc30a8a309353310c293836f06f6144c01089b9135136661578fed146926a629c873d187226a2621c51318863c9430a877d1b313cc605485f5066536665178ce5146e134c2f0919b10de207407086411b321e4a792cc4305d22c7c30a4c43964215724d4cf251351004670d803d0a72004496f8c430d5a41645a78c3f1e5a3d4a5a7c73d25612c861b78513169d2c7e05485f5081e3d845e788139c2a2802008ce1b147e2d4c0088a31070a204a008ca31070a0dbc2898b1f00222d3c5904615915e28ea2acc5130a4e25dc1c9818309a611c444d8fdf23861f9c30f86150d921b2c07185589e5f30fc796cbcf014e3cae7fa91b496a700f44f44b4f89a63322590cb531fd62c8258fcb1f1fd62d3a792c8b7169d3c8e1eb802c9dab0e147cd4ce58db605a49d380a70bee33948aa43fda65a28ba008c3850a4e00441fe4e1b947a386c0d4803d147e27a42898ed50aba230646090549dab00f451f8e1b142e27a476a89e90a4e144c4b0897714663c8c82a8fdd00553c8e1bb8513103a207c77d8f0504ce1a4c8669137145d3b5650b852706ea3b52790c527142e28ec63f89609c3728f470d8a308ae71af40a28573145d3c7601e8f529e273e54a054f0d86a64bf20fdc39303f53bd61b788d89dcb0db42878cc887fb502c50b403d87fa00f40d08a309db728ec50b8ccd147d3b5646c8a34877f148c5278a19149a294426b8467077d0ff60d083fd007a290a597ca51143231fc52645c78c36226a040c18501022cbc2e3924b1ee2182c6174eb994d629bc50e8a6514ce1d847a685e09d43124c7c84bb592be1d844b84afb83b250a2427ca1b109e297254fc5770dad0ff60cf83fc912b1b3c57d43fd807a06841fe453b89a6135c54143fd87fa259c53685250a76298c2888463112a008454f8a66912b28748ba8a6e8a770ff4536853b004229b453386c309ae2ed4537453b92ce287453784170a6e0e440c28513112a0dd45358eb714ca499c8ac865114ce3a8489183e110fa446c90e43fd92ce29bc75c802106f61e445338a5321a6220c3e4853b07fa227453143fd8f22294c86988830f920ff229dca6714de144c29285390e7a29ac61c84670a7629921fec3fd0bc2299275cc3910a4a287411d889506ea45d45358a631daa294c75c8f0314cd3b561c882af110231147ad80e10d7a)) (q (ReplayFast.packedGroup 6 0x13961bb85c102b10b7e272805505be256c4ba813f265e149c29e881f1e0a1e144af455b8a4e1852272c2df027e156c0ac80550ac60ddc9bc835f055e196c3798a9914c2112427294270e8e0cfc01546f38a4e04fc289853d103e3c14379878588be099a379c513027e0ddc9bc82af06b60e5c50d838b23860384982465b80aa1b340ac82df027e156c2b1837726f20abca214563827e33ec4f7852714de14f440f8f05143a25dc1338a630d2647a216fc5630a4e156ca0c853d103a0b7c53783970c5250644a542df8ac6149ca0c853d103e3c1440e855b0c0e0e5c16f865b06ea2aca32dc2df14525064293853d103a3bec89b42df872e0ddc29394190a7a207c782881d0cb6099c34986ab055e306c0b6c2df012e05b2355c8e114ad196e50d8629855e35c2303ca1d04ce4134532456382b2156c02a89ef06ee158c2e0c2af26f5156e1d181988973135c29d8afb1532122e5fa8a7888bf1a4c9394443908e501455742bb88c60aea16ac52323f205343c284b7100a12e49f742a3871605343a384e504c10a0e0a684b684972d7c10485c1081d056629c805510b206641cb81591775075e56684d309ae4cb45bf4159833214e402a885902b1066629c8055036105b615792bb03ba062448d415981e64df202ac19f00a9016e5028327140d015693b815901b6015481c8fe102fa18a40eb901900aa40e40ac80db1fc218a48f192e302fa016c349913d07b62bf202ad2e300aa27449b74055834240e40be815f25c644f407f853902b2015448e851f0d561a945f28571033210740dd85e30e26172422c415f8a7203cc39e405582b2509c06d81a1207244f49718fe1005618a4291815f05c601540b6848b138614fa0afc1a1227a4b8c07f839f02be2ad412588a522de0a8a125c1a1227a057c55a86a70d5e03fc1cf8185012e0b6416a8cb507e6117c141942482bf00ac0b68bc7171e270c2a0415983420e7c0c28539088603fc81c92e325061cf40ac92d516d615c4352887b05c627448f18b230531056681c815f02b24a0c97180ff073e4dbc572835b069a092412588a513a24e2c7cc931d087d0f461e88f590cb512762ad87108887068429c873b088644f4971802b0dca148c5b58bc905c607642b8858728322f1c24e853d1de23aac3798606979344f43498ab515f92dae29b923895fb00ac2918bc709392bee2898a988c0f207477d90d314bd1276a0c8afb0a79110e1cf844301fe40e40ac815f26de0d3457e4443834214e439d839f01fe40e489e92e3250605640af860715ca3e5c00b835b069a22949c59059088612745e38e80891750cc5b5853e82db00ac2918bc724fa14f4245846302d9270e413875b103a3bec93e90d314a60f14a2d8b328917207477d896721a6122c4e14bc78a7600aa5c7c02b0a7615045b5c8270eb6281450389ff071a4d725aacda91dc612c476c4b099b1a3a042588e948fcf17d43888343214105d6a2a817520ce1f2a058c1830a7a207477f881f072621bc7ef91cb26fe255c30085ad0d9212cc3f787e701621e8256cc5f515b1238634b8a5e88370d5c3b043e1a65a295a0a0c24901d6106c06480bc8143222c01683e10282028402d4575951a47e453044ef96be2f22274c0f5201d033e27d84ef019e23820dfc4e90d561a942ba88ed037e0bc47ea43fb87f639a20fece8b03fa3272427c84f14c12bf67cb8ae506b64e12572cae51f2d2bee4c9881e95bf368c25a8ec295730d6c57d88ec956b1abc3538570833306140cc4ab1840241a24c9cf051296099c50d919f1451252e2248a988dc71b8c264490b86ee4df2303c607263923c6121837b1295238608b804d0879219e12490228ab7157c2ad86ea89db147420b80f101da222c276802c8fe32b3c3b08ab087870e0ca268c47251d0bd60688c5a8047008c04381a90055021e0118087035200f41fe83c3004214447f7895f0a223fbc1c785270fe23bfc77d81930322437417a86368fe321ac4c943c383520f0a2b1c9e713fa27ec4f988e113d90f0e01083c286af3c141ab43c392b6279c8ba89fc810f008c0d4808682db29c453c83c314a9021e0b683fd010e008c01e91970fe2219c7c68731253a14cc2b18c7090cf49f44b48a7118c229e23f8c3651e0600841c7852710ce18564ba861512d505b601181a902d90fae53c8a1f14f6318c538416d810e0ff43f894270a4e23c40b683eb047631bc3f148f1a03a1d723f8c3fd010e3f74a0c87f1071e149c4b8886790ce212e3c4884a8fe3008455c8ae68c2b257c63189728bbb25d455c8a9687f3105c299908f18420fe40df9098855b0dd4156408780460ff401e808703521772122c09f048917764f88f030042403c67083f128424c9c981909909e23f1c7a7817902fa103c383926305c5021e0d489f10bba021c1b288608bbb27c47ee89cf04f23da42b48adf09b22b3a241cafd13f1109633d867d0bba06fa13cc07d13f1021e36693b91215008e1fe8023010e00ac2128a6704f2120c3be8f311419120e2418a22884b021c13c84250a221b02241cb03151910960438a6684f3021c13c8a72810f09e401183fd007a185455a87f116aa021c288940716d633944df8cc906ae2c2478294070a4e060c28888f1144228ac3e9872125d614fc21284831a6d2c2611d8b03289a2c245304b6b8a223fbc4af8527289a) (q (ReplayFast.packedGroup 6 0x182405e429b82b206a450e8a6f06ea29ac0d48527258613a453141d981e605640d4813f014e181c07581d9070a0a6c0c0814527f6150a14dc385044e49bc2a140eb855e07d495c92bb278600b4075824919b5076667d8527053607640c0814505620c4c4358eff03220e2c5b8905516ed0c4e1ba8fa30ec22fd45c642b1972a41545cc41d9903a207c0ec8eff1e0a0ac43b08b7523f22e4a158cb95029a2de214dcb3b16560a8c59b4227a55a28aa0ecc527103a3bfc2a181910716294a0acc53900aa03cc0ac891d03624b7c0ec813f0d5a27441738377072e3fb415982b107ed063e96f81d9027e1ab44e882e71f7a3e3495881b107620fda0acc0550a7206c4189802b02b2063c28988c3265a29820c7c449072e0ddc189802b0c52063c0ac80f3027e41542b1886b1532099c1ba86930e424b7417089d10c1e076415982f10cf2089c14d431382b203cc293813f0726212c189937e8ac704fc2b14629903a0564079813f00aa14e40d88563872e0ddc77d8eff185a245c0fc8562831f196c0c78607005641545144607a32e03ca189c145015606020c7c1590a4e207477f8efb0c0e00ac31482af073607d495c92bb06264f0c016814504924ef40c74629a3f242fc59946078d7e03ca151c4d70545160e2338a948ac72ae435389d087ef15c43a643eb955a2b1c4bf8ccd15890cf6269932d16590cee59a84d3166d07f656784d315ad06fe9968a5282eb3134533417387361e12079c05502e6279c0b980f3283205d40df895f144206a450e9407076e28a40fe85e1051715cc51141fd903a1f4c8ae8a1a837f05d40b980f312be289c0d488af143905d6515817381e601540b9817513fa256c0d48606833314941c3828a82eb05cc07994190a4e14f440f8f0503320dd413387211f46160c0ba81a91992149c29e881d1dfe298c1c9886f239602c432080e1206e299a0bac1732832149c079817503320dd430a89271992259a0ccc97503521034537417582e65064293853d104e1d6c40f8f0501e605d471c81a9281629ba0bac1732832149c29e881f1e0a03cc1ba87611c7206a46648a6a82e703cca0c805502e627f443089f312b6134c0d489f513de02a41c38feb1cfe27e20b9c0f3033206fc0b98975150a134c2b98a8c82e706fc079817512d606644938a65283202a42fa817308224cb452b8bd1141641640af81fc82eb06fc0cc80f32832134c19d833d02e705cc0ba9001122505d62fa837502ea296491287210c1e42820b9c5f5015210442078fbd0d560fdc0b990d9046e2d7c0808a090ea6281219ec4d3067625b435589650ea63c0c4b4433b924e259c0ebc57314cd06fe07981bf12ea2a14269897b151906fe0cc80f3283206fc0d481d7070a3fac54084d315121aac52e875309d229da0dfc96b09a606fa0ebceb9083629aa0dfc52712da2ed419e886a8333149c07994190a72185476681a90e7606644dc83b7070a0dd40df8a5f22ba43820dfd2250e42183c33f867b0bf219047bf8a1283333b341ba85c103324b0c27483ea83332a5446c8a8082eb06fc3f34173828205cc01640f382ea0664293941901e614f440e8eff02060e4c7ef886f23964dfc35e864101c205148628a1b029a3c6c01541758332149ca0c80f30a7a209c3ad881f1e0a207477f81030676502c0ba892714de091c53288cd06ea298c8e585590caa105c07091d5005505d60cc8527283203cc29e88270eb6502c40e8eff020605d40158eb923f20e5c314884e82eb03cc0cc810306761aac29394190a7a207442790671c8103ce081817503ae14e42b180f30e7624ba079c0ab01e6242a2b1c10302ea112602a85390e6e242c0d841758332149c081941902ea28842698a231f7a0fc42b187fb25b220744628a2682eb0664293810302ea249c224802b09a620165408c7f150911260cc8175124e50647c68fbd0d56112454b8a6108ce37845a386bd25c91126293810318fe25dc53b83f10ac63384204840f0b2615c20bac5270206506413e8449100a0dd463f817511e62a0435585590055201654b8a6f08ce516a0bac52718fe29ac479817514b91126081827d0cba201401584d3150a237453281752816295c22487ca900b211c4028a6e908f149c4bb8747100b502c3e5852706791d1e7818a6288930abc691419980aa279c081844900aa066449389fd199a27e20ccc10303311aae36d82a08c0f047c4f7444980aa218419dd41902b2181c1cb87470a4e14f440e833b08922a6446183751566297a224c1590c0e1d1c29394190a7a207477d881f072e42fc01587850892264c89b86aa8f0b07d4a22433ba8321d1c293853d103e3c140ac8a2b144228a434b90fb067609848e1814501c22ce44c9474780aa279c4fe89f313f60dd475b4607a8321d1c293853d103e209c782875b0f0a502c3038a6e8f0b149c50e94071456288446c8a288e8f015429289f313f627f477a89ee8b83504c29d8a8a89cb288426c8a2885bf1784510415983ae04fc16f81590e8e1e140cc837709ca519493986930b82135c57d8a9904ce21ac6278a5e8f0b075c16f815900aa3d4c1bb946513f6135c2e0474783ae0b7c0ac819906ee51942e086f389ae28a232dc513145517062b1802a83af056416f819909ca01540eb8fbd0ac5075e0eb802a8ac714cc052890d07e213f47f086bb01b5) (ReplayFast.packedGroup 6 0x3bec1568f1900550ab6287852309a60f02151c19f054644f401542a38342178440e88271df61d6c93b82a19346512c1384279a3122572138d0d314a507f68698a4082e7434c1d78ba682b32a5c233897481bb32bc8bc8f7b01b902860a6880680ab02840b982bd00aa00f436640f393de0eec4fc40a1854609e40798173057a028402a8023007a00440ac81fd04e2134c15641fd857a01540118011007a05cc079827902b2028429c873d054207f20acc52302b10ab60fe8ac315a60e0c41442a3857a015401e82791ea50a6626989f284f306a413c41fd894a134c0fe8ad30fe2186c322839106ea199a13cc2bd00aa03cc0b980a10046148c01e8279135204e213cc2bd00aa008c13c84d302e600f44f94279857a01540b980a1007a004413c90170d7a20b2079c173057a03ca0b9c0a102e65064a138261827e1ab48f4422794de1d84535417382e60af402a80110046148c11382610532134c15683c301420a8c53242ad81422a14151c6ad123a02a40af92b08533148c29e881f104e3c143ad944d14de091c1ba889b0c3e02c2138cf2f1239098615e80551e3a089e0b982bd01420154011801106ee089c15783951fda098426981a9150a25ac1ba88fc84c30e5415782bd0046148c189853c844f028415e80550046089c269826113520f82130c2bd00aa008c11384d306ee05cc050801107c24b7c7f681c3054a06a411d838f030617741ba87490f821e0c3d191f9240223ec4e04227857a0154008838f00462754130814d035225920b9c173057a015400880a10046148c252803d0a72089c13884d305460a6451042a38a721cf415194070542213459e42a386760a8635692b1123909c60b98227057a0154008838f0046148c50e94071f51089e15782bd0142015401183771fda0b7c1ca82af062505ce05082bd00aa008c252803d0a7209c4a11940702e6089c14cc91d187e3cb40d84227867a33220b9c271057a028402a8023002214e439e8173044e1ab448e81d920121c3a138c2bd00aa0044050802304e226a40d4833d265a27544cd4271857a015401180110352089e996899b26562cc20b9c33d265a05ca0fbd145173505ce03e8b308143028415e8055007a27ec15e80550046004401e80a10d9a2502079c055007a279a050c2bd00aa008c07984d7014200440b9941506ea29b4a2682710f9a3c1425c4173857a015401186f301e705cc05082bd00aa00440118cfb15f603cc32d4173857a015401185230a7a209c3ad8011014205cca268a6f119a0ab4536417394561d2c50e40a1835205cc15e80550046028426b8afb06ee00440fb90cd0d2628a454c897304ce1e0490041f789ae4cb452f40a1857a0154011801101422bec0d4932f24021e244419328814306a415e80550046148c29e881f1e0a00444ea837702e60284866869312be099c4ba4173857a015401e80230a4605cc4f989fb13ce318c4fe4173a83205cc15e805500220e3c01184cf15062a645908a6c82e706a415e941900aa008c29d82bd00aa0044011852313aa18520acc53d104e1d6ca2689ee81e7513468b87ca81df51348e382ec81430e3c13089d5029a259202ac05501e604fc05080ef0d5a3edc48e946f02b206a407589ef13ce1b344fe89ed07023fac8ab89f882b314e402a80f301de24740b980a10056056448e8927187e1af44f7818fa2fe27f20acc05501e603bc29c891d02e600ac29180a102b105ce0b9818e81df028402a80ef13f61b340c8c3b713f903be050805501de06a44f740ef81420154077802b13de0284079813f00aa1b344fe89fb09ae1b0ca218ef917f105664f3813993fa27e463f895a81df03cc077836500aa02844f389fd12b627c422182ba81df028402a853912b20faa050c0f300aa14e40ac80a10d5a247417381d902fa03ac077817302ee009c09c80dd1f5905ce35681a9137e2d3a077c13f0d5a274407781f7224a0a641a98fec814303cc0ac813f03220e1405080eb02e6089c289845f27c9089e0758a99151a285426b83311c8102860c880a1044e0a8c5458a5f14260c9416a42278142089c0c880f3027e11cc15085130546297c50983250dce4004349907114f10a8e0c88227164a0a861b68a9908162982050c191044e0db4079815901420a6c28982a11516297c8fc87831e0a3e8c24542a181e605640c8822701420a6c1b683850a4e224477f8543028a076214dca9914c20a8c54640a186da0e142938fbd03b205140b38543096e1e0c77f8f051d8e22447d18a7902820282113c1911452196c1db8a2a82e705cc15041d9814e46d20c8c0f302b206a40c881d9055e4aec1508cfb14da28745378a6706ea415440f8f051f461c7c3908a630d26183c28e8139181d07660c88159114207620c8c0f302b206a4293813f014e03ac50e8a5305360e2c0c08a6f028a06443c18f0526c63e8c53141d981e6056409f81d9044e0ac41c283f726ba1f2c77f8543028a31d21fbc65b1452288c4ff83c51f2a4152158c22702b206a467d82b114da415453342b185620abc1cd83139ae22072158c22702b206a414dca6d14a60a8c533422781e6056409f829b070a089c15885131fd640049b18a76856312044814227870a089c2a1814511bd0a867de813f055e0e6c95d816905422bac93981810dba1abc08a809f022623b40dd802d053e)))) (q (q (ReplayFast.packedGroup 6 0xeec1fe4141801e0a2c15d81410cb507f60fe8a2286ef0dac76a4141870a4d743e58efb028245a43208e0108b20cee98f83f5038105961fa81648627015452842f7930601547898b268577149c29e88270eb6260c1df428b80921b340cc41758c1e47ea007c00f02ea29920ebc3a5062505d614584d3001e05d40eb89b88517003c02a82bb14850a0e02489ee847f403c5334175801e012411f8a6509a605d44f7423f801e01244f7800f143a2e44293853d103e3c1411340e99dfe3bec057ce5d26fd003e1e0833b001e49f40578a2101d2134c14584e481d301544c18a18815f003c93e80af01d2103411f8c4d14f908fe02a853b015217d42088f5f22aa282c19593cc847b0c7c14140e9815e0db4007927d070a149c0c1823d289a08ec3e58cc91dfe3bec26984d90a86064c033886d0e561ca407487c10c9208fa155c0ef0856300211ec38527f602bc0078543028a08f43e5881d10d62b545d385e105562aa451942aba6e2283417b8a58847b150c2938385032602bc1b6865d02063c4c2f089051df6019c0c1872b0e5216b411e87c101d2232411fc2ab0da108f611e823f0ee102be1c28527015e051460640af80aa291c78985e126e22922007c055001e286451080af10d6437c51540af9442143c02a8a191dfe3bec4c184d3131a14cc511400fa8323c4c1bb83850a4e14f400780af0f96513456a8ba720be28d45058a5717a22a0a057c3850a4e3bfc77d85430e522634258853314f9003e2938f130a7e0ddc211865d070a040c2f0890508da1fdc421885b015e1f2ca268ba7001e1e24441872b0e5216b42ab400f870a149c2a1800f032502be2938f1308461974081853f08da1fdc3bc85e106ee0db41c28eff0a86064c03380af047603a60c188c90f820aa40aa40af80ce108c32e810308da1fdc3b6836d001e03a405788c886ef0e1402a8a4725123bfc77d837709a626342998a4886770f0419d927d07860dac1ef8a1f1f8a289a1efd27d0786260c78983df1502134c6268a8887bf149ca0590ff0f96244c77f8bd526e10f0e02a8a4d148a2afc50c400f80ce11b43fb876d0ef2003a19dc3c106760f0c51084d3201e288a1e1c3c106760e1429383c328161f2c77f8efb0a8651ac395814509621af43208f1b14f90f0e1e0833b0786134c1c2852728161f2c3e68eff1df63c142a190df028a51ac39586bd0c823c6c54643c380aa291c269900f14910cee024833b2832260a1e0c3c1009227cc19e886109a615cc4fa43c1878201244e789e713f227c4230945a8783012419e89f309a6403c4fa43bf870a01549ae8a18875f01544f542bb857629921d2d1550bee1ffa0ccc04903310dde02a8a471dca286219ec049139e066219dc055148e286477289ea8627029c08b41438286061c7fe42eda7a20e6c160802c84f312c46c0404b9a0625ca024c04b033e0124444802a810314740c2853502c611cc26490250bda1c6420c84ba8097012c040827905da118c50f42ed8342012402a819f133226740b982a1133509e60d0804b0102012402a827908c62914531817314aa0a860b08881056a03dc07d81c1207d09e60cf804b12d2259c4ba8fa310d63bec869896524ee2c0c4b040818102012c50f85110342015450c8de7143902060d0804b0a460204a13827912ee516c5314279a8b629ba025c04b033e01240c28537082e15dc32884551e2213da086d0e302e6297a040c055033e148c997853f104e1d6c40e8efb0102259c15089db289a2b540b086bd04f22582040d32f28b626ca025c1a10102012c80e810d14ee289c62c8a6a821b012c040901d0342148c0cf805505da43fc0b7881d1042209c77d87730eb60a84440927701c21d0408642ed943e2914531837102e6213452a927714650206025819f00aa0684997896312e225a44b384611bcd012e0d0808100950b7e4b1896721c625ca025c523033e015429c804b0e7a0b7c1768a6b14ba2a5c0b0811f188e3632176c2ed143a31fc53742ed909a22bc76d82e7a4ee298216fc96515ce49dc4b041fda1c628a20a4cd811cd212bc72d408181020ba425286e500aa14e40d081fd0e7e052426b86c71de105260b98a6c825b01541df896281ff369c76b84af1d8902061748423009212040c280550a72068429b841703fa03fc39e837d187a3a0416f84951d42396469f8dff00821f743f08f570ed204b400481491b1a065c0be8081193a112c83f42df987a061429b8577094a04f47498ea905be2c2496d86eb0b922f3216fc1791c960b2c69f40ff830a14dc2bb80ff25c647a4354857120a10b561ef87de83fb0ba450c81fd14860e349af42b1a1c629e2156c0a91e3d0a8e5f38a2a809301240cf8a2112d60a8c0d08a65074a0e1c9ae87cb1df64ee431b42a380920a8c0d08a648547012453e819f12d6288402a8a47074a0e1c0b9935d14ae1f2c0b08efb0f5251ac31b86bd0c820c640f49277146a08ec3404049833e0a8c1568049034205844408a31143a038411d82d500560ac485289b8856314941c8850f056214f216ac3910a1e134c2f082b1a02e207435e87a911ed012615682a3007a143c0cf82b1034228c44b38a1d0ad229ac15d89b90e8e108c23180c10092314a15dc75714dd0ac615682a3033e06842878a530056241c2698988855b1494151803d070e0dac0cf83ab0f96) (ReplayFast.packedGroup 6 0x15417b85f9048d0bde19e80550546077c19c804913fa25144f289ed06b20bda19ec0550546077c09c8339001e01244fd89e50e624f6219cc049075d0c4e1b2802a85ef27d426b82ab838a0cbc6ee42a385460aac51042a385560bdc15d83130546134c0158a2b06ae437a151c3130a4e143c151853c8627015450c42f78092279c155c2f70556012402a89f328322a0c5238a8517063ce41ab8a7c85ef0aac15d800f009225ac4f982f728322a14158c3750e620ac499942f78a4e2012158c82d0d261af415842ab86720bdc18982ab21be21ac419804910c21d5a155c2f7067a0c4c287804913fa149c54c84d905562412189c04900aa0c4c1ba89eb0a4e2364527433d85ee0cf219cc2bb0056015417b804906720e941138523068d0e9601584d30a1e29444fe85e105572754155881c8673148c02a83bf044e25d217bc3bb001e468439880550bea2f142cf85970d2620b435e86ed0a1e0aec1d1804905ee0dd438f886b10e23bec400833900563c0c06d83a521ba501464489f0874b143c1ba91a10d261c7c4358efb105a1af486e895a8673143c26984711d563ba4701833909190bde1dd800f23421cc402a85f5178a165c41686bd057601244ba82f7005627f478183a50caa19da1d2c50f07490bde26982f6877f26f463189ba87770aec09c83bb077e437c11383c190d620cc01543bf8a1e04e429382bb02b2177429f8a3f103a3bfc419915d0ae90eee2938055057d04e615d80490a4a04e21d2d3471466118c6f043778ad227a2155ca3f22ba0aaa1a3c05514a2318c527433d857601242ad895a86771d5c4fe42f78bc2207c782881d1dfe143c15d804900aa14848fc82f7044e064c4ba89d522ba28fa17bca5112c622fc1ba855885cb261c4fa42bf965e258a15dc1a9001d0ad654284d315190a6614c89f485632fbc38f42ab950a298466a8a9885530e4c8e184b11e890a1e2938c7f0eba20aa0fec52503f9096e291825a8507134c26b8b9c84b7135c5ff4259a44a437a123c0ab184e1042113cbe70bc1081e34f935883fb0e1c45a40f384220bb2046c0ed01e213b40e083d308ee3d92007c00f00923d4a007c0f3001e02320e4c1692021003e0e4804901e627bc02a8a43143a0dc400780e123961e0c3c487a51e0a220c8b4864101ea28c40fe8a0719f629bc79c872121be29b43078a65074a42da0fec23b06e2071499d825b017e183c85b8a6f21be29920e4c04901e627bc50e800f14d603848e587870f5603d46b68a308283056c15a40f3809214e40d88141009203cc4f8800f01ea0aa2079c0491ea60504079419394c2437c52b41418a4e003c070838503263bfc3e58055277622aa079c00f01e6149402489e701c203d44f48141047627cc19e87e309a6190467089f481e71494024800f13ce03cc07a89e8833321f43c1881f015e14f2007c0490a72003c0d840c9854e0d1c8fc400f801e0324046c28314c6023450e805514860dc453782470c42047643580e9113502365558a66801f089c064808d001e09641438b530a4a0e1c02a82b1033204740fe8a18823b14440c1836d047651349438cc90f960aac77f8efb0366150c0c9806701ce51ac8b487c10b5a12c4323811d0d060724524419996a60ac405480550bea104496c8f5f07e60fd48aa82070332449c4ff41998a220db4a268b0319921f2c77f8efb0332150a158c0a900aa05342fa841125b23d7c1f983f522aa081c409428784b22d4c1c3805512fa02a450f8a33148a29cc11d944d145a0ac43e5879325b20a1c864864103ad0966024825905530b944f44259809227c2113c08d0192003c02a85390152045c32a8e01170e30a400b8027126a22840e3d361074a1cea0b2d42714f60edc53c40c9811a003c05483d3077247ec2088409019219b4700833a829b0efc1fe41418a3a012402a89eb13ce27a41b5823b289a1f2c3e68efb0f4a0d94a35825913ea1b0c0e181c513f645544f2408d828202340078055148628740a6837114d6071c5318a6f044e33ec30d841b18aa21ac53386411df60ee4138816508b1071e293851108c243fc6f0881d1dfe0ef49bf84b114cd053602a808d148628741b88a6b0b8e29ba0a0c283011b003c0468141038e053451d8a27289a1f2c145ceff0a863bec1de946b09622a220a6c1c702820234007852700aa053450c8a1706d621320a6d40b0f960db4293814d109a0ef451b414da8161f2c77f85431df60532111c3bd0f95071e0e3814100aa2934479827d10d22a5a0e3c27d028202340078055038e286445988691455071ea0587cb0f9a3bfc77d8f050a861d841de8199a8d612c4546414d896251aa0a0c387009201544f5836b07561f347828482811b02340a681410332071c2888a768333149c15d8511060e25f4426414d811a003c02a81410332144453b8a45143e0ddca0585410f961f3c77f8efb0f3e150c5a9814514e6053452a8b3928660cac0e2916928d6190433186bd0445071e4c183c283330aec0a0c04927da0662046c00f0206015428e81410516060c293838507760bdc51d88f3144e293411d836d26ba1f2c3e68eff0f821e942a181930552019c0738259038e071415f9433011a029c64f42f782820a2c1dd852705ee14f21ddc3850576144c1dd836b07561f2c77d916d147d0efe51b90e314790eee29380551432)) (q (ReplayFast.packedGroup 6 0x8f47e582fb01ca1e0c3c48f051106075c289894d00561d745b1894f1e8a45a41b980af0d921b2c323871f0e42004e34e80130b29075e17d932b174505be293825d02de0ff44d58c37134d05be4b4816f03ad09764b089e102de274a12dc9ef12ce0bec531423f847a00ac2f0853f1392118c5c5423d8042003a0f1ca97127a2a520efc24306f23d1c77e907c83af29dc4b88a3b05f627e20e8c55d001d06461408190838f189c1a18b510aa903260c180c8833b119c2318ac883230a9c1c5830282bf044c034414d86962462096c14d1461047e77f8efb11f2472c59f916880d701ac58f409b81ea090c8c686550321021e0688631015217d447192d880d7006404d40298352067c00780290a7201ac063819d023e149453689ef14de02a40af89470bea4b641f883f514ce4cb4529812d140e477c4a49155148600b42b380870282436208fc00f005206740d48539023e057e054865501ea3d9c08b839b1142477c0e3411f823e02a4014800f018e01ac0d481d1128e4b641f983f502be2f3c4a491551ec200b40ea814102b622b486c8c1901a231020afc029015206a4035811f03a24b641fa83f10bea251c86481d703be078c87993990c1e3e940af8a0320c6449a0f1c12d1429077e00782bd06d6418c6649127142a2834879932d09a64e645028a0b0c1e05045a641d7825a28020e8c539147a2a6439d90f32732183c33d86411b6245a208fc0a90052003c063806b033e27ec4a392d913fa047c1f883f506de27d414c83db005a05044f68f6117ae2f3c4f241b986de2a620c8c39b114245540e881d680d706a40cf86ed032214944f7839319f6133c5338833037201aa0c8c029001e06440cec50d284e18c4454419183220e140ce8029001e133c0ef91df0046221c45041df8a4e29245a98833148e2074482419d83220e1429386ed06d60cb412d91c9096e03840a293710d8106460cf8029001e06449f682f5139d05961b59148805306a40144139818e2efa04dc47b1b75021e06882270136299429e899f0f6d00a60438029033e27bc2938a6b001e33ec5378c3714c603440b28a310ade01f4441809b0f12243c11f409b89a60ee45324087801e00a4521837b033e27bc2938a6b0a720e4c67d873d010e04e453190ff103a3bec7bc827114ce026c4774139805229ac0078a4306f6067c4f7839319f614e439e819d010f290c1fe8023010e01f426784d314da30e453240298272067c4fc8029152e144c1b581df1476332487990df15020a2c3e5874a83bf0e14293836b001e03d46268a89047a29740b5832b11ad0676143800e82cb03d40ce4139801e00a409c8165284e03441dc941882cb149c1b58165109a37ba0b2c00f02ca118414d416586d64a1a09cc19f03bd00a612e8029149a04e4011808702c904e60148a970a2604e41db8a94827300a40078a4d06a2297409c825d265a2a247de89011899059654b836f0a26003c1bd85390e7a0edc6648a9509a630e4540402984ba149c014851108c243fc40f8f0518da29440b2856107f9059629390ff103e3c14636881d0a2211840078efb1dfe4f6c07081e31ef2245c320857501362eda014c029115e2942014c25d05460ff4043800f06f60e1429c873d005204fc61c816501a21edc03c860f1266285454c8331114d00a6a0c8029056a01f2151c00f05370a1c4578a7a850f03d4068819c84bb067c4fc81df915e27f20dccb53137103162f480c4830b18b42ed4139819a23c2043c4a5010d02be12880ae80470af40114011857a0042063c0c7037104b61068332823b061478b40c58ce23dd2061c51518f1000e06280030185003e057800f0092047415d813903be279c293812d1456015450c895f06e6118c29f881f1e0a3ce438f8c8d145104e602480af00aa279c29381df027228aa0efc0af023a287a09cca19186e289a096c511143d047615180af0092279c15d825d015e0a8c32d8a2b00aa28641b9804913ce04748fd40af83be04e4151805505760a1c057812d0a26149c14d8977148a2e0c1e08f388537144c4b18b8304b904b6293897312ee29e2057c2a3025a0a1c1ba851317ea21ac77d8eff057613dc3078139113602bc18942878576077c1518139050e2a64a138a7b12ea118c293853f103a0ef442e802a850f0aec09681df054604e4007805509ee29441b8897515320d941dc802b0536305426b839511fa0aac51f8267a4122852096c26703be04e429385390e6e0aec096863b050e25c44bb8a76850f186c3b08cc11dd621ac4b98efb21ba1be475a412d854604e413382bb06ea144c0ef818322b200ac5fa812d10d60e4c5c181b712e6160c143426783be0a8c09c800f153206a40ac88c704bb465c01541df801e0a8c09c825d03be468441686930d521a8c35e82b10a26099a158c73121ba3d1444180e50f9228fc4988571084a29ea0efc05505760a8c09c825d0a4e0afc1b881df0a2625dc63f8a7722b247ec015811d97ea183c08e41df80aa0aec151813904ba149c15f8a9702b24cac51f919700564cb4530918303be285212ec2bb001e04e4997897505620972133cbef04cd097615182bb1c7221ac77d897512e2186c02a896306e24cbc09c852715ce258462a90dd0c821af412e8c3712d109764ba8ce1077200ac05f90d304ba25944a1895c83bf077c89641398272) (q (ReplayFast.packedGroup 6 0x29ec4ba8931103a3bec07490d305ce27f203ec07d009202c426b8afb0a46003c01085c1153225cc086889d0a7e29e423391fb0c62078a086c81d01d204b203ec04900fa14e439d80030162135c16f8afb028e04340f1920916ca284a096c1a113f502861c686cf08ce3f3a03eca6d09ae02c2024c0290142012405885230006003c121807d072e04b4289853d103a3bec61690d3034227b2096c00f00060e5c0d0812c80fb02c4291814b0a2601f429e414b94de05cc530404980920284001800f034202c42918379048605041cd812d0a260dcc44d893d0a7a183c40e8f4704e63bec8ae805113f631dc17e864113f21c9496186bd13e2032c176412d8006090c4ba89fd185a2074498854114f64ff40ac40e380063bec61682e480fb20744138efb0eb601f413840a1a832149429e881f1e0a207477d80a10326434c05840a1a832000c00780b101c60dac1c381fd10de0cac320827b0141038ea0c85250a7a207400180e314ca45740d089f281c7000c3ab8a6f22ba068419d40a19416089c50a407d86d64cfa024c0030a7249e201ec19d1bcd008e3e587d101d2333a008c24307361eec178824307361eec79b820101fa0c5413940038162004403e814b0006028402493fd00460c1c252814b000600f45188a33025a28fc0b98463145e276c37b88810d7a17dc81680e280fb02c4011807c829700440508003004600f40a58a3f1476144c0a3414b804628c20a3c52501cf0e1c44740b180520742050c02300522582011c0110046040c1c88525000600f4057800f0aba028428982270ad202c400988d126b23f248bf87cb08c61a5434e860f0d963bec39586470c4a20fc3a188d523f62372058c0230142003c073814727fa144c058414780460284001803d0206003c2ae822714c9039e001803d0206003c2ae80a1127a29b41138a650a2615a4535837307220af4531846312623f3c40f86bd0d9e3c14529871f073a22040b0814118321a4c18b84530e220d2c1ad894912410286081800f0aba000c1c88525007a0284537836b109a004c87187cb1df61cac3208a97051a2a62071c161063102c62b48a6a8143000c01e8a6f00261f443e4893114f5008e014800f0aba000c01e80a10162008c0b982a112c902c6014800f0aba000c01e822712d502860148974804700a44b340118342000e0148003002227a2001c0110006003c01180a101624ff41c88513001e157426789fb01c60bf44f889ed08c62d0a071c9f104b6118c0bd40b18022256a050c3910a26003c2ae84cf004227ec05082fd053226244f640a18722148c289829918d627ba011c9fd00230044001865d001e157401180e307fa0e4c51f851306e602c40508f0512622fd451940e38046003c2ae80110a4e060c0018fcb05f603943c18f4501c6144c4ea84a70f5e104c97982fb01ca3d1458586bd01ce20b453140e7801e15747e58789110642fc17d8a7881c7003c9fe8a7a8047003c2ae80030a72008c1fe89af127a4cb44d680e31349008e007801100064ff401140b18a4e0662011c01100464cbc007855d071e133c996896306f602c2011c00301ce008c1b985f5001e1574996932f0a4e051c29e80e90f9621ac38f89650d260bf4955825b0db21b540b288ad12ba02ac5d24147871e003c2ae8527103a215c07487311992096a011d32f001e008c2ae40e7a65e003c2ae838f099e4cb429c89e3138a038e17e81b081430dcc2938183103a207c77d80e9036e3c14395872911361c7c36586c90c021a744204011802201f40e840118142506400189d501c650644ea8fcb0f12220c293838f0e561904008800f0aba18c454280e70cf61cc429d40e796162992071c4d303a102864b0896b0006003ca0c855d0046178405088270eb625d43a5896505fa259a022c4170a6641ec9bb83f8802308f4015932d072649f42938fcb05f600444ea8eff001e134c3e5881d173e2dec3a582fd047d008e1c784cf12e5004617d80e505063d148e186c3154d000e008800313f1004600880030d9a0dda009c36b169500464ad80038a4e000c0088023071e004c0718fcb05f63bfc3c4881d11061784996912301ce01141308a94808b3f2c77f881d0089039e02a837b16fa07dc4bc8ba081c725c4009c00300224cac008838f004601541bd8013265a4cbc26780b192ca25e44b9401380460044293914511061f242f0896a8007004c51d81d10006004c0588423218602bc233932d07260ff429381830a7e3f3c612888f1f1e207407186431dfe4dfc25987c50eaa090451f8a2f14620dcc1ca8dc080fb0ff451f82271469004e001932b0026144c54b401380063f2c3c4888322d203947a2932b0f0602c43ae807d0c8e1924057800f0aba1b24782801316de0bac5fa40139e0a0e3c21181830bba0dcc38f8d4912ae004a03ecfcb26563bfc40e800f0aba01162f08a80800725844b181d10162108c4ba89710a26089c1b9838f0a4e060c8a2864515d2158403e887d10fe220c77d81cd18aa12c425784a91e0a255c0a581470552185c30886650f861c7c07384150f421a543b4876b0ea21f6c3f78003079216e413f81ed0e92025416282c3008902c62938183047a05bc0eb83fd10c628fc2898373005614fc40e881f1e0a1c7c390869d0d2a0e4c7e78f8f01d2255c2d686010162217c61b884483af) (ReplayFast.packedGroup 6 0x2a606380a700ba340404f409982de003c04c814b0c3208f204cc1a9001e026204fc473210902660e68387047a40547e4408d818e01ae122809f1a0211ec04f809902fe04548b9812900d60d2c618827680d70d2c99c400f801e031c0358079835202a2007c0d106f604e403c8113001e10fc143863308224b447b182a30bf9003e06380d10276023408981a901e203d409c837b1dfa067c1eb83d51dde00b416e809718ea056c0078cfd07420dec90c8f151da6126a007c0c701a204ec07883d7005a0dec09c8eef035231d40ad82e100d6073403c82a30d0a0954007873b1d75044e06380d1022604ea155d25d044d04ee08b817d048a4fe4278886508023e0209cc0c7027604d41228139022d0aa61b7913485470acc950429b86f64f9c86640eb864e0cc411380eb03210a660d481cc851b025411fc7630fe608fa145d0df0339000e12d81ed07522e9c0018c4903c90a1e0688631087d0a0e38082468007000c5d4428180063a8a13fc0031f7109d600188ea84e7000c60541578006055a130c00315e5097e001939484bb000c5ad425b800648aa12ac00324f5091e00187988483000c55b423f800611aa11ec003152508ce00184da8463000c26f422d80061382113c00314b507f60018a8683ef000c4fb41ed80062b020f2c0031575078e0018ada83af000c5b441d580062d720e9c003154507460018a24839b000c534419d800629fa0ccc0031521064e001896e8323000c507417b800611a20b7c003151d05ae10e82171b7d059671b8e05041e3ab20acc93f095e08745f140d797d2319c2578c5c803f1c4439c40118022153c95c84fc802309ec008801f03ea074c13a90750b1e08ca008c54f002209a40fa822d00a302cc08793c8803f195413d40118a9e02cc13d82430736007c008827306c6014417880d705722402008c60f0c5e00bc008401f84f6153c0fa824301ea02cc00f8f351fce4f2445881d320ea163c118414785e223b414f410d8e2e1c640dd40558e760152064c003147102a6001808714d10286367838f0192064457140878006021c0d580a916da2eb41b583870a52067c56e884d01422d5c46b915d06561f2c58c935d13622d02054c0030356292c0d58087033e02a4001838706de2a1c4fb8529109a28e407a88d722ba0cac3e5816b26ba2892054c003150e27dc6348a5a810f000c0d58a93000606ac525800303562a3c00181ab028e0e1c054810d14ea056404385f7048d051e00181ab151e000c0d58a9301520e1c0d5810d028e03cc0acc003141e2ebc53f41478846029c8aa85f727bd02a600181ab151e02a408681ab028d052e0018a74828f000c1568a748143000c5b680a10f5a2e22096c11f0f9502a600181ab021a292c5438a93151e0dac28b819f02e627dc52d812d147243cc38f93990d26183c2fa80a9081e4aac47386790b8a1b541ec864d037504b6001838706d62f4467788d6821b000c0d580f31522000c5f540f38006292a074c0e903ca3a9c75686f91de503a634988191d4e3b9c37f8eae81cf000c31f87c681c7323c71f810b197903060848cec816302c4588869915e102c634b869b15ed02be3d390dc8143000c9e5407d80fa390c37f8e7680fb1bf437d8e4080ab000c5cb40498daa1a4201ec3810079010e298850a807b0dcc1d38c0909ce095201cc6210182097c7d14029870e448a011c003007100860ea8bc4801f2c4c001c003001e015401192f7001e0154058852304a20af4024838700fa144c1db836f004222dc35040218a72003c02a8003008601f439e80490a260edc12180290042008c1cf803d01620dec4b289730d9e30e446584d312d501f6007805500520084058800300860dec29c807d21a6220c3e485e10142441c39e8a8518722a62050c02902b101f600780550006090c014802100460e7c01e8a6080930124289800f00aa000c12180290042008c1cf803d0162010c5298a6b0142259a024c00f00aa000c0218a6e807b0dec3c891fd02c2311449d8c3a8047003c01480550006010c7a9400f805200f4001800f0162008c02483790342383c96789eb1182293a024c02312c600f405880af0cba290c1c38e0f14a2133c350403d804601240078003034200f42898963149a26d44f54049807a008c52688af148500f6528802380520124007802100fa000c01e80e700460dcc07483970342144c001800f048647ec1dc8bf50c6618ac06980cb10d603cc07140e98046003c07493fd06e6144c058810d02e6051c52e8513000649dc5fa8e0b13f10436058852314d6119c0ba8bc281d3003c4b393fd115e25c2011c00f0162000c9fe815900460e5c0d089fd18fa4cb453082011c121b5a011c0b10006159c537814b070e0eac011927713f9039e05884d3001e000ca0c896b01ce299464281a1150226d44f940e78006051c54085f50c62428201ec0490162148c007807d0006509c086812d007a0de496781a1203a14fc40e80e913e230dc4fc403d825a0dcca13803d0bea003c00180b125ee4284307872110d621d407487c9113a27c201ec0b1025a509c291901d0a7e207477d80e9007a434c291827101ce297201ec00324ee00f44f7412d8162148c007800312d230dc4b8812d12ce0de4967412d8162148c61b89710bea000c1c3817312ca48244ae90a106561592086c0b10006))))) (q (q (q (ReplayFast.packedGroup 6 0x1e540a18ad10416409a0f6cc15236a46fa0f5c679238a05ba022c44d008904c62a880590b42100406083fb041a13d40988c91192a1c040f183e3090208b43fc883d0bb2197433186651932325c301826d0c71078e211843903c6325a098c55100b244cc04b840101820fec10684f5026239ac678870100be05e469a907f0eca0c6c406883d013608c42ec84810912129486c91bf1ce210dc219865f089a20c2098c55100b2168420080c107f6083427a810919ea05e43808cdd006607941f18481045a202c40887f90eea1da441e80930bb200243328131185633da0f2c423087233dc0f1c6650bb220e43f9817a818338fc0608c8e83bf124483941d5824e41ca0cdce43033638fa0e8c42714ed066e3318e4482db000c0c941579322265c4c78b7313290486351804881fb0ec41d9836681cf3c049bf40a189e2322a02ec8bd0c2501561c380e6808b19e40b74021808a00840d081a901420e5c0fb824300ba08341138379265a14b40798c7d00560c841538b5f153614cc18040458042090c0d081a9072a064c1bc81f718fa0804022805509ba1a3409040558402090c1ca837900aa077c06580fc808b06840108243072a02840fb8c2d10d631f40ff820102de03cc11e90df06e6458c0ce814b0282077c06984fd1d2100860d081f702da008439881a100ba02840d481930726055c06480e515c2440c3c187890c823c1444180f3033208f419791231e723044015850d008905b60d4819302de4cac064405d83220174064819b004206a40c983b1034207dc99580e502de3d1488187310c621af40b686410332080c62886c3056e45ac015419b80ba00840d48193034202840abc1f701924cac570816f0f061cc478280f30332055c11e405d8486066c66d92b903ea017427e419b834200840d480a1076207440cd81f7048603cc11e822718fa4cb461681f9005621ac44c833f0515066e12181990e6205bc0fb80f3047a052c616886b2529055e80a8f38814306a4007402183ae055c0eb8379261608f40d08103004607440fb822701e606641b992cf1eda03241a9835515c202843c181fd0f623c14010819d03360752010c0f306e6120434f87230c1e43f40e182cf064206442fb802083af06a40c941d58e264eb42fb892083a7089c0e881930046074c11e81e30d32075445d852901be075a0f1c6ed03a608f400d81cd1176138c37341d3834207463768193004607dc11380f302da0e4c58b82a7064643747a281cd10fe03943da80c905fe0e5c11c81e906e231f4061419b925640ea0c6c0f306d607320b6c2270d8a06620b1c4af1af503ee69c86651a7502c605880fb163904ee2af88d282573cf46e640af954a2c340578b1a823b3a0c3308e8481f702c4587869f15e9010e28d84170085039e1b68e4881bf068c06f80fb0342067c09d816d003604740b18535032609cc0bf818d01cd037e0d0819f027605b400d913d1102037c1bf812b01e603240cc822706d60a22095c1a1039903ee07d812a831b409488b84a11e1e114439d86748257058c0c040fb8336068409d816d227a03ec0e680f30192089c1c4819881f706840e681a1027605b40cf801b01ee03ec0e0812b01c244f40b180f3019206640ce8b2906d61a6c3e587cd0f521ec41a082d082db067c007411d8276058c92383f11f8e1334278850308f204744408f331cd9039e39d80e6827706840d1813b20260a0209dc1a30273067c0c940c5a33a1c44062870e82530e0c11d8cc70455049625684af1b69047e713821302c904560d5897082270e1c8c040eb8d5a3c22068ce8f27a63a2a061c0c313ce068c0e840cd855e05b489f40c3916607440d68a1d019a28ac06880c30c26287a061c1d1035a28740618a2913fe24441e240d18a5a030c51481d1035a287451588bb1436501c0668a170726230c46b832d143103360e881ad143a03ac4af88bd1455030e0e880c30e6628741c2872f144e501c515892d0756244450f40c383a2030c51480cd143a0e140688a2720d628ac28693e503a21a4c2d840d1819a28740e88385145624b406840eb83560742061c1d112aa033450e83851442030c51540d1a28e287a066c1ad03a1031e0b48652815347ec1cc409f8a3637b204dc701045900ee01d842d01330d841a7802f0c1e474a046c18709fe14140c4802d1a0201fc264406b84860e6c8c5405586f24b0200dc1cd001e03cc1968198801f008c0c940038352073400d8003033e003c1c3823d033207dc80a836f0a5a22ec1138055019203ac46b40558a5a22ec113836f21e60a6c87d819c8037000c0cf800f05320e1c11e814b03ee4054656816f01361df406481910e961f2c08f92ed0555000e0d481cd047a031c0d4808700d6000c02a81a9010e000c1b7800f202a067c063809f028a05a4680825b04ba03341d481170f961f340708eff1e0a063497581e50d32078a001c36f0352021c2998099033e031c04d83870842000c2398bfb011a049404f80a9028a340413080cd0752045c3e580e11dfe063412081ed03d6074a001c0990352021c007851f0036044c0cf838706de031c45683150bd219e432080d10d7a1c1436d8727110a1d6c00191bb04c202342f840d18bd2463c38882450b3a251a00dc533018e1c5c369847926d2463c6908245037a006c0684113a1160262068d073022d) (ReplayFast.packedGroup 6 0x2e0258f61004e002c02c91330b9a021427a85a1032614c403391c507c602a422d85010c0a06ec15b841f005a02f47fa830d119e09940f340bd856e168402c83e30d22161c5f081e721060c2c13240a98cf202e44b84067809602a492585cd0b4202a40dd80670016064c29880591fe2025c89985490096009c2a8808509ea070c39a866f0c3a111c84c80430ad6162c05f847d01d23a444d689cd01de2682054c0670016064c29885a100b23fc48998027080215b430191a7281a02a2033c00b032614c42d080591fe2025c899804b1ec2009c2a885cd010a13d41f180c10c1618248d3849508ee00b405e80670d12036a033d26100cd03060dd84752111012e013800b012e016489985a10802012c06083e301b2180c06e81931fe214c458a40dd8b42045c136863c81b3168402c80970016009c02580c10aa2100406c8117182a09b41f88401022e067c1f181f501ba46d206cc0970b42016400580270096030427a81930a6203b413680d881db009c929800b032614c42d080591fe2025c8998027009603041f185cd0802021427a802d08ee142c30281bb254a25b4076834915a223d40e0849f0c9e0b7a076cf67053e3d7c1a688f4818344cc20080850872045c4338193005a14c4603847d11fe4712025c0970b42016427a800b0096100406081e701ea3fc429880ed030203dc223814281ef44cc20081810a62111c24b40ed812e168402c84f52266154400581f5009603040f380f51fe2068c04280ec81eb002c0b640c1812e168402c91330802154400584f5004e07d40258295052202148ee8623030203d40cf811707e2037421b80c081eb44cc04281931fe2068c076c3f101831134223928d02ed02d623e8570809719e405c811502dd011605c81ea804f009c2d08059012e44cc005829700960a3c02290d91faa173405a81ba8173197c100811c816b13f407a847d0086064a025c027008a436404b80592266100421a9073281a13f2013c3f1008a025c02c84f52266154400590d900960304200808520e6009c07681230059009e04b8059226613d42a8800b008a43640609073089e114405a860f01c202140e181930a92057401380b901ee1d6423f86870d1e1c4407480fd130a26b44e69103180219144d0885112e105765e98192816b025c2d0805909ea44cc2a8800b008a436406085cd010a41cc84c80b3022200b405a8ffa826f34648888441099610640ae40c188460834200851b086a1144060404b808a4364211800b012e01648998551041a100427a804b024e11440ea8043086a030633c816f0cbe0a34098404b80b244cc0228f6100360c147fa90d90016025c04284f5038600b405980b9185e012c7af858905b21c4407480c12136183c8a989a1135a30044e640e3897a130c60340c18a360662025c0b304ca426c28d80ed0325011604b80592266012c0ef84010302025c02c91330096002c04284f5032e01148398473091e11dc0bb83110e22019e0748972808b0164042804501ea3d82025c00b0a32064c07a8059001614640c980851ec201160a08b048017025c02c91330b42100408180450bfe002c1f1804b0182019c22e90728183012c0428059001616841f18097226617342008103008a17fc0608f610282308c23a8491037611440c0923d04d630ba060d133052e1ba40338181026e13f2033c19720e6146401081b08097002c2d0805907c6025c89984010aa2011407185ff0206083427a8f5f236a008c7f885310a9206b40258297285e04fc374849e8097065c67582bd0902025c7b08ff505d230bc3bb82d90e7203a432e804b066a1ef47ce87f9107608b42ec8cd680370a4c1858f608017025c02c913300363d7c01180430802503402c8401008a17fc042802d01ee025c2d080592266100402285ff010a00b405c8d1900363d7c0118ff10a620af41e984230aa2038c081820d09ea019c0bc83ed05ae188c1498f6105d23414952845101d200ac19a87b90f7a3e743f9831b1076030435a800b0263324464a8663193103060bd85d91cd236942588edc80cf140415e80e3012e060425e875908fe05dc41880e90ada0ba419a90430f723e7432e87f3107605ec2ec8e6a8037025c02c91330b421734200804501c617fc08184f5018202e405d806709e213e468c86310c563d8c135858b0d0e1a3c1b3871115a2006c00f80a0818344cc2e684010bfe021401680b500cf17fc2288851089e010c603816f0402197c35a810b1929011608180592266173404285a1012e0114059802d00ce10dc9149073016b11f4228834480cf040c7f340458206025c02c91330aa208342d0840109ea0fec060813103fe1c04022806703c602d41f14067808a04c4081809700b244cc200806707a602d60c09409016e125a033c09700b244cc67881311b02019c2008c91008a154406083fb09ea07fc380820d21b2412c05a85d9107620f4406831b046241fc25284b11a6a458473940b580b21544200813103da13d40ff865d040210ec0f291dd004613d40819133012e035405a8181035a0b5c16d8623052a007c8238f6083cb016404b85a1080204c40fc404580b2100427a81ff026207b42988045089a08020f1c1e302120792100c65f0cc6199474641ff99ea32540848e6a83f343642198437020602140f38e9104d2098c2e680850302)) (q (ReplayFast.packedGroup 6 0x320c6e1801b1b9a08846e580091abe01846ea90b505e608c440488110ef21da40aa80050125006e6e18069190600246af80611b96006c6ea90b504ea0bcc6e3823107fe20244088dc51b921e5c3bc8769006e16d44118155011e36dc68a8119021604240428cb919ce013c451401b80d2320c6e1801d042a36dc10685bd1b9600240a8801b07fe2d7c8648dc51b920c3401b81a71ba616443428df1028e1ac424081d9084610a465c8bed030100760348c830012357c0308dcb0112371c1ff8dc5006e069c0498dd30eca20340f5401b9b9601a464180091abe01846e384af03a900260348c8302be01a464181e11b8a372401b8009197210a4085801b047e023a00dcbf303c608340348c8300be339c0718dcd0b7e018c6db922717e2020c8e0828f185e0da40f08dc51b92002465c810b0852277c0cb81931f06064c4c08169035a25b496489c68013078c1068dcb00d2320c0f08dc501c637346e48083006e079c0de822d101620247a8877510860f3c1e5854d0a9616146e78009020604242328ce7032e39bc228827d0c963742004c5bf010601a464180371b962fcc5f8808f0012017c0318ce71b6e006c00e9227238234540888305051e41b40c98367057a06b4137837c837b06f46e541e79b9607840f38dc483c7372c0f08dc503c6079e3b2880d037a08b20f1cdcb00d2320c0f08dc5010637240f18cb9006e0254081810919ce065c228801d1cde374468a827d090e08b440588091ea2210c85683cb0a9a152c232864a83c710a4085828c83c3038c6e6806919060ffc0afc0891b8d038e0348c830932038c41e81e103cd038e0f181ed00d2057c1e985cf17e62fc42eb85d90afa15ec6e98dcf081e038c21884351b9220c4226812a83db01a42e785ab0b4e36dc6ea82371ee507860348c83006607820f3c7fd0636057c21180691906173c049805f19ce079c0328dc683cf11440f3415f80d2173c0af841083c7173c034841082bf01a464185cf02be2f8468a8dc903da36dc893844503c60c6c2bd883d1b9e176432e9077025507b60348c8302be37242ce85cf1b8608dc1108f731baa169c0f685d70bb215ec32e812b20ee373a0f6c069190608846e58dc9107620f4406831b01360254240810b07c6014c65c415f80d2320c2e78dd30afa057c6e380831b8608dc11081e31b6e092c18887111425078e0348c830b56078c2eb415f80d20224641406980d210046e384051b9a16a40128dcb1b861c040af41298cca09fa034cdcb00d204a420181ec825301a46e384070252372c2d785b71ba236dc1148dc30dfe374c8108dd6837b121c0f041299b8e04a43f4880d1b8a00946e581bd090e08ca034cdc5004a372c0f98dc700d2057e094815f0fd104a601283e680d337140f984071b8e16dc6db822902fa04a49b8806883e7100c6e68dcb02fe34541418dc282bf20341184025894a057c01241d9845a3d0c1e5412d8dda04b2012cdc3094a01a46e48dcb03b2371c201840108a237346e28dd102561c042bf85a5004a174c65c883901661fcc0bd8423279107660ec8dca825b372c09681ed88de37320f3cdc9025605ea096cdcb025a100c6e381d9895e05f46af412d9b9604b40d7c1af1ba904b66e581d9094a370c37f812c83b3372c6e6846f1b9a320c6e182370442284a0dec17f1a2905762378dca825b424c6e940899b9606f4044820d025a0572099c5a90df60762044cdcb0112357c257815c811305e40328dcb1a2a00cc0498765101a02246e98489026502260de808907ca103c032875f1f76079c1f441eb8462079e252909283cb02845dc41e3907a0c6c22281e182f234520aec1bd02ba3714032808903c2370a0efc70103bd07866eb83e51b96103c2c9870907d21fa4406823104661bfc2408f551ba5077e2d481d9846237ac1f741d5846220247dd83e8837b372c6ea8275035f1be46e141a7890a41040b6cf43045905761f28089078e1022099c22d0dfe370a096c4af1abe3dcc5c041298b5e16dc6e881f11b6d049638a8713023a19f206ec61b070e08ec094825701ba21f42759144824704b4a26412186ea030a08ec68518e504563498f090161043e0c48187121903f64b3880312e903de4968a1481eb12c46594067998632c42578cbe804f019c01340ef821e2f6a076c4bf0d1503a615e81e081bb0dd412940db821a225a06cc09d242903066798aff19bd02fe8ad8236817b14540ce40b7828a069a054c6d31d7d025e0f984af095a362a033c1251b5612d4773404b8b7a04ca022cd7f03e612c473240279b3e3b242588ed0801701642d080850802009c0258f610016045c02283e300ce05040de406780963d847af82af0b42016402283e300ce009c04b91330802002c08b8551010a13d40a081d9035600b41858ff5049a0d9c3bb881b01d20662022c09700b244cc01384010016045c04284f5111610e4022940d089a412a033c09700b244cc01385a10b9a1004005811700963d8404284f50376019c054888b086e11f4285844d08720112054c0590b420f8c0548f5f1e56161a054c5a100b20f8c23a809704c61a241348691185e2f8463a40678b9a16840dd80592266009c200800b022e012c7b0808509ea140427984fb086602dc1f1802d0242111c0338679017205bc2a481af0b65019e2d0805907c6305405e8ff52175) (q (ReplayFast.packedGroup 6 0x175a079cbd917823dcc0ac40eb87e2101a074caa108ca2a92073c58f0bc9037e835800281bb3e0c00140d58486447c79440bb8012227c107821b190d02ce05d80b31eb9033e2cc9074819311ec5dc40c582d219c480840bf8bd619cc338815301b5015602a816b02c902f60c48187005902de0d58002816b12247a540a79d36101474b40978a3203ac898902881131b0c4ca408798660492040c4411a3210fc8ce84190b462ee203cc58103950196268841080c314a41c38ef680ab047c6f1404589261e3201ecbb3183e042c5de4039812e0112011cf850ba5008628d909a803b200c5424013898e1c24207400f8db605a44ec40038026003c00180c28027064c01180f3004208f40c681cd001e030c140801d002607dc97b80c916961f3478290df0542067200ec02103260a0411e8023031a03cc0e68227003a074c5d381fd03321f2c06f8eff03ee2b84032829d0191004e010908c801f004c079800f004208f40e69455007200f43e64039802603cc01c8227033e07dc010823d055e0734a2a87cb1dfe3bec8ae8d7111f2472c8b480c90616038432089cb0246380406793f903f500f69ee814a802700f4009816f057a00e4113825100420734043816900aa0cb4195819903221b6c2fb80a7168a02fa02ac021039a0af401e8087047a0e1c1b683a900aa1f340a58f0521be046201ec021036200f4009816f047a00840e68039044e01840fe917f0d7a01e434992aa80f300840e68193047a51543e68f0521be0674412814b04a23efc30784f680c300840e68d5b033a02f4103403d804207340cc90e303fa037c01e401380421974009806104e6064a030c013033200840e6819f047a3bb40fb403d804206c2009c03d0326004c0a28039044e058401081cd03ee039ca05403d8042073432e8039044e08f430d803d0db61cf406e80c916c203a40c8403d857a01e2009c03d0042073406f903903fa032400987cb1df64be201ec0211f0d00e611e8021039a00e40cc8327007a07dc1c0836d24a24f843e587cd033a3bfc78291f91f4607f48ac814a807302d405e8021039a020401e81f706da02247c6825f0072064c030816f244a1c7c34980b7064a06442fb80a7179e4554207800b082102de2968381096e044c67181450d7a0be43e59391018902d60448021039a020401e81f70e1a1d4c0a5408981e600840e68081007a07dc1b682e9174e088c0324081807a07dc99681fc807b04e401cc021039a008c0798ba70f9a0c7c01e82a700c205bc1c08c05033a00e412f81f726b631a4064829d03f900e601180f30042073418f8381180a067401c814b007a03cc044808103f900f601081cd007a0662044c02102e6073201ec6990079018601081cd00c20c7c079800f00420734030831f01e60c940c88381033e07dc04480bd1fd5022605380b72369018601081cd06da186c1c082a9017a405449180b48043075c010810300c2022406180d5004603cc1b881a103ee045c1cb8061044e05bc11e861b15664cb443581fd1f461c8c0a58119a2b2067206ac02301a9045e08b81a103ed045e03082270192008c07982a7047a0dcc01080c304761dfa05ad15903f901860d480b5041a068411e811700c2032208bc1a1001e03cc08b816f0042030c30d81f704be0e3c11d8d4b10fa45b205ac23d0042030c0c881a9001e03cc0e280b502323d7c87587f50d3e12840ce4117835200840c981f7023a03240728116823b04740cc800f01e61a640fb91830186003c0798191038a046208bc0c3019208ec08b81fd03ee0e4c296825f023a06641ca81210256052c8ac819d21f621ac77f8efb0f521f040ca90dd050a0a9418e412b819245d40eb4117823a06640fb83930352003c079823d06e61a645c19123202a02f443e8f05022d04761ca82fd0e62317c06a41198012320482b87f522fa326c1108e86822f05d438e41118692416a07fcd8d095e399a071c5990c69035639885f501aa4684416867d1866061408e40d58bea1cc48d0867f186604946018ca2816b0714004409b892a445204ac0ff15be12c42568d9a812713f402180b51249023e21c8673082102260e9819880cb067412c822680c306448c181f6806f14c435d90a91fa500c6124824301a900760798173044d006e3ce8810801300246e180691906018c6db80651b8e17340308d5f000a1bb46e586ff0df2374c79d8dd4801300146e581af00d2320c0af800900363734002812d00d2320c6e583ff1b8a00dc26080931ba61d94406823309021422004c01b1b9a16f400280691906372c1068dc30dfe08546e98dd71b6e16443428df10ce606ec0048f892191006e0ae8004801301a40af8c82800b01a464180091abe370c00d8237000a0ba41778db716be057a002c0691906370c00d8dcd044200246af8061000a024c0048d5f003637346e1875f0f2e1f646db80691906372c3b2880d046212bc6e3823721922d7c04d848104420c6c41e85d9003a372420886650256373c22886570b3246fc08b82110bfe2652002c0691906370c00d8dcd0442372c0048d5f00c2001401880371972371402f8dc90112026c24091bf1b9e19942ec8835107620f43bc8f9d0636053c19b8335012a0dac08492c88113018402f84ab0442202440887790ed21efc0a78095066e0cd40848af880bf4184118401d80d2) (ReplayFast.packedGroup 6 0x4ac2fa80f90bf2000405b83ff07c6436404d801500a6015c923863f02d2092c05d811501662572036c0012549017e330872a80b706140c680e10c82440c4fc405588ea1a140ca4023883a06ea010c14708a9006e0a580a908323b02003c047023206146f680731cde163c01d8092800305fc0be80ab017e10040cf808b019211e400d8055000224340a78007004237d471585e71a9a13bc01f82e902e2128c88a8eca804302ac05f817d0802067c064890d029e001c00080550036022c23c840502fe129401084ef05d205c488a82e3004637dc68d8df90e0202d2011c0231a9e3b3c163808080471c04006821d1aa20b2457a40219c5a349c6dc87011f5e3e2c1184007a0b243640658020800312940bf817d017e02ac2008405003601540008023000e022c23c84cd0256053c0ce805b1c6635d47188e2f0af601bc2d4866500da0fbc3f5883d0ba60ca42ea405b80be35dc02d854b0aa616bc71a8f331ff21bb471b82310596122442a405b80da429c3f4880d04620ca402d405f8e0216a411888090ff23eec41e83ef00de35cc6b08d78804734a46858d2b00de077a003c00100aa006c0be80ab017e1004045847909e2067c20280c9099a05fc25282e90dc2028c36f890d029e02b40118e070d6e01c40038d2b1a2634b410e80b08047168482c90d9019604da003c0a305d2381c35b80070b5200340368d5c800301540be80ab017e100404584790a0a133435e819f080a0324026817f024a12945a4807709de00b41748171029e02b488a82e300e2017c38085a9046220247dd83ef000201bc053800d1b9235a46b386650afa008a053cd090946344202fc4a5000e356468f86ff05923ed455e4007800e3594702806f02361bfc02f4007858e001c6d980818dfe12245b3407180e236ac6aa8dfb000f01bc08d800680e301c468e8d57043a0b2437a40718b5201b46b18daf007e128a036c06f01d5015600d80bf02fa02ac200840502fe129402a8e211a86364474c8ea509de046c03785a905d2031202ac17d015602fc20080c9121a02b400d808b0a0a101426683c702fe129402a80a71c4635146c98b4909de046c0378ddf05d2001e82781b3007e001a02ac17d015602fc200801b011611e428284cd033e05fc02a8e1d1a822d242778ddb02e244541718e9d0df612241668b6680ab05f405580bf0802053c00d808b08f2067c0bf84a50b52015427782e902e201b468381db0af201c46cb8d47214e01bc85740718b5204cc0378d8f1b2a343c332802280db12941ea86b11af6391c037813280ab12946b78e1f1c4a01bc33281331c4e341c211827e803701b400d85b700e205540da817d015602fc200808b09e2067c20280c9099a05fc252890d07de053c3f287e9101a08cc02a80811b25015625285b700e20fbc3f4880d04621fac41e81e9080a04cc0818d0703b643647598e9f00aa15e40b041038dda01c421183d51eaa3acc0948e9e810302b42028d45023612243a28ead007e341c04081991bbd01b600d85b700e205540be80bf080a05fc25283ef0fd2402c40682310e0201b4177904f1a7101b62028d84803705ac0aa80bf02fa02ac2008405019205fc252890d029e006c6cf8da10e0216ac10b857b020608c200dc0ad036a022c278819f080a129403682ef0036353c08d904f00be1dec37f87451d9e00fc68380811bee0666065905880371c043ec801b046105ae05f84011c79008e24486fb004608ca0aac0bf080205f40bf81551d32129420085e71b3a2ec46a64155817e05f425280710b6e10140aa8d911b56085c1f7814f1b461fac6d6883d0af6058633285d482ab02fc20285b700e205fc2528e4107de0bbc0f487e90fda402c3ce8155210e046c0d240eb8236031680f83ee817f0fc4075817d0192243404585050a0213c4266812b029616f40918709017e1ce204dc16126e605840628fbd01f2052c04d81990b7a236c102816b0dc5066604d814b098e1ce4050416b8156059c0b584088137058406280f91f7a053c0a585df0dc604340be8167081205ac263905d0a0a028423c809b0ce206ec4e8860c82d7052c25f850905c643640d88f9882c303140a58179099a16f437140c582d20674062873881f303e42398161033206bc1ff816b033e16f40b4930c835f11cc1f881ae837b501c99f41b18232062479341af811605f4207414f824a053c67f89fc829f33fc0a781250c1e0e1c7e485170a2a27cc8ac89f0835b05943e541ab8a2e256c70b89668353262c54e8af715da017457741a3846a002c11b40f781ee28220d0ce691a6a073c6c040b3999639c40858c9a800702cc00140c98192000a04bc09700050206040800280430084001409f813e000a0cfcca1000506760f28002833337cc0014037806e000a049c0930005045608a8002832f37f4001419596b2000a050c0a10005064e7e980028087010c00141918b62000a0c6c92500050616424800282eb255400141739212000a0b7d00d000505ae785800282cb3dac00141619e12000a0afd035000505768e2800282b33f940014153a28e000a0a8cff10005053e40a8002829714bc00141478a62000a09cc519000504b63978002825706b400141258346000a091c5490005047e2a38002823b151400141198a36000a08bc003082e14c428d82d482271b0c03041039f0a)))) (q (q (ReplayFast.packedGroup 6 0x10664385ab14ee173c5f08057193615f42e9883710761e3c406822d090243641f18009224e166458d8c970c421a7c03c402f802a000c00285cf0822002c0048c8f043a2842010c5cf0006001401083d707aa00bc0488119016e051c0a9841707e20fd41f9891f00760434021803f0e2220c43528045030100fe38280a3283900be001802107aa0f5c2e78091023200140178b5f028e44cc1e6803f082e0192017c09102a600bc01f871106321ae404187170fae01ba01fc0b702321724108810d0832051c1fa8143007606040768042804b16ac03187670bad00862e78410800b000c2e7840e800702dc01280ab021e000c002840102fa00040158039004239dc7208e13043a2d24034402182fa05fc05580b7004a000c0028401000200ac6868039002a00fc4b88125014a0274087804101e601341748051004201a2028c00d02c61bba026c041015602dc000802b00060094002840102fa00e40798015007e25c409280a5013a043c03a81010043418c82c8021002a016a010c5a102a20dec05b90d9006e233c038841f1fc21d3c0978020808302ac05b802500060014200817d000201040154003824a01340528002809b0054508803f880201340128051021e00fa028c139023e3e4c068403f804a00fc0be80b7000200ac01c801500aa39dc74086650cc6047473c80511cf50156012803f02fa02dc000802b007205fc07f811d008219943318067095e36246c385c30b32180c0dd80db00aa10c40ed4067802a398473180518b32180c2e180db0862038a001c025000a0004012817f0006390471d8e431a5e01fc2bf909f0df63a247a88e471c9620dc6ec819b0baa16947224003800604ac05a80ac8007000c0348031813e254c06e400382fe02740188119263e128445c847509f240f401685970006093c828403182fa00c40288319045e2812028c1c302fe054c033809e8063070c08c8025080e043c000817d016e05fc5af81472192048c04f80dd082e0e6c018805100cf1f5469e82e3140501460a6831705821eec1af8b84807f00940bf803f010d010672f84af1b0900fe05b840102fa00040a4802a804b02dc03e8403004a05f40a4402582fa10140128051014a02ac2528403007200fc2f7813a807f02bc0208487029200e42de80b7002a012c2fe86ed007e076401b842900cd00fe24384230232057c0ac84fb087a254c004803f03b102be72684af1af9014620280b700a201f6000802a80a3100c05280ab1ca2390405b801500fa00dc661842900a101f620180ab1ca2390400a842300a305f46c18039023637c41e88e7c804b02dc201817f000200ac0be8d0c800b00541068411080e043c04e80a502fe021c01280511a5e34c469c8701042e08740028d250b9a312c2cd809f1a7603ec0e84025816e00040158015041a39047288e771c2608742e680251896166c04f8e79084e199453b4051882205fc0438001016e01f471d8e4300fe427c2e886fb1d121f6c7238e4b0fe6051c6ec817b08462c1c9e480511edd01f61068411013a05fc04384070002029408780af1ca6010424380b30dda3a2403e85c920d23a1a059c1d9045a109c214880b1d0633147a88953079e163400440af841a05fc00a8283042e087460b8e0d1b8a2d7c86485cd189608942cd84a11cae027c72a848905961994526842f13ad021e7348e4f1cd638fc1418d3480ff38ec72182471a5d01d697f8b5f0b9600e2017d2a5023e04740928411081e00bc03a859d093901d600a8b5f08a201d42e2812b016e418c1f1909908660264963807f0b16007a03fc12b002a15b4375801e80eb16648df807510f2044406a402f816e00ac2089063081e2d7c057802f016e04044ae402f8c1e00bc208859907c610c496391bf20c6103c5af8015007a17fc05981010012021c0a1807f14221ad4098810b0342049c0bb40af802a02e45268101112a02ba064c083024a05da062c12b002a29ac54b89f911e60172060ca6313e20ed49a1933e817f03f44ad40b5940e02c64f2838501ed02b600a8a10814f1ae409a81dd08fe06c2051d1610085022e0a3850a811303c40c94087980e0f8a038c5ff080205240338107018101ae035807112523342038c4ad01e901ae65b8cd9095e334a00ac015025a064403585971f4901ae00a812d0bea021a00ac125025602244f7808b025602240518a6314de0e4c00a86c3025601c44468f45265a030c07080e514a601ac51840a381160224092812b002a01c40a389ef0d863d1407080e526ea28c2045c089025629b2044c01500e2022404580290d864464996888522fe03943ad8a3f14c20f14133408b837202241c2801500e2060c1d587cb036e2a6402e816514f1022600a812511d2044c4fd4015802a01de05b802a80e302dc03b85f9015610440d1807080ef25d40408077011602248bf408b81020dbc0518077810201dc4b48517011501de095896712ea01dc4ae80a7025a2b644b585150115029e1b780a38e5a25ca045cbdf032101de092895b010201dc1e9896312ba022c19587ad025a25940e3815e811704ac16f40818256259a03bc12b12ce04640958173136e055c03b8973070e14a4361870309aa25aa03bc3311ad501c605590b080df1a1c02140379fce00da036c039005500560a5806d002a05643388ce0802b0004965806d0bd6) (ReplayFast.packedGroup 6 0x1f2c1d5836b06de2942006c3d7014a3402001c00f023e011c00280030822103c020800d081e068c208400d80de060492392a500ee00fc048800d0e2e008400f86a5082e025a010c6bd0daa063c996802100c100fe1d18be1008a1c42006c09107aa0fd41f98417001a06ec04b8087014e476401f40418006104420781a3008100fe01f8710808b1af40604011a59227c2007c00f002201140018410808b011c002800f0022037c05080451d7a013403b80012595013676c800316aa32ac38381a71dc1011608c806f070e0ed47e383ab00ee1f2c77d89f10a564b240708b870c821caa019c0451489004606f80110bde491c0a8401181be04640ba924713ba1c52007c0df023202840ba8047000a05f400890d90066003c02685fb011e4aa4058404d81be04640ba8e29098a1c4a019c14500ee037c0198e748023011c1d1817d02f2051406f850d02ea001420885cf259601dc0198ed91956354c75e8011034e121c30789f30cd6447402688528067143408c806f070e0ed41d587cb1dfe3bec02c8fc90a52017a008ced91956354c75e8edf0066121c0b68010809b013402b40a7828e029a036c0b700d902960a381b0814702dc0d4409d816e1bc201ec03d00ad004e0a38012813707fc02b4099816e026204bc1470285024e26e8056802b0054472408f828e30d2046c1470929022605b9420810f051c48f4085828e162a040c14726d101fe05b874e80fb17fc02b403b816e00ea03dc01503dd01e600a903080eb02dc855407381ca015a038c10700ad01be232805680d3051c22d4065802a2972031c0151499016e00a8a6a8097005451d402b802a1ce2008c585079d00160238065002a00ac008804b14ee0014056404b818a015a015c06700de015c00a80628023019c008802b070a05943e5935d018500ae05b801500ce2eac52e932d0095004600a806714ee01a40378015016e051c1b7801114ba016c9968145005645c40548001029e17c449b406f802a2a5a034c057002a030c4128a9680cf00544fc4065802a2a52023c12b002a29ac0958a6d13de29bc0238a6300ae02dc0a38119265628c40b28005082e21ac5038cff00564cb452992b921ae2eac1ae835f00aa030c090861b0e3a1a4c09e84fd022e1f7c25085f32755011e05b8047009733fc015404780ae29bc1c986190a2e1194025888510ee214c86e871b008e19aa031c8bd1475017600a89f917ba27f202dc76f26fd01669bf8aca808f1af42e79320806f02dc023803680af04ac05b8967024a005405b897100ae25a41d180be804f032c7b180270059015e0928057016e256a02bc05902ca1f2c02b4059816e020202bc0b71f6101560a3835f10e5007e095801e80a7024c0c240518256026a013c187004d007e00a801e809b1e2c00a875b152e29bc99f81bd26fe4cac2ba836906d6051451f839b14a2431461d835115620332025c18b018a1d6c7bb852d002a119430c910b1462012c1b98121148606fc1a8842f0e723192025c4650c3214b43348641221628c48b1886b1df642fc86e827114da1af44a180091e0d011605b89f114c60ed44b4942d0f9a3c143e58efb1dfe0e1453d814721be29c406088bd26fe14b48e5872b077a1af40228a33028a0384320802b18d2295422d8141183a107ca048a09121a0cac0824045816e051435e84b1273a00aa01ac47b08f2063420b814708ae046420784090b76164c01a81bb212a1102003c0b7000e0372020c0091cd500d602988a2805f04e481440278e2e11f402140259952329c2568ca480430dbc530400b9cd209e47394005804200141ff840100163852010c00b041a00c4080820d00620014005840301750016010818d030a054c08c820d004a42646f280dd000a103c2dd83d7021a024c40b400582a602dc08c820d0042009484c814f005603746f2818d030a002c20b840502fa00bc0978005004d00be5e080d6804b049405b818d030a009420480ef279e001c2dd8898804b049405b818d030a014c99b8025081e01cc1ea8e6f0cb222640494025816e061499b8053024a00540c681470b2616ec025810d153e010c0499031241e406c23f4021830a054c20b8119041a06240c38bcb0c1e426404f8053005a022403d8073002a0234207802b0b26012c01c400d87aa0432005c20d001a002c1ff820d001600840068b5f21920e6c04281470232027c7c0858f01ce24e40218123011e012c8f5814f05821c2c0128935027a034c6de402592a211445fe402188060032005c20d0016000c417400b801a002c018400d830a07c40c640098dda173c05b8003000a00840178411001a011400491270b0200d44ae802500810116831805920b2168486c8de906f6054409f816f1f6611dc89f80c90301003602280030b9e104405b802f00420014095801516be002c17481250012087c01a800d0cc6199402689690356265a026c109220603a2006c6ed1cd238fc868800d1ce22f8469a40458006173c20880b7005e0084002812b002a25c453b80450082002c09280090366087c5808aa500ba2c6a022c015005e086450840419c2204240858ce90de232ea017c0030b9e0054010802f0822173c64881310cca033c64b402f8006324c0108005002a1bb42e7841107e600bc020804520c6016482c90d91bd20dec3bb913f012d01162e791271421)) (q (ReplayFast.packedGroup 5 0x1f2c77d87b3005201dc0029011039200040a289ed101e27aa004c00500cd001e0038005070e23a41d54007870e51b2002ccff0012000c095800700ee002c0378e6909aa00140158175003a2992005c12b00ee000c0c586c301810026002812b0056054a003c00319fe01dc003804b00e64462003c003025633fc03b805b217e4cb4871888500ca018c3ad88c3078a02b2000c00500020fc402892a4800b1bb4001c125000e011c001942d035a0012001c047000606e2002c00313f6000c0028047070a00244968a988013000c53c400793f6000e00780030e121c2c00485ef0bc60434005800702fa05e48f4800d07ae0ffc0c6818527c600ec0218053024e01e423f400d8bde178c08685fb0812020c06e809f00620264021812708fe15b400a807b004d001e03b85ef0bc6043400680070806060406e809f01b2013c013895121aa0572003c007081100361ff80388017178c0a7800b003613341ff8196801749fc0a78001013e17bc2f1810d07fe00d40064009801e000c3848047000a00240058145002201bc1da8387267e1f2c77f801907fe005c03b8013010211cc82e86b31e823b4c7ec86570111005e037801680330ed499f87cb1dfe0e1c9658077002f47dc4f84011808e001400780030e121c2c004801107fe393c7388e69034e3242008c047074600140078003001605e4384870b0012178c2fd8409002205c40b3801308e6082486c88931b920b8c5fb8022802301dc00780030e12011c0028009004a39a472d82751ce5002e38480110ca6002c03b401187461c2400481810bf6047c03783b5070e4cfc07b87cb1df6004400b8bed00ea01a489789f0802f0fd40c085ef0bf600645af801f002e06247f083a1017601f492293b105a6099416b807e803f0774019401987ea0ffc32981810bf60c643cd90c918320c5c1608fe11da60d740e0841d00a90046329806c801300040be840300ee025403783b5006e01ac03880108007003c08f8047000605f40bc8411081e020c9528019001202441ea801f017a010c283871917ca0214388401f824e007a004c17d081e1044010809d0346002404d4023922a028a010c11f02fa05e400c92a500ee103c208814500460324093802107c6277424e4023823e05f400c92a500ee103c041841102b600b40c480230a02140c00f808d07b21c4435e830f06120844126836706d20182011c40f0106056c0168189083e00f40454021805e008200cd2a5081e10440a28019195e0f6c1eb83dd003e0fcc03b80930045007e076847f0d0e007a011c10d007e008c045403f80921a94010c03f00ba0e14010403f874600ca010d1f71dfe) (q (ReplayFast.packedGroup 1 0x31c4f6400780061b0c000c005025627bc00280070002002432289e88003000c00280070c8200041e283ad037a0c9c4f2827b13d9000600180070c82) (ReplayFast.packedGroup 0 0x49400180050002001c03b86c50d7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34808 : (runProg 6 (evenMask 217) (s34808,get4 s34808 0) p34808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h63 h64 h76 h78 h80 h88 h92 h100 h103 h104 h108 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,(R (R Z5074 u14 14) u78 78),Z980,Z980⟩,⟨(R u100 Z1848 100),Z6410,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2682 49),(R Z7550 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,(R (R Z5174 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,⟨(R u49 Z2895 49),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z347,(R (R (R Z4182 u14 14) u78 78) u126 126),Z347,Z347⟩,⟨Z1383,Z5369,Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R (R Z7127 u64 64) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3072⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4775,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),Z5693,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,(R (R Z5095 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u109 Z1917 109),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R (R Z7581 u92 92) u108 108),Z2754,Z2754⟩⟩,⟨⟨Z179,Z4040,Z179,Z179⟩,⟨(R Z1199 u88 88),Z5199,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2186 u108 108),(R Z6834 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2970,(R (R Z7706 u92 92) u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1415,Z5425,Z1415,Z1415⟩,⟨Z2382,Z7210,Z2382,Z2382⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4810,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1604 u127 127),Z5811,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2558 113),Z7365,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R (R Z5115 u14 14) u78 78),Z1065,Z1065⟩,⟨(R Z1974 u104 104),(R Z6494 u92 92),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z263,(R (R Z4138 u14 14) u78 78),Z263,Z263⟩,⟨Z1311,Z5253,Z1311,Z1311⟩,⟨Z2232,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2232,Z2232⟩,⟨(R u63 Z3004 63),(R Z7767 u64 64),(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨Z505,Z4518,Z505,Z505⟩,⟨(R u29 Z1473 29),(R Z5501 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7239 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3316 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4845,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6074 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7500 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3857,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z5136 u14 14) u78 78) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2044,(R Z6597 u64 64),Z2044,Z2044⟩,⟨Z2843,(R (R Z7655 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z300,(R (R Z4163 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1356 u92 92),Z5322,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2268 u12 12) u36 36),Z7059,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3046 u127 127),(R (R Z7816 u64 64) u104 104),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4754 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1496 93),Z5618,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z7310,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩,⟨⟨Z931,(R Z4899 u126 126),Z931,Z931⟩,⟨Z1756,(R Z6250 u92 92),Z1756,Z1756⟩,⟨Z2661,(R Z7517 u92 92),Z2661,Z2661⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R (R Z5079 u14 14) u78 78),Z986,Z986⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6424 u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2719 113),(R Z7556 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z141,(R (R Z3979 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1171 u24 24),(R (R Z5179 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2152,Z6809,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,Z4202,Z360,Z360⟩,⟨Z1402,(R Z5388 u126 126),Z1402,Z1402⟩,⟨(R u109 Z2326 109),Z7174,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3083⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4785,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5700 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),(R (R Z7339 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R (R Z5099 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1937,(R (R Z6474 u24 24) u88 88),Z1937,Z1937⟩,⟨Z2764,(R (R Z7587 u64 64) u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4123 u14 14) u78 78),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u29 Z1260 29),(R Z5206 u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2193,(R Z6861 u104 104),Z2193,Z2193⟩,⟨Z2986,(R (R Z7716 u92 92) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨Z1422,(R Z5441 u126 126),Z1422,Z1422⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7220 u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4819,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5848 u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2016 103),(R (R Z6506 u92 92) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 Z2805 63),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z277,(R (R Z4143 u14 14) u78 78),Z277,Z277⟩,⟨Z1322,Z5281,Z1322,Z1322⟩,⟨(R Z2237 u108 108),(R (R Z6978 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3011 63),(R Z7776 u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z528,(R Z4546 u126 126),Z528,Z528⟩,⟨(R u93 Z1484 93),Z5527,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7246 u92 92),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3323⟩,⟨⟨Z901,Z4852,Z901,Z901⟩,⟨(R Z1733 u36 36),(R (R Z6122 u24 24) u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2615 113),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1138,(R (R Z5143 u14 14) u78 78),Z1138,Z1138⟩,⟨(R (R Z2051 u36 36) u39 39),(R Z6636 u108 108),(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R (R Z7660 u24 24) u88 88) u104 104) u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4167 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1360,Z5337,Z1360,Z1360⟩,⟨(R u45 Z2303 45),(R (R Z7095 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3050 u127 127),(R (R Z7822 u64 64) u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4759 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1500,Z5638,Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z7317,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩,⟨⟨Z936,(R (R Z5059 u14 14) u78 78),Z936,Z936⟩,⟨(R (R Z1787 u36 36) u39 39),Z6272,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2665,(R Z7524 u108 108),Z2665,Z2665⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,(R (R Z5084 u14 14) u78 78),Z992,Z992⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R Z6450 u24 24) u88 88) u92 92),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2736,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2736,Z2736⟩⟩,⟨⟨(R Z164 u36 36),Z3990,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1187,(R (R Z5184 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2171,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2171,Z2171⟩,⟨Z2942,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z381 80),Z4254,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1406,(R Z5401 u126 126),Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z7185,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z747 u16 16),Z4792,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5736 u126 126),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2550 113),(R (R Z7346 u92 92) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),(R (R Z5104 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,(R (R Z6482 u24 24) u88 88),Z1956,Z1956⟩,⟨Z2776,(R Z7612 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4128 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1286 93),Z5215,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R (R Z6920 u24 24) u88 88),Z2199,Z2199⟩,⟨(R Z2993 u126 126),(R (R Z7722 u64 64) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4426,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1431,Z5450,Z1431,Z1431⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7228 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3308⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4826,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5982 u24 24) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2588 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R (R Z5125 u14 14) u78 78) u126 126),Z1095,Z1095⟩,⟨(R u103 Z2022 103),(R Z6528 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2819 103),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z289,(R (R Z4147 u14 14) u78 78),Z289,Z289⟩,⟨Z1330,Z5295,Z1330,Z1330⟩,⟨Z2241,(R Z7002 u108 108),Z2241,Z2241⟩,⟨Z3023,Z7785,Z3023,Z3023⟩⟩,⟨⟨(R Z534 u12 12),Z4608,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1488 93),Z5572,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),Z7262,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3327⟩,⟨⟨Z920,Z4872,Z920,Z920⟩,⟨Z1737,(R Z6190 u92 92),Z1737,Z1737⟩,⟨Z2646,(R (R Z7508 u24 24) u88 88),Z2646,Z2646⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),(R (R Z5158 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),Z6656,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4172 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1369,Z5345,Z1369,Z1369⟩,⟨(R u109 Z2314 109),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3055,(R (R Z7832 u64 64) u108 108),Z3055,Z3055⟩⟩,⟨⟨Z555,(R (R Z4764 u14 14) u78 78),Z555,Z555⟩,⟨(R u29 Z1505 29),Z5657,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z7323,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3390⟩,⟨⟨Z960,(R (R Z5064 u14 14) u78 78),Z960,Z960⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z6354 u24 24) u88 88),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2669,Z7529,Z2669,Z2669⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R (R Z5089 u14 14) u78 78),Z999,Z999⟩,⟨(R u109 Z1905 109),(R (R Z6458 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,(R (R Z7576 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u76 Z172 76),Z4016,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1195 u88 88),(R (R (R Z5190 u14 14) u78 78) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2182,(R (R Z6825 u24 24) u88 88),Z2182,Z2182⟩,⟨Z2959,(R (R Z7698 u92 92) u108 108),Z2959,Z2959⟩⟩,⟨⟨Z406,Z4270,Z406,Z406⟩,⟨(R Z1410 u92 92),(R Z5410 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2356 109),Z7205,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z757 80),Z4800,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1582 93),(R Z5750 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),(R (R Z7352 u64 64) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R (R Z5110 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1969,(R (R (R Z6489 u24 24) u64 64) u88 88),Z1969,Z1969⟩,⟨Z2783,(R Z7622 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4134 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z5231,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,(R (R Z6947 u24 24) u88 88),Z2212,Z2212⟩,⟨(R Z2997 u126 126),(R (R Z7731 u64 64) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z495,Z4490,Z495,Z495⟩,⟨(R Z1439 u12 12),Z5459,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2435,(R (R Z7232 u24 24) u88 88),Z2435,Z2435⟩,(R (R Z3312 u126 126) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4834,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6036,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2600,Z7492,Z2600,Z2600⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),(R (R Z5132 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6565 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2832 103),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z296,(R (R Z4155 u14 14) u78 78),Z296,Z296⟩,⟨Z1351,Z5300,Z1351,Z1351⟩,⟨Z2254,(R Z7020 u108 108),Z2254,Z2254⟩,⟨Z3034,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z539 76),(R Z4704 u126 126),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1492 93),Z5592,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z7280,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3333⟩,⟨⟨Z924,(R Z4887 u126 126),Z924,Z924⟩,⟨(R u100 Z1752 100),Z6240,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2653 u36 36),(R Z7512 u92 92),(R Z2653 u36 36),(R Z2653 u36 36)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,(R (R Z5162 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u109 Z2121 109),Z6704,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7668 u24 24) u88 88) u108 108),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4176 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1376,Z5358,Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R (R Z7116 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3062⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4770,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5661 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,Z7327,Z2522,Z2522⟩,Z3422⟩,⟨⟨Z969,(R (R Z5069 u14 14) u78 78),Z969,Z969⟩,⟨(R u103 Z1808 103),Z6396,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u100 Z2673 100),Z7536,(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z983,(R (R Z5075 u14 14) u78 78),Z983,Z983⟩,⟨(R u100 Z1854 100),Z6414,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2708 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5175 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2139,(R (R Z6794 u24 24) u88 88),Z2139,Z2139⟩,⟨(R u49 Z2908 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z353,(R (R (R Z4183 u14 14) u78 78) u126 126),Z353,Z353⟩,⟨Z1386,Z5383,Z1386,Z1386⟩,⟨(R u109 Z2323 109),(R Z7152 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4777,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),Z5694,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1011 u24 24),(R (R Z5096 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1924,(R (R (R Z6468 u24 24) u88 88) u108 108),Z1924,Z1924⟩,⟨Z2755,(R Z7582 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z181 76),(R Z4042 u126 126),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1200,Z5203,Z1200,Z1200⟩,⟨(R Z2188 u108 108),(R (R Z6838 u64 64) u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2975,(R (R Z7709 u92 92) u104 104),Z2975,Z2975⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1417,Z5426,Z1417,Z1417⟩,⟨(R u45 Z2383 45),Z7213,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4811 u126 126),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1606,(R Z5812 u126 126),Z1606,Z1606⟩,⟨Z2575,(R (R Z7370 u104 104) u108 108),Z2575,Z2575⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,(R Z6496 u92 92),Z1975,Z1975⟩,⟨(R u63 Z2789 63),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4139 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨Z2233,(R (R (R Z6975 u24 24) u88 88) u108 108),Z2233,Z2233⟩,⟨(R u63 Z3005 63),(R (R Z7769 u104 104) u108 108),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4526,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1474 29),(R Z5504 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7241 u92 92) u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z883,Z4846,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6076 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R (R Z5139 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2045,(R (R Z6625 u64 64) u104 104),Z2045,Z2045⟩,⟨Z2846,(R (R Z7656 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z302,(R (R Z4164 u14 14) u78 78),Z302,Z302⟩,⟨(R Z1357 u92 92),Z5327,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2297 45),(R Z7061 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u127 127),(R (R Z7817 u64 64) u104 104),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4755 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1497 93),Z5621,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z7313 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3353⟩,⟨⟨Z932,(R Z4901 u126 126),Z932,Z932⟩,⟨Z1763,(R Z6252 u92 92),Z1763,Z1763⟩,⟨(R u100 Z2662 100),(R Z7519 u92 92),(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z988,(R (R Z5081 u14 14) u78 78),Z988,Z988⟩,⟨(R (R u100 Z1867 100) u104 104),Z6436,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2720 113),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z147,(R (R Z3980 u14 14) u78 78),Z147,Z147⟩,⟨(R Z1172 u24 24),(R (R Z5180 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2156,Z6813,Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,Z4220,Z366,Z366⟩,⟨Z1403,Z5398,Z1403,Z1403⟩,⟨(R u109 Z2328 109),Z7175,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3089⟩,⟨⟨Z724,Z4786,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5718,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),(R (R Z7341 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R (R (R Z5100 u14 14) u78 78) u126 126),Z1031,Z1031⟩,⟨Z1940,(R (R Z6476 u24 24) u88 88),Z1940,Z1940⟩,⟨Z2770,(R Z7598 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z4124 u14 14) u78 78),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u29 Z1261 29),Z5208,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2196,(R (R Z6862 u64 64) u104 104),Z2196,Z2196⟩,⟨Z2987,(R (R (R Z7717 u64 64) u92 92) u108 108),Z2987,Z2987⟩⟩,⟨⟨Z459,(R Z4362 u126 126),Z459,Z459⟩,⟨Z1424,Z5443,Z1424,Z1424⟩,⟨(R u45 Z2395 45),Z7221,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4822,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5854,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7377 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2019 103),(R (R Z6508 u92 92) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z283,(R (R Z4144 u14 14) u78 78),Z283,Z283⟩,⟨Z1323,(R Z5283 u126 126),Z1323,Z1323⟩,⟨(R Z2238 u108 108),(R (R Z6979 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3016 63),(R Z7779 u108 108),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z530,Z4593,Z530,Z530⟩,⟨(R u93 Z1485 93),Z5529,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),(R Z7256 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3324⟩,⟨⟨Z905,Z4855,Z905,Z905⟩,⟨(R Z1734 u36 36),Z6182,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2616 113),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,(R (R Z5144 u14 14) u78 78),Z1139,Z1139⟩,⟨(R (R Z2052 u36 36) u39 39),(R Z6640 u108 108),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7661 u24 24) u88 88) u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z329,(R (R Z4168 u14 14) u78 78),Z329,Z329⟩,⟨Z1362,(R Z5338 u126 126),Z1362,Z1362⟩,⟨(R u45 Z2305 45),(R Z7099 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3051 u127 127),(R (R Z7826 u64 64) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z550,(R (R Z4761 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1501 29),Z5644,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),Z7318,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3380⟩,⟨⟨Z941,(R (R Z5060 u14 14) u78 78),Z941,Z941⟩,⟨(R (R Z1788 u36 36) u39 39),Z6288,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u100 Z2666 100),Z7525,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R (R Z5085 u14 14) u78 78),Z993,Z993⟩,⟨Z1871,(R (R (R Z6452 u24 24) u88 88) u92 92),Z1871,Z1871⟩,⟨Z2742,(R (R (R Z7571 u24 24) u88 88) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3996,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1191,(R (R (R Z5185 u14 14) u78 78) u126 126),Z1191,Z1191⟩,⟨Z2172,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2172,Z2172⟩,⟨Z2946,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z384 80),Z4258,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1407 u92 92),Z5403,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2332 45),Z7202,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R Z748 u16 16),Z4795,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5739,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2551 113),(R Z7347 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1039 u92 92),(R (R Z5106 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1957,(R (R Z6484 u24 24) u88 88),Z1957,Z1957⟩,⟨Z2779,(R Z7613 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4129 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5217,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z6923,Z2205,Z2205⟩,⟨(R Z2994 u126 126),(R Z7724 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4454,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R Z1434 u12 12),Z5451,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7229 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3309⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4827,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1648 80),(R (R Z5984 u24 24) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2589 49),Z7385,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R (R Z5127 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u103 Z2023 103),(R (R Z6529 u64 64) u92 92),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2820,(R (R Z7646 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z292,(R (R Z4148 u14 14) u78 78),Z292,Z292⟩,⟨Z1341,(R Z5296 u126 126),Z1341,Z1341⟩,⟨Z2243,Z7007,Z2243,Z2243⟩,⟨Z3028,(R (R Z7797 u104 104) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R Z535 u12 12),Z4650,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1489 93),Z5573,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3328⟩,⟨⟨Z921,(R Z4874 u126 126),Z921,Z921⟩,⟨(R u100 Z1749 100),(R Z6208 u108 108),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2649 u36 36),(R (R Z7509 u24 24) u88 88),(R Z2649 u36 36),(R Z2649 u36 36)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),(R (R Z5159 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2110 109),Z6660,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,(R (R (R Z7665 u24 24) u88 88) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4173 u14 14) u78 78),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1370,Z5347,Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3056,Z7840,Z3056,Z3056⟩⟩,⟨⟨Z556,(R (R Z4765 u14 14) u78 78),Z556,Z556⟩,⟨(R u29 Z1507 29),Z5658,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R Z7324 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩,⟨⟨Z962,(R (R Z5066 u14 14) u78 78),Z962,Z962⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z6356 u24 24) u88 88),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u100 Z2670 100),(R Z7530 u64 64),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R (R Z5090 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u109 Z1906 109),(R (R Z6460 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z175 76),Z4028,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1196 u88 88),Z5194,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2183 u108 108),(R (R Z6826 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2962,(R Z7699 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u1 Z408 1),Z4286,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1411 u92 92),(R Z5413 u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2357 109),Z7206,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u80 Z758 80),Z4801,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1590 93),Z5798,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),(R Z7362 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3797,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R (R Z5111 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1971 u104 104),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2784 u126 126),(R (R (R Z7633 u24 24) u88 88) u92 92),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4135 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z5242,Z1304,Z1304⟩,⟨Z2229,(R (R Z6959 u24 24) u88 88),Z2229,Z2229⟩,⟨(R Z2998 u126 126),(R (R Z7732 u64 64) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u76 Z499 76),Z4492,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1468 29),Z5461,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2456 u64 64),(R (R Z7233 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3313 u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4835,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6054 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7494 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3585⟩⟩,⟨⟨⟨Z87,Z3850,Z87,Z87⟩,⟨(R Z1117 u24 24),(R (R Z5133 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6569 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2835 u127 127),(R (R (R Z7652 u24 24) u88 88) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4156 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1353,Z5304,Z1353,Z1353⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7030 u64 64),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3035,(R Z7805 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4751 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),Z5593,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7291 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩,⟨⟨Z926,Z4891,Z926,Z926⟩,⟨(R u100 Z1753 100),Z6244,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2654 u36 36),(R Z7513 u92 92),(R Z2654 u36 36),(R Z2654 u36 36)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5163 u14 14) u78 78) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7669 u24 24) u88 88) u108 108),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4178 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1380,Z5359,Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3066⟩,⟨⟨(R u76 Z593 76),Z4771,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),Z5673,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3424⟩,⟨⟨Z970,(R (R Z5070 u14 14) u78 78),Z970,Z970⟩,⟨(R u103 Z1809 103),(R (R Z6402 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u100 Z2674 100),(R Z7546 u108 108),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,(R (R Z5076 u14 14) u78 78),Z984,Z984⟩,⟨(R u100 Z1860 100),Z6416,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2713 113),Z7554,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),(R (R (R Z5176 u14 14) u78 78) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2150,Z6801,Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,(R (R (R Z4184 u14 14) u78 78) u126 126),Z354,Z354⟩,⟨Z1400,Z5386,Z1400,Z1400⟩,⟨(R u109 Z2324 109),(R (R Z7157 u64 64) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3079⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4781,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5698,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R (R Z7337 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z5097 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1927,(R (R Z6470 u24 24) u88 88),Z1927,Z1927⟩,⟨Z2757,(R Z7583 u92 92),Z2757,Z2757⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4044 u126 126),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1254,Z5204,Z1254,Z1254⟩,⟨Z2189,(R Z6848 u104 104),Z2189,Z2189⟩,⟨Z2976,(R (R Z7712 u92 92) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,Z5432,Z1418,Z1418⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7215 u24 24) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u80 Z812 80),Z4814,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5844,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2576 49),(R Z7371 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3528⟩⟩,⟨⟨⟨Z61,Z3820,Z61,Z61⟩,⟨(R u93 Z1076 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),(R Z6498 u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2796 63),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4140 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1317,Z5264,Z1317,Z1317⟩,⟨Z2235,(R (R Z6976 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u63 Z3006 63),(R Z7774 u104 104),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨Z512,Z4538,Z512,Z512⟩,⟨(R u29 Z1477 29),Z5521,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2471 80),(R Z7242 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3319⟩,⟨⟨Z894,(R Z4847 u126 126),Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6092,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1128,(R (R Z5141 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2046,(R (R Z6628 u64 64) u104 104),Z2046,Z2046⟩,⟨Z2852,(R (R Z7658 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z308,(R (R Z4165 u14 14) u78 78),Z308,Z308⟩,⟨Z1358,Z5331,Z1358,Z1358⟩,⟨(R u45 Z2298 45),Z7066,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3048 u127 127),(R Z7820 u108 108),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4756 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),Z5633,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z7314,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3355⟩,⟨⟨Z933,(R (R Z5057 u14 14) u78 78),Z933,Z933⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨Z2663,(R Z7520 u92 92),Z2663,Z2663⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,(R (R Z5082 u14 14) u78 78),Z989,Z989⟩,⟨(R (R u100 Z1868 100) u108 108),Z6444,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2731,(R (R Z7568 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z162 u12 12),Z3984,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1173 u24 24),(R (R (R Z5181 u14 14) u78 78) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2159,(R Z6817 u64 64),Z2159,Z2159⟩,⟨(R u113 Z2934 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4236,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1404,Z5399,Z1404,Z1404⟩,⟨Z2329,(R (R Z7176 u24 24) u88 88),Z2329,Z2329⟩,(R Z3100 u92 92)⟩,⟨⟨(R Z745 u16 16),Z4787,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5721,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2532 49),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5102 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1943,(R (R Z6478 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2772,Z7599,Z2772,Z2772⟩⟩,⟨⟨Z194,(R (R Z4126 u14 14) u78 78),Z194,Z194⟩,⟨Z1278,Z5211,Z1278,Z1278⟩,⟨Z2197,(R Z6873 u64 64),Z2197,Z2197⟩,⟨Z2988,(R Z7720 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4370,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1426,Z5447,Z1426,Z1426⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7224,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4823,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5855 u126 126),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R Z7378 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2020 103),(R Z6512 u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),(R (R Z7643 u24 24) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z285,(R (R Z4145 u14 14) u78 78),Z285,Z285⟩,⟨Z1327,Z5292,Z1327,Z1327⟩,⟨(R Z2239 u108 108),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3017 63),(R (R Z7781 u64 64) u108 108),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z531,Z4600,Z531,Z531⟩,⟨(R u93 Z1486 93),Z5555,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2491 49),(R Z7258 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3325⟩,⟨⟨Z906,Z4856,Z906,Z906⟩,⟨(R Z1735 u36 36),(R (R Z6186 u24 24) u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2617 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z5145 u14 14) u78 78),Z1140,Z1140⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z6644 u108 108),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2867,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4170 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1364,Z5341,Z1364,Z1364⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7107 u24 24) u88 88) u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3052,(R Z7830 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z551,(R (R Z4762 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1502 29),(R Z5645 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3382⟩,⟨⟨Z943,(R (R Z5061 u14 14) u78 78),Z943,Z943⟩,⟨(R Z1789 u36 36),Z6350,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2667,Z7527,Z2667,Z2667⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,(R (R (R Z5086 u14 14) u78 78) u126 126),Z997,Z997⟩,⟨(R Z1894 u39 39),(R (R Z6454 u24 24) u88 88),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2743,(R (R Z7572 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3998,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1192,(R (R Z5187 u14 14) u78 78),Z1192,Z1192⟩,⟨Z2179,(R (R Z6823 u24 24) u88 88),Z2179,Z2179⟩,⟨Z2953,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z390 80),Z4261,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1408 u92 92),Z5408,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2335 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z750,Z4796,Z750,Z750⟩,⟨(R u93 Z1580 93),(R Z5741 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),(R Z7348 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5108 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1967,(R (R Z6486 u24 24) u88 88),Z1967,Z1967⟩,⟨(R Z2781 u126 126),Z7619,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4130 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5219,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z6925 u108 108),Z2209,Z2209⟩,⟨(R Z2995 u126 126),(R (R Z7726 u64 64) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4462 u126 126),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1437 u12 12),Z5457,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2421 109),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3310⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4829,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5988 u92 92),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2590 49),Z7386,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,(R (R Z5129 u14 14) u78 78),Z1102,Z1102⟩,⟨(R (R u103 Z2024 103) u104 104),Z6548,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2823 103),(R (R Z7647 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4153 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1342,Z5298,Z1342,Z1342⟩,⟨Z2245,(R (R Z7015 u64 64) u104 104),Z2245,Z2245⟩,⟨Z3029,(R (R Z7800 u104 104) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R Z536 u12 12),Z4652,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),Z5578,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R Z7272 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3329⟩,⟨⟨Z922,Z4883,Z922,Z922⟩,⟨(R u100 Z1750 100),Z6212,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2651 u36 36),(R (R Z7510 u24 24) u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),(R (R Z5160 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2115 109),Z6664,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2887 u104 104),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4174 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1374,Z5349,Z1374,Z1374⟩,⟨(R u109 Z2316 109),(R (R Z7112 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3060⟩,⟨⟨Z557,(R (R (R Z4766 u14 14) u78 78) u126 126),Z557,Z557⟩,⟨(R u29 Z1509 29),Z5659,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),(R Z7325 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3413⟩,⟨⟨Z967,(R (R Z5067 u14 14) u78 78),Z967,Z967⟩,⟨(R u103 (R u100 Z1798 100) 103),(R Z6360 u92 92),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u100 Z2671 100),(R Z7532 u108 108),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R (R Z5091 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2751,(R Z7579 u92 92),Z2751,Z2751⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z4036,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1197 u88 88),Z5195,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2184 u108 108),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2964,(R Z7702 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u1 Z420 1),Z4290,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1412,(R Z5415 u126 126),Z1412,Z1412⟩,⟨(R u109 Z2360 109),(R Z7208 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z776,Z4802,Z776,Z776⟩,⟨(R u93 Z1591 93),Z5799,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),(R Z7363 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1050 29),(R (R Z5112 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1972 u104 104),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2785 u126 126),(R (R (R Z7634 u24 24) u88 88) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z244,(R (R Z4136 u14 14) u78 78),Z244,Z244⟩,⟨Z1307,Z5244,Z1307,Z1307⟩,⟨Z2230,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2230,Z2230⟩,⟨Z2999,(R (R Z7747 u64 64) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z500 76),Z4502,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1470 29),Z5490,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7235 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4836 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6056 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z7496,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3586⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R Z1118 u24 24),(R (R Z5134 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6580,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2840,(R (R (R Z7653 u24 24) u88 88) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4161 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1354 u92 92),(R Z5305 u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z7041 u24 24) u88 88),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3041,(R Z7806 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4752 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),Z5603,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z7307,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3341⟩,⟨⟨Z927,(R Z4892 u126 126),Z927,Z927⟩,⟨(R u100 Z1754 100),(R (R Z6246 u24 24) u88 88),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,(R (R Z7515 u92 92) u108 108),Z2659,Z2659⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5172 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z2128 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7670 u24 24) u88 88) u108 108),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4179 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1381,Z5364,Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R (R Z7121 u92 92) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3067⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4772,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5676,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u49 Z2524 49),(R (R Z7333 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩,⟨⟨Z971,(R (R (R Z5071 u14 14) u78 78) u126 126),Z971,Z971⟩,⟨(R u103 Z1810 103),(R (R Z6404 u24 24) u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2676,(R Z7548 u108 108),Z2676,Z2676⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,(R (R Z5077 u14 14) u78 78),Z985,Z985⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z6422 u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2714 113),Z7555,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z139,(R (R Z3978 u14 14) u78 78),Z139,Z139⟩,⟨(R Z1170 u24 24),(R (R Z5178 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2151,(R (R Z6806 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,Z4190,Z357,Z357⟩,⟨Z1401,Z5387,Z1401,Z1401⟩,⟨(R u109 Z2325 109),(R Z7171 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3080⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4782 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5699,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2529 49),(R (R Z7338 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z5098 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1936,(R (R Z6472 u24 24) u88 88),Z1936,Z1936⟩,⟨Z2763,(R Z7585 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4122 u14 14) u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u29 Z1255 29),Z5205,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2192,(R (R Z6856 u104 104) u108 108),Z2192,Z2192⟩,⟨Z2982,(R (R Z7715 u92 92) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z447 65),Z4334,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1420,Z5439,Z1420,Z1420⟩,⟨(R u45 Z2386 45),Z7218,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u80 Z813 80),Z4817,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5845 u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R Z7375 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R Z5120 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2015 103),(R Z6500 u92 92),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u63 Z2802 63),(R (R (R Z7640 u24 24) u88 88) u92 92),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z276,(R (R Z4142 u14 14) u78 78),Z276,Z276⟩,⟨Z1321,(R Z5266 u126 126),Z1321,Z1321⟩,⟨(R Z2236 u108 108),(R (R Z6977 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3009,(R (R Z7775 u64 64) u104 104),Z3009,Z3009⟩⟩,⟨⟨Z525,Z4542,Z525,Z525⟩,⟨(R (R u29 Z1483 29) u61 61),Z5526,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u80 Z2477 80),(R Z7245 u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3320⟩,⟨⟨Z900,Z4850,Z900,Z900⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1131,(R (R Z5142 u14 14) u78 78),Z1131,Z1131⟩,⟨Z2050,(R Z6632 u108 108),Z2050,Z2050⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7659 u24 24) u64 64) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z314,(R (R Z4166 u14 14) u78 78),Z314,Z314⟩,⟨(R Z1359 u92 92),Z5335,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z7083 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3049,(R Z7821 u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4757 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1499 93),Z5635,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z7315,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨Z934,(R (R Z5058 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z6268 u108 108),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u100 Z2664 100),(R (R Z7521 u64 64) u92 92),(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3730,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z991,(R (R Z5083 u14 14) u78 78),Z991,Z991⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R Z6449 u24 24) u88 88) u92 92),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2734,(R (R Z7569 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3986,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1186,(R (R Z5183 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2170,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2170,Z2170⟩,⟨(R u113 Z2939 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z380,(R Z4248 u126 126),Z380,Z380⟩,⟨Z1405,Z5400,Z1405,Z1405⟩,⟨(R u45 Z2330 45),(R Z7177 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R Z746 u16 16),Z4788,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5723 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R (R Z7345 u92 92) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3771,Z35,Z35⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5103 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1948,(R (R Z6480 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2773,(R (R Z7605 u104 104) u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4127 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R (R Z6889 u24 24) u88 88),Z2198,Z2198⟩,⟨Z2992,(R Z7721 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4422,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1428,Z5449,Z1428,Z1428⟩,⟨(R u109 Z2409 109),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3307⟩,⟨⟨(R u80 Z823 80),(R Z4824 u126 126),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5866 u126 126),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2587 49),(R Z7380 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,(R (R Z5124 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u103 Z2021 103),(R Z6524 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,(R (R (R Z7644 u24 24) u88 88) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z286,(R (R Z4146 u14 14) u78 78),Z286,Z286⟩,⟨Z1329,Z5294,Z1329,Z1329⟩,⟨(R Z2240 u108 108),(R (R Z6985 u92 92) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3018 63),Z7784,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z533 u12 12),Z4605,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1487 93),Z5568,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2493 49),Z7259,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3326⟩,⟨⟨Z907,(R Z4857 u126 126),Z907,Z907⟩,⟨(R Z1736 u36 36),(R (R Z6188 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2628,(R (R Z7507 u24 24) u88 88),Z2628,Z2628⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,(R (R (R Z5146 u14 14) u78 78) u126 126),Z1141,Z1141⟩,⟨(R (R Z2055 u36 36) u39 39),(R Z6648 u108 108),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2868,(R (R (R Z7663 u24 24) u88 88) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z332,(R (R Z4171 u14 14) u78 78),Z332,Z332⟩,⟨Z1368,Z5343,Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R (R Z7109 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,(R (R Z7831 u64 64) u108 108),Z3054,Z3054⟩⟩,⟨⟨Z554,(R (R Z4763 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1504 29),(R Z5648 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R Z7321 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3385⟩,⟨⟨Z959,(R (R Z5062 u14 14) u78 78),Z959,Z959⟩,⟨(R Z1791 u39 39),Z6352,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u100 Z2668 100),Z7528,(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R (R Z5088 u14 14) u78 78),Z998,Z998⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6456 u24 24) u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2745,(R (R Z7575 u24 24) u88 88),Z2745,Z2745⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z4002,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1193,(R (R (R Z5188 u14 14) u78 78) u126 126),Z1193,Z1193⟩,⟨Z2180,(R (R Z6824 u24 24) u88 88),Z2180,Z2180⟩,⟨Z2958,(R Z7688 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4266,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1409 u92 92),Z5409,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2337 45),(R Z7204 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z755 80),(R Z4797 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),Z5744,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),(R Z7350 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5109 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1968,(R (R Z6488 u24 24) u88 88),Z1968,Z1968⟩,⟨(R Z2782 u126 126),Z7620,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4132 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,Z6930,Z2210,Z2210⟩,⟨Z2996,(R Z7730 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z489 76),Z4470,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1438 u12 12),Z5458,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R (R Z3311 u126 126) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4831,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6024,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3845,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5131 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R u103 Z2025 103) u104 104),Z6564,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2829 103),(R (R Z7649 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4154 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1350,Z5299,Z1350,Z1350⟩,⟨Z2248,(R Z7016 u108 108),Z2248,Z2248⟩,⟨Z3033,(R (R Z7801 u104 104) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R Z537 u12 12),Z4684,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5579 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2499 49),(R Z7275 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3331⟩,⟨⟨Z923,Z4886,Z923,Z923⟩,⟨(R u100 Z1751 100),Z6216,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2652 u36 36),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z2652 u36 36),(R Z2652 u36 36)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),(R (R Z5161 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2116 109),Z6680,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2888 u88 88),(R (R (R Z7667 u24 24) u88 88) u108 108),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4175 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1375,(R Z5350 u126 126),Z1375,Z1375⟩,⟨(R u109 Z2317 109),(R (R Z7113 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3061⟩,⟨⟨Z564,Z4768,Z564,Z564⟩,⟨(R u93 Z1527 93),Z5660,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),Z7326,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3417⟩,⟨⟨Z968,(R (R Z5068 u14 14) u78 78),Z968,Z968⟩,⟨(R u100 Z1800 100),Z6368,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2672,Z7533,Z2672,Z2672⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z5093 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2752,(R (R Z7580 u92 92) u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u76 Z178 76),Z4038,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1198 u88 88),Z5197,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2185 u108 108),(R (R Z6832 u92 92) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2965,(R (R (R Z7705 u92 92) u104 104) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z4298,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5424,Z1414,Z1414⟩,⟨(R (R Z2381 u78 78) u126 126),Z7209,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4804,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5800 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z7364,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z5113 u14 14) u78 78) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1973 u104 104),(R Z6493 u92 92),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2786 u126 126),(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z247,(R (R Z4137 u14 14) u78 78),Z247,Z247⟩,⟨Z1309,Z5252,Z1309,Z1309⟩,⟨Z2231,(R (R Z6973 u24 24) u88 88),Z2231,Z2231⟩,⟨(R u63 Z3000 63),(R Z7758 u64 64),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u76 Z501 76),Z4504,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1471 29),Z5500,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4842,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6058 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z7498,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3856,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),(R (R Z5135 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2029 103),Z6596,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2841,(R (R Z7654 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4162 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1355 u92 92),Z5307,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z7056 u24 24) u88 88),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3045,(R (R Z7811 u64 64) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4753 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1495 93),(R Z5606 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩,⟨⟨Z930,Z4895,Z930,Z930⟩,⟨Z1755,(R (R Z6248 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u100 Z2660 100),(R Z7516 u92 92),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,(R (R Z5173 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2133,Z6766,Z2133,Z2133⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7671 u24 24) u88 88) u108 108),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4180 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1382,Z5368,Z1382,Z1382⟩,⟨(R u109 Z2321 109),(R Z7122 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3068⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4773,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1553,Z5690,Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R (R Z7334 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3430⟩,⟨⟨Z979,(R (R Z5073 u14 14) u78 78),Z979,Z979⟩,⟨(R u100 Z1847 100),(R Z6408 u92 92),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2681,(R Z7549 u108 108),Z2681,Z2681⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34808 ok34808)
