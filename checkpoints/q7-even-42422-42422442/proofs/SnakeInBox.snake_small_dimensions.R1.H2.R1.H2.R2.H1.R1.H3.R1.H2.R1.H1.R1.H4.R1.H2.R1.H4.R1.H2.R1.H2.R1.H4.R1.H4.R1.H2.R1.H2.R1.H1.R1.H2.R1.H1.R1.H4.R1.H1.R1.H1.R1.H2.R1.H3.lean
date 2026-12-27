import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s36952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 958521) (lf 8781541966586139164680) (lf 57349)) (node (lf 31337759301653) (lf 783718705078321192) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 86871887822876) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1008906378532094006) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 1122313) (lf 3162391) (lf 127553281785876) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 138549404860480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 7527046288075924013086) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 9298167937122211463254) (lf 778327) (lf 778327))) (node (node (lf 95117487743109) (lf 3227975) (lf 130854232637496) (lf 95117487743109)) (node (lf 3154485291) (lf 7379409277394614468624) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 7896026211044618059816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 13288824902) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 9664225296) (lf 9076843010646034153510) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 6715371531134182948888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323595) (lf 7379508373079091216430) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 1130534363923857512) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597579) (lf 9445872513899808129212) (lf 82472767504396) (lf 1597579)) (node (lf 828746454143238280) (lf 963864889196724268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543159) (lf 95667980976156) (lf 4362543159) (lf 4362543159)) (node (lf 712729) (lf 9298167919530025418806) (lf 712729) (lf 712729))) (node (node (lf 110510650499207) (lf 3195173) (lf 130851950936086) (lf 110510650499207)) (node (lf 88858040197222780681601030) (lf 1008918479804039244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 98966650126366) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 891797947497889800) (lf 843877) (lf 843877))) (node (node (lf 17043571204107) (lf 3318163) (lf 135253218738246) (lf 17043571204107)) (node (lf 59926403915789) (lf 810727102059282448) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028807) (lf 11275206696) (lf 7047028807) (lf 7047028807)) (node (lf 7047258185) (lf 2097403) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516339658901) (lf 10200834072) (lf 9076843020541638803512) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 6715398552731947221016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 7896107279136445759534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662171728) (lf 5534689829625983565832) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 8781695091172493295628) (lf 10000343173)) (node (lf 121506572181645) (lf 1135002774548742190) (lf 121506572181645) (lf 121506572181645)) (node (lf 101717107875993) (lf 963856087936139292) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 117655261069376) (lf 1810587) (lf 1810587))) (node (node (lf 7379454317793767399558) (lf 3391789) (lf 9076680872263355498518) (lf 7379454317793767399558)) (node (lf 57727112241189) (lf 117655261069347) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 9298059819944828796958) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 16845471756) (lf 1925283) (lf 1925283))) (node (node (lf 711647915559436422) (lf 3244397) (lf 134156391448686) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 9298059812248247402512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 8264952087519248678956) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1107976778201088038) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650327059) (lf 89620667170844) (lf 8707908145663846449220) (lf 30238650327059)) (node (lf 134702859460773) (lf 7527091320773662916632) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556881) (lf 819754092523339828) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 127552476479496) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 8560027918612425900046) (lf 2617368583)) (node (lf 8191210140077751713934) (lf 918834390481076278) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 117661435084876) (lf 6241755165) (lf 6241755165))) (node (node (lf 42332338626565) (lf 3350935) (lf 135250937036836) (lf 42332338626565)) (node (lf 11342766217) (lf 7526956208386795044880) (lf 11342766217) (lf 11342766217)) (node (lf 11953940559313576148996) (lf 7527046293573482151976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241477) (lf 1044920335634071572) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956873) (lf 3416479) (lf 7305793448880598712356) (lf 9731956873)) (node (lf 8781505959233624260750) (lf 7895909108658213191704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772246155) (lf 109962706092076) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429645) (lf 891820488761327684) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118209782161559) (lf 810737553727979550) (lf 1153052360450097232) (lf 118209782161559)) (node (lf 65424633258023) (lf 117657945423896) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482309) (lf 918833287546896436) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 9076545756577952743432) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056435) (lf 1153035862943596552) (lf 77978150488493595035746308)) (node (lf 3825410071) (lf 11275624488) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 9297870667660967264284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 7896107283534492270646) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 13745036271621) (lf 3375389) (lf 17181081620) (lf 13745036271621)) (node (lf 88255274414894044026257412) (lf 13422362691) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 774706004842872862) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 1130480481410842632) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552868493) (lf 3244363) (lf 108864805060676) (lf 112711552868493)) (node (lf 11611234443) (lf 9297870661063897497616) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 11274813480) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 16846225512) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465157) (lf 89619862257680) (lf 7674728341350577111096) (lf 29139004465157)) (node (lf 12282388627) (lf 92369177608216) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 819750793988456494) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960495) (lf 140754334580840) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 1089541) (lf 210014640652350) (lf 107761535320076) (lf 1089541)) (node (lf 253979) (lf 94568939651116) (lf 253979) (lf 253979)) (node (lf 35737953542185) (lf 7527082315773431414812) (lf 35737953542185) (lf 35737953542185)) (node (lf 598041) (lf 109958679560256) (lf 598041) (lf 598041))) (node (node (lf 84122371432581) (lf 3326245) (lf 6789140491931134230550) (lf 84122371432581)) (node (lf 88859811120685952352403462) (lf 14362632278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 100066161770526) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1044920334828765192) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603750407) (lf 3490145) (lf 134154378182736) (lf 25840603750407)) (node (lf 11068532865973856059404) (lf 8264952072126085890064) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874309) (lf 9298167911833444024360) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 1044925283906158628) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147957909) (lf 963853888912908312) (lf 1153052358839484472) (lf 12147957909)) (node (lf 101716973740197) (lf 7895990173451506008088) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 8265060175009817395246) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679219) (lf 6051207670890045292552) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 90169483231246) (lf 11074117765)) (node (lf 990895282651873420) (lf 900818892459933748) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717040857240) (lf 7896107269240841109532) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826971) (lf 138546787516480) (lf 1826971) (lf 1826971))) (node (node (lf 2885787659) (lf 3408175) (lf 9076734915458884042774) (lf 2885787659)) (node (lf 31338833158153) (lf 1135024762163740739) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 918821192918990878) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1130531059214909452) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3375473) (lf 17181868148) (lf 783713206178758790)) (node (lf 61027123585063) (lf 123154966773776) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455598217) (lf 100067101294636) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 1130512370469748792) (lf 15772246187) (lf 15772246187))) (node (node (lf 84022336846697872777953286) (lf 10469269532) (lf 8560226107782356140102) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 918817891968090136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734800) (lf 918833285130879028) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104664576181) (lf 135249057988616) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4765048839) (lf 3162383) (lf 7674728318260832927758) (lf 4765048839)) (node (lf 352291) (lf 1008906378532012067) (lf 352291) (lf 352291)) (node (lf 1564843) (lf 9298167905236374257692) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 8265105227498765598796) (lf 16980386013) (lf 16980386013))) (node (node (lf 24740957888517) (lf 3473729) (lf 114360350015526) (lf 24740957888517)) (node (lf 128104447402121) (lf 9297843639466133225488) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713432342661) (lf 7379481348182792060968) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 747682760361295894) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697043081) (lf 3539325) (lf 8781695104366632828964) (lf 114908697043081)) (node (lf 11611218065) (lf 6198817661073102192664) (lf 11611218065) (lf 11611218065)) (node (lf 51132727140421) (lf 7896125292435443646508) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127639757) (lf 1044942876092203076) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488007) (lf 900827138461597726) (lf 1153052362060709992) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 8265105198911463276568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960373522580) (lf 12080513076) (lf 120960373522580) (lf 120960373522580)) (node (lf 135805928259766) (lf 8560117987306438590472) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 1335429) (lf 1711436585662906428) (lf 1153049057083326472) (lf 1335429)) (node (lf 3825410057) (lf 92369916395560) (lf 3825410057) (lf 3825410057)) (node (lf 9076653868811560468630) (lf 6641602571436743295004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 117659958689846) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 40134926082057) (lf 3490077) (lf 90170020102166) (lf 40134926082057)) (node (lf 99517413499013) (lf 1135017068199903304) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 95668115193886) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 16845438984) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552966797) (lf 3178833) (lf 130855037943876) (lf 112711552966797)) (node (lf 15771984011) (lf 774698305040252944) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 7896107275837910876200) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 15973179502) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182836931263069331460) (lf 878288798956634136) (lf 9002902921859335503928) (lf 10182836931263069331460)) (node (lf 31339638579237) (lf 6715389545532692463640) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306960629957) (lf 900815587818078254) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 1130538762373087342) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630585349) (lf 2105596) (lf 129751768203276) (lf 4630585349)) (node (lf 1269899) (lf 95668450885678) (lf 1269899) (lf 1269899)) (node (lf 3825639465) (lf 810733702350274588) (lf 3825639465) (lf 3825639465)) (node (lf 761883) (lf 1008918473160097856) (lf 761883) (lf 761883))) (node (node (lf 92919001391241) (lf 3309863) (lf 9076536757075279380502) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 15033172035) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516143) (lf 918821190502973470) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1130534357481406472) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365067) (lf 3195235) (lf 130857453863016) (lf 87420906365067)) (node (lf 15906218155) (lf 900799095143661584) (lf 15906218155) (lf 15906218155)) (node (lf 57729259970569) (lf 7895990184446622285868) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 140748495478820) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12147925125) (lf 1134990677303123992) (lf 8560181070686570725444) (lf 12147925125)) (node (lf 134702322573477) (lf 6715425574329711493144) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 11677859886) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 8559964864919107715080) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 127552879132686) (lf 13221798021)) (node (lf 10551960982613777399830) (lf 963869287243235380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499763) (lf 7896125283639350624284) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 123158724870216) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3391797) (lf 101166076067876) (lf 11476787339)) (node (lf 10920724715757726105608) (lf 123158389456992) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1614019) (lf 10604118046) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 828747553117241358) (lf 7852630117) (lf 7852630117))) (node (node (lf 44531361898505) (lf 3277173) (lf 8560036937906308562980) (lf 44531361898505)) (node (lf 11745452199) (lf 9298167898639304491024) (lf 11745452199) (lf 11745452199)) (node (lf 936859236700815496) (lf 9297978762848117375020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722712109) (lf 1130531062167699512) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 87421443301523) (lf 963856087935901724) (lf 8781695123058330501190) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 1134990677303099416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761491) (lf 98963563216948) (lf 1761491) (lf 1761491)) (node (lf 16980549813) (lf 7305649318299359805448) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13355786375) (lf 3375377) (lf 82473304375316) (lf 13355786375)) (node (lf 1400995) (lf 109962102112320) (lf 1400995) (lf 1400995)) (node (lf 1466523) (lf 92369580261406) (lf 1466523) (lf 1466523)) (node (lf 1810589) (lf 9298167931624653324364) (lf 1810589) (lf 1810589))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 134151559610406) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 6641530507245635469328) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758931077) (lf 810740296198815784) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 1107970730551590934) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3441023) (lf 1153052357497307172) (lf 1204243)) (node (lf 11678351504) (lf 7379409281792660979736) (lf 11678351504) (lf 11678351504)) (node (lf 59928820162573) (lf 123156845821996) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1130531063107223622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6715326495144419672198) (lf 13087522846) (lf 1153052362329145452) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 9298167903037351002136) (lf 105015777091751) (lf 105015777091751)) (node (lf 134155184144532) (lf 9298122882434240004148) (lf 134155184144532) (lf 134155184144532)) (node (lf 7986913385) (lf 7674728314962298044424) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1335431) (lf 141304224719037) (lf 1153052355618258952) (lf 1335431)) (node (lf 101715094446217) (lf 94568939257900) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813337) (lf 7895981168451274506268) (lf 31339772813337) (lf 31339772813337)) (node (lf 794711) (lf 8265105215404137693238) (lf 794711) (lf 794711))) (node (node (lf 79791760605869319544422404) (lf 3473695) (lf 108861718052886) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 13690830915) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12684992669) (lf 9297942726354516951070) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 828747552714588168) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7527046286980976582794) (lf 3277145) (lf 114362497499206) (lf 7527046286980976582794)) (node (lf 59926403964965) (lf 6641611572038928285712) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 8265060171711282511912) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 16509747227) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 878300893584719896) (lf 8707800052675719594040) (lf 99516339626131)) (node (lf 31339638464533) (lf 94568200896536) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 95665028333614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 6051171642093026263048) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483200005) (lf 17249042656) (lf 17181016076) (lf 2483200005)) (node (lf 10478164998020038606868) (lf 963865988708352046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543129) (lf 7896026204447548293148) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 15033172032) (lf 1827037) (lf 1827037))) (node (node (lf 6198790635083801870468) (lf 3457321) (lf 8560117995003019984918) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 1597552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 7527172388865490616350) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1130538755527983112) (lf 1892547) (lf 1892547))) (node (node (lf 96217938927759) (lf 3178857) (lf 130857722298476) (lf 96217938927759)) (node (lf 12684992653) (lf 1134986279256588304) (lf 12684992653) (lf 12684992653)) (node (lf 7047028745) (lf 7379508371979579588652) (lf 7047028745) (lf 7047028745)) (node (lf 128108541313192) (lf 1044926383417786406) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 17044108140551) (lf 774708756574732316) (lf 8560226106682844512324) (lf 17044108140551)) (node (lf 134702859493557) (lf 8264952076524132401176) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716465226405969936) (lf 9298122879135705120814) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9224480056519836713138) (lf 101164197019656) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 135249460641806) (lf 1543577607)) (node (lf 855771350710796430) (lf 1135006073083625524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 117658213859356) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 9298122893429356281928) (lf 6510321741) (lf 6510321741))) (node (node (lf 1155085) (lf 3424567) (lf 127554355527716) (lf 1155085)) (node (lf 101716168335525) (lf 6641512492847125954576) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 1008893185466564638) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1130531059349127182) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023080250834952) (lf 3187075) (lf 8560118002699601379364) (lf 1225023080250834952)) (node (lf 16040452263) (lf 6420169582758764707864) (lf 16040452263) (lf 16040452263)) (node (lf 1663051) (lf 963864884029161516) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 1130537659237564472) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 100615985504407) (lf 89620667564060) (lf 1153052359779008582) (lf 100615985504407)) (node (lf 31339772698647) (lf 112160387203096) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 9298059832039456702516) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 6789149491433807593480) (lf 974951) (lf 974951)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 91269397528596) (lf 11208417415)) (node (lf 55528357437477) (lf 548928) (lf 55528357437477) (lf 55528357437477)) (node (lf 2056347) (lf 6420241643651337650206) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 15033303136) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049483) (lf 3293509) (lf 108863999754296) (lf 95118293049483)) (node (lf 15637881001) (lf 6346391609265000529936) (lf 15637881001) (lf 15637881001)) (node (lf 12027736550504451858498) (lf 9297969753449839362088) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 12349300792) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161191059) (lf 98966985793588) (lf 1153022670817132582) (lf 14161191059)) (node (lf 3691421747) (lf 8264852997332330070040) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 963864885774172204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598572) (lf 1130531063778312272) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026205551489900678) (lf 89620801781790) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 6715326497336932417564) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667591) (lf 900819985864589366) (lf 7986667591) (lf 7986667591)) (node (lf 7986815033) (lf 9076680864566774104072) (lf 7986815033) (lf 7986815033)))))) (node (node (node (node (node (lf 155653) (lf 860217) (lf 1153030365385375752) (lf 155653)) (node (lf 1677910037) (lf 92369916002344) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322663) (lf 7895918118056491204636) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 100063074844726) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13745036271623) (lf 3211543) (lf 130851816718356) (lf 13745036271623)) (node (lf 88255274414894044227608610) (lf 138546787147840) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575901) (lf 94568603549726) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 1135024762163953750) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787525) (lf 3260743) (lf 134152767569976) (lf 112709673787525)) (node (lf 3020251147) (lf 7526983229984559317008) (lf 3020251147) (lf 3020251147)) (node (lf 127008023060679) (lf 8264961092519480180776) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 16845946950) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 13087408144) (lf 1153049059096592422) (lf 29139004465171)) (node (lf 12282405043) (lf 756688304577249304) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082829) (lf 98967723868206) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211051) (lf 1130537662458789992) (lf 7584211051) (lf 7584211051)))) (node (node (node (lf 1335443) (lf 9335178535360133824700) (lf 90169349013516) (lf 1335443)) (node (lf 101165338640520) (lf 1008900880973791267) (lf 101165338640520) (lf 101165338640520)) (node (lf 31339772715033) (lf 7895990175650529263644) (lf 31339772715033) (lf 31339772715033)) (node (lf 794697) (lf 918844280247222336) (lf 794697) (lf 794697))) (node (node (lf 92919001325703) (lf 3227941) (lf 135249997512726) (lf 92919001325703)) (node (lf 88859811120685952419553314) (lf 112161125695564) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 7896017198347805163550) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 1130512367248523272) (lf 876645) (lf 876645))) (node (node (lf 17043571204103) (lf 3375457) (lf 17181491270) (lf 17043571204103)) (node (lf 11068316684945203691532) (lf 7379508356586416799760) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 4899528713) (lf 8265105207707556298792) (lf 4899528713) (lf 4899528713)) (node (lf 7584161865) (lf 747687708499165220) (lf 7584161865) (lf 7584161865))) (node (node (lf 10537345173) (lf 10939990040) (lf 1153049060304551992) (lf 10537345173)) (node (lf 93091568025198314593337380) (lf 783709902341521432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 9298059828740921819182) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 81372987424776) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 1153051256375050252) (lf 11074084997)) (node (lf 846763051944411276) (lf 819754099167117364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101716973658265) (lf 1008892084880932892) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827027) (lf 1135024762163740736) (lf 1827027) (lf 1827027))) (node (node (lf 7379454317793767399556) (lf 3440941) (lf 7674737329858134196246) (lf 7379454317793767399556)) (node (lf 31338833174537) (lf 117658683834454) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926223028284) (lf 112160789856286) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 828747552983023628) (lf 1990851) (lf 1990851))) (node (node (lf 783705509597364358) (lf 3309933) (lf 135255903092846) (lf 783705509597364358)) (node (lf 1433647) (lf 112159850332176) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 810742498443296812) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 1130538757541249062) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836371475) (lf 900827138327379996) (lf 1153049061109858372) (lf 47830836371475)) (node (lf 134702859460757) (lf 100065759117336) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085524113) (lf 7896026217641687826484) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329300533) (lf 129751499767816) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 8560036925811680657422) (lf 4764852231)) (node (lf 1335331) (lf 12215148598) (lf 1335331) (lf 1335331)) (node (lf 1548443) (lf 963856089681149980) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 123158993305676) (lf 8389369885) (lf 8389369885))) (node (node (lf 24740957921293) (lf 3375425) (lf 17181212708) (lf 24740957921293)) (node (lf 15637749927) (lf 83572547584016) (lf 15637749927) (lf 15637749927)) (node (lf 11953940561512599404548) (lf 8264916056523206393896) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 1130531059751780372) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059465) (lf 3441021) (lf 8560172045895129923620) (lf 114908697059465)) (node (lf 11745468585) (lf 8264843990133075312664) (lf 11745468585) (lf 11745468585)) (node (lf 1053954476615417994) (lf 7896107278036934131756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429613) (lf 1130512371275055172) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 8781713156148537688168) (lf 100615985488019)) (node (lf 65424633258007) (lf 123155503644696) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832672917) (lf 9298077846437966217268) (lf 14832672917) (lf 14832672917)) (node (lf 135805995245751) (lf 1153012773199069192) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1106053) (lf 2056427) (lf 8707908112678497615880) (lf 1106053)) (node (lf 31337759285257) (lf 963862690173468712) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 7379454319987958022172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 112162400469046) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 22541666230281) (lf 3391773) (lf 9076626827968315326484) (lf 22541666230281)) (node (lf 99517413531813) (lf 13423370312) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107765) (lf 9297933719155262193694) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 698136016694919176) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3391821) (lf 114362363281476) (lf 95118293049477)) (node (lf 15772000427) (lf 7379454313390888255504) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 1008898681950699560) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 15838961772) (lf 15638257831) (lf 15638257831))) (node (node (lf 83417800140907063963435012) (lf 734172511369134104) (lf 8560172056890246201400) (lf 83417800140907063963435012)) (node (lf 16308953267) (lf 8264898033328603856920) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 100067235512366) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995246) (lf 140753326931995) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 872488965) (lf 210014640521278) (lf 108861046964236) (lf 872488965)) (node (lf 1286299) (lf 1135001672419213347) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 98966515908636) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054145536024) (lf 1135017065582231616) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 110510650499205) (lf 3162407) (lf 7305649325995941199894) (lf 110510650499205)) (node (lf 100617059377319) (lf 14362001475) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 7896026205547059920926) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 1130531058946473992) (lf 1892581) (lf 1892581))) (node (node (lf 9961376916589078724614) (lf 3514795) (lf 135253889826896) (lf 9961376916589078724614)) (node (lf 11068532865973856010252) (lf 810727105280507920) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120437257) (lf 1134999473396514856) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 1071946881670430756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339626117) (lf 963877532842246168) (lf 9076897063737167347768) (lf 99516339626117)) (node (lf 101716973740181) (lf 8264925054926368129048) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 9298077843139431333934) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896947) (lf 6124994647185017716744) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 101164599672846) (lf 13221601413)) (node (lf 8117414155484147122316) (lf 918833290969448500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717040758936) (lf 900805694897848348) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728715) (lf 112163608428616) (lf 1728715) (lf 1728715))) (node (node (lf 9597722763) (lf 3457327) (lf 9076843001849941131286) (lf 9597722763)) (node (lf 57728185999397) (lf 1135024766928781398) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 9298077834343338311710) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 140754333827084) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187857) (lf 3408241) (lf 17181884534) (lf 1187857)) (node (lf 61026049777679) (lf 9664593936) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 7896026213243641315372) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 936849887965347896) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517438318590189256710) (lf 10940022812) (lf 9076734941847163109446) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 10201071640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329702032) (lf 12080119860) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662517) (lf 17180983304) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9597689991) (lf 3211535) (lf 8781587005880947834894) (lf 9597689991)) (node (lf 417827) (lf 1008906378532118582) (lf 417827) (lf 417827)) (node (lf 1564827) (lf 1134992876326748188) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 963882477960216652) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143932933) (lf 3506497) (lf 127554489745446) (lf 42333143932933)) (node (lf 12416524453) (lf 5829873768000938803216) (lf 12416524453) (lf 12416524453)) (node (lf 15369576645) (lf 8264925063722461151272) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 891797948437413910) (lf 16443547845) (lf 16443547845))) (node (node (lf 14026940557) (lf 3359103) (lf 9076843009546522525732) (lf 14026940557)) (node (lf 95669055717520) (lf 6346391613663047041048) (lf 95669055717520) (lf 95669055717520)) (node (lf 59928820162629) (lf 8265060173910305767468) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1130531062973005892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532423) (lf 918823944785068062) (lf 9076897090125446414440) (lf 118208171532423)) (node (lf 101717107957927) (lf 963853890657894424) (lf 101717107957927) (lf 101717107957927)) (node (lf 134155184259220) (lf 138550545711156) (lf 134155184259220) (lf 134155184259220)) (node (lf 135805928128694) (lf 9076626821371245559816) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 1597573) (lf 1711436585126035516) (lf 8781713103371979554824) (lf 1597573)) (node (lf 84122774184073) (lf 1134999476013858856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 774704902110019612) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 123157516910646) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 79790579942186610048679940) (lf 3522845) (lf 91269531746326) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 1135017065582231619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 7895990176750040891422) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474257) (lf 738675560167014408) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 6346382602072256233604) (lf 3211601) (lf 134153572876356) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 7379472327789397770256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 8265042157312772997160) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 16846274670) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657363) (lf 774708756306296856) (lf 9076689898154307928120) (lf 86321931657363)) (node (lf 29140480991253) (lf 774702703086764056) (lf 29140480991253) (lf 29140480991253)) (node (lf 121509793800333) (lf 11677466670) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040935598) (lf 76974940848136) (lf 16040935598) (lf 16040935598)))) (node (node (node (lf 1409392645) (lf 17249042656) (lf 130851279847436) (lf 1409392645)) (node (lf 1286173) (lf 918829992434565166) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 9297969746852769595420) (lf 3825639449) (lf 3825639449)) (node (lf 778315) (lf 112157702848576) (lf 778315) (lf 778315))) (node (node (lf 110511187435657) (lf 3326247) (lf 6789149499130388987926) (lf 110511187435657)) (node (lf 8486322024707362447522) (lf 15033983072) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 516127) (lf 10603724830) (lf 516127) (lf 516127)) (node (lf 1876131) (lf 1098963530357309448) (lf 1876131) (lf 1876131))) (node (node (lf 96216999387275) (lf 3228003) (lf 134155988795496) (lf 96216999387275)) (node (lf 12684992677) (lf 9664200720) (lf 12684992677) (lf 12684992677)) (node (lf 7047094345) (lf 8264925065921484406828) (lf 7047094345) (lf 7047094345)) (node (lf 128108541542568) (lf 828753601303609382) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 6641530511650192507012) (lf 1135014318682636312) (lf 8781541999571487998020) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 810731500105793560) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 138550143057966) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 1153003977105915912) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 129751902421006) (lf 7231862348606289805445)) (node (lf 10551960982613777399822) (lf 963877534721294388) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499755) (lf 8265060165114212745244) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 13422690376) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3424565) (lf 107763145932836) (lf 13624270987)) (node (lf 10920940896786378440740) (lf 5829855753602429288464) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1630403) (lf 138549069316126) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 891797947900542990) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361882121) (lf 3252619) (lf 9076545771971115532324) (lf 44531361882121)) (node (lf 16040452267) (lf 5829873772398985314328) (lf 16040452267) (lf 16040452267)) (node (lf 1044945627757707400) (lf 900814488306450476) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478797) (lf 1130533261190987832) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615582834835) (lf 963859940924637212) (lf 9076843028238220197958) (lf 100615582834835)) (node (lf 1499191) (lf 109961363914776) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 1135006070465888308) (lf 1990867) (lf 1990867)) (node (lf 1135041812513980596) (lf 8560027915313891016712) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10134610055) (lf 3408145) (lf 6789077440436839301140) (lf 10134610055)) (node (lf 1466531) (lf 112161125400640) (lf 1466531) (lf 1466531)) (node (lf 2056371) (lf 7895963155152276619294) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 123159664394326) (lf 16980353229) (lf 16980353229))) (node (node (lf 86321394720907) (lf 3195205) (lf 135251071254566) (lf 86321394720907)) (node (lf 128105521160357) (lf 6715317483540607893520) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369543813) (lf 7379508369780556333096) (lf 15369543813) (lf 15369543813)) (node (lf 7449944167) (lf 11007123492) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3473791) (lf 7305739406784581795878) (lf 1543675923)) (node (lf 11678318736) (lf 7526983234382605828120) (lf 11678318736) (lf 11678318736)) (node (lf 59928551661581) (lf 11543642156) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1071965573368102982) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7895918115861830975622) (lf 963859941058854942) (lf 1153056760509939822) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 1134990677303492632) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 1008905280094470196) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 8560172030501967134728) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1597575) (lf 141304224653533) (lf 1153056753664835592) (lf 1597575)) (node (lf 828746454143238280) (lf 918828892922937388) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655861) (lf 8264916049926136627228) (lf 3825655861) (lf 3825655861)) (node (lf 6510272537) (lf 963870383332311094) (lf 6510272537) (lf 6510272537))) (node (node (lf 79791760605869320014209030) (lf 3490079) (lf 114359276273686) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 13691805772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 810734798640676894) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942032) (lf 1130504670667014152) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 127556637229126) (lf 7527046286980775231620)) (node (lf 59926403964941) (lf 7379481334988652527632) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416071) (lf 9298077839840896450600) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 16510050422) (lf 1908841) (lf 1908841))) (node (node (lf 10537312403) (lf 819744752580083736) (lf 1153035866164822072) (lf 10537312403)) (node (lf 64325255864357) (lf 7895981166252251250712) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 1135002771931004974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 6124958618387998687240) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 6789140486433576091660) (lf 4630683653)) (node (lf 10478164998020038606860) (lf 1008901980485435427) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825541145) (lf 8264961085922410414108) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 917568) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3244331) (lf 9076626829067826954262) (lf 7379382255801213173892)) (node (lf 1384489) (lf 16912769148) (lf 1384489) (lf 1384489)) (node (lf 105015575691422) (lf 109961766567966) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892515) (lf 140747891343368) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911371) (lf 3211625) (lf 134156257230956) (lf 96217938911371)) (node (lf 15906349229) (lf 7527172381168909221904) (lf 15906349229) (lf 15906349229)) (node (lf 114912455614661) (lf 7527082324569524437036) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108407095464) (lf 1130531060959739942) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 30238650343447) (lf 783715955829489692) (lf 8781587035567761784900) (lf 30238650343447)) (node (lf 101716973625493) (lf 810731503327019032) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078722576) (lf 1008901981559586862) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007157) (lf 107761266884616) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 17181032462) (lf 2617319431)) (node (lf 999886538786652302) (lf 1135006070465912884) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11584834534455200006170) (lf 123155772080156) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389402717) (lf 1008916275210747976) (lf 8389402717) (lf 8389402717))) (node (node (lf 15944059559947) (lf 3359035) (lf 129753378816036) (lf 15944059559947)) (node (lf 92919941079177) (lf 6715299469142098378768) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512800755778) (lf 9298167906335885885470) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6778560549) (lf 1107970730014720014) (lf 6778560549) (lf 6778560549))) (node (node (lf 79724190736521) (lf 3219847) (lf 8707691955289546227748) (lf 79724190736521)) (node (lf 12819226767) (lf 7379400274593406222360) (lf 12819226767) (lf 12819226767)) (node (lf 12175328511995280900106) (lf 1008900880973955116) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930637) (lf 1130538758749208632) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118208171548823) (lf 1134996726765027356) (lf 1153056757825585222) (lf 118208171548823)) (node (lf 65424767508519) (lf 7896125281440327368728) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443400389) (lf 112162266251316) (lf 16443400389) (lf 16443400389)) (node (lf 974935) (lf 7305658325498614562824) (lf 974935) (lf 974935)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 101165002326036) (lf 13355901063)) (node (lf 55528894308389) (lf 1597504) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224227824150015983770) (lf 6641602572536254922782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 138553498501216) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 3342661) (lf 114361557975096) (lf 112710479093899)) (node (lf 15637749897) (lf 6420178585559972954128) (lf 15637749897) (lf 15637749897)) (node (lf 12027664485213765386246) (lf 819747495453573160) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 16845832248) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013723795) (lf 10939662403) (lf 7674728331454972461094) (lf 12013723795)) (node (lf 3557187603) (lf 6346436649659320827928) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947084) (lf 9298122878036193493036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 1130537660848177232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7896026205551422750854) (lf 1134996726899245086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 711654507326717980) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839052823) (lf 918834384642506806) (lf 5839052823) (lf 5839052823)) (node (lf 974905) (lf 1153029265873731592) (lf 974905) (lf 974905)))))) (node (node (node (node (node (lf 548871) (lf 1693418338862825528) (lf 8560226073697495678984) (lf 548871)) (node (lf 31337759301641) (lf 900812289282998307) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1135007169977516086) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 22541129293831) (lf 3277079) (lf 134150351650836) (lf 22541129293831)) (node (lf 88255274378863047984037892) (lf 13422362659) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 7895981169550786134046) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 1135030259722092640) (lf 778271) (lf 778271))) (node (node (lf 95118293082253) (lf 3293511) (lf 135252279214136) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 86871082516496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118210990497927) (lf 900812289283194920) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 13959913552) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 1008895936393117712) (lf 1153051258119880742) (lf 29139004497941)) (node (lf 12148170899) (lf 7379454317788934766616) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 7896017207143898185774) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211047) (lf 1130538761970434152) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1597587) (lf 7986864223) (lf 91268860657676) (lf 1597587)) (node (lf 101165338624136) (lf 1008900885470511148) (lf 101165338624136) (lf 101165338624136)) (node (lf 3825655849) (lf 8264925057125391384604) (lf 3825655849) (lf 3825655849)) (node (lf 6510157849) (lf 13422362688) (lf 6510157849) (lf 6510157849))) (node (node (lf 110511187370119) (lf 3260709) (lf 17181098006) (lf 110511187370119)) (node (lf 88859811084653856798556166) (lf 1135019264605519939) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 8264952079822667284510) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 936833943771676680) (lf 827427) (lf 827427))) (node (node (lf 25840603766799) (lf 3408225) (lf 127557308317776) (lf 25840603766799)) (node (lf 11068532865973856059428) (lf 7527082309176361648144) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259986953) (lf 963862686750916648) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 828752501791981604) (lf 7584161833) (lf 7584161833))) (node (node (lf 99516071190661) (lf 10201096216) (lf 1153051259327840312) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 7527055291976643887128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 112161863598126) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792527921232) (lf 1153002877594271752) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 13221568645) (lf 3260675) (lf 82472901722126) (lf 13221568645)) (node (lf 990878240020267148) (lf 98966985769012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 833265998702641304) (lf 1134992876326354972) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827019) (lf 123152819290176) (lf 1827019) (lf 1827019))) (node (node (lf 1138699) (lf 3457325) (lf 8560181045397803286550) (lf 1138699)) (node (lf 57728185999399) (lf 1135024762163740707) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223028280) (lf 7896125284738862252062) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 936833944040112140) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908618) (lf 3244399) (lf 17181818990) (lf 783713206245908618)) (node (lf 25841409253391) (lf 9298077826646756917264) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 9297969755648862617644) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 140748629696550) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371463) (lf 918823944650850332) (lf 9076870048736472842308) (lf 47830836371463)) (node (lf 134702322458773) (lf 8264961083723387158552) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 8264961099116549947444) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101522781798452) (lf 130851011411976) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 7674674275065304383502) (lf 2617434119)) (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 2056381) (lf 9298122869240100470812) (lf 2056381) (lf 2056381)) (node (lf 1843421) (lf 13691125836) (lf 1843421) (lf 1843421))) (node (node (lf 42333143965709) (lf 3408193) (lf 101166210285606) (lf 42333143965709)) (node (lf 101716168335497) (lf 7895891089861657165840) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758963909) (lf 774711502401011752) (lf 13758963909) (lf 13758963909)) (node (lf 16443613413) (lf 10403102742) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026940559) (lf 3473789) (lf 9076680879959936892964) (lf 14026940559)) (node (lf 11745468561) (lf 702645112269930520) (lf 11745468561) (lf 11745468561)) (node (lf 1679437) (lf 9298059827641410191404) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 936856485035114564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 878301993499017246) (lf 1153051262549065832) (lf 118208171532435)) (node (lf 65424633159703) (lf 10201464856) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443285653) (lf 117659824472116) (lf 16443285653) (lf 16443285653)) (node (lf 135805189939383) (lf 7231952413996934955016) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 8781695088973470040072) (lf 1138821)) (node (lf 1677893641) (lf 1008898681950502947) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 92369446043676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 7896125297933001785398) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 40133852274697) (lf 3440925) (lf 1153022669609173012) (lf 40133852274697)) (node (lf 95119098552453) (lf 963880284506996808) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094009373) (lf 783713200876404766) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 698140414741495816) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 3457357) (lf 127556503011396) (lf 112710479093893)) (node (lf 11745452171) (lf 92368640737296) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 92366493450280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 16846258284) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836931263069331474) (lf 878287699444989976) (lf 1153029269094957112) (lf 10182836931263069331474)) (node (lf 8929043885775664726162) (lf 6420241640352802766872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 7896026214343152943150) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935654) (lf 1099009161364930670) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 1409359877) (lf 210014103650366) (lf 114358605185036) (lf 1409359877)) (node (lf 1302683) (lf 1135001675037114412) (lf 1302683) (lf 1302683)) (node (lf 4362543157) (lf 7896017197248293535772) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 13690830912) (lf 778333) (lf 778333))) (node (node (lf 110511187370117) (lf 3211559) (lf 8560027923010472411158) (lf 110511187370117)) (node (lf 100617059360903) (lf 14362894422) (lf 100617059360903) (lf 100617059360903)) (node (lf 516151) (lf 8264961087021922041886) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 1130533257969762312) (lf 1925349) (lf 1925349))) (node (node (lf 9961448974183116652550) (lf 3539297) (lf 17181573200) (lf 9961448974183116652550)) (node (lf 11611234469) (lf 9297969740255699828752) (lf 11611234469) (lf 11611234469)) (node (lf 7047028805) (lf 7379481350381815316524) (lf 7047028805) (lf 7047028805)) (node (lf 128108608430249) (lf 1098968479434702884) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10537312389) (lf 89620399128600) (lf 1153056756886061112) (lf 10537312389)) (node (lf 134702591025331) (lf 783709905562746904) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418129) (lf 117659421818926) (lf 62127843418129) (lf 62127843418129)) (node (lf 7718199347) (lf 6789077433839769534472) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 108861181181966) (lf 11074183301)) (node (lf 1302559) (lf 12080144436) (lf 1302559) (lf 1302559)) (node (lf 101716906541208) (lf 9298059818845317169180) (lf 101716906541208) (lf 101716906541208)) (node (lf 2056403) (lf 7896125307828606435400) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 3195187) (lf 1153051257046138902) (lf 11476770955)) (node (lf 57727112224777) (lf 123152819290147) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 117658348077086) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 698140415144149006) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 3457393) (lf 6789149506826970382372) (lf 9346855575561)) (node (lf 11142328850567594852390) (lf 138548129792016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035209) (lf 8264961094718503436332) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 1130517868027969592) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 10469531676) (lf 1153035867104346182) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 1008889885857677336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 963869282075672628) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549861) (lf 6125057697579801018376) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 8781695092272004923406) (lf 10134560903)) (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 2056383) (lf 7379454321087469649950) (lf 2056383) (lf 2056383)) (node (lf 1810637) (lf 9298122895628379537484) (lf 1810637) (lf 1810637))) (node (node (lf 42334217805837) (lf 3522881) (lf 129753513033766) (lf 42334217805837)) (node (lf 11342749833) (lf 6198808649475800924176) (lf 11342749833) (lf 11342749833)) (node (lf 13490495621) (lf 9297942731852075089960) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 1130512368188047382) (lf 16443547813) (lf 16443547813))) (node (node (lf 14026940553) (lf 3383707) (lf 1153049058962374692) (lf 14026940553)) (node (lf 11678351528) (lf 6420178589958019465240) (lf 11678351528) (lf 11678351528)) (node (lf 44535388872717) (lf 9298077842039919706156) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1130517868967493702) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782210711) (lf 10940039198) (lf 1153055660595642472) (lf 118209782210711)) (node (lf 101717107957911) (lf 9298122867041077215256) (lf 101717107957911) (lf 101717107957911)) (node (lf 134154513055892) (lf 8265105214304626065460) (lf 134154513055892) (lf 134154513055892)) (node (lf 1112522164304265398) (lf 1153022668803866632) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138823) (lf 14020088509751603462204) (lf 1153051256106614792) (lf 1138823)) (node (lf 101715094462613) (lf 783720904101576748) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 7527046286976412385308) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 12214730806) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 101165136543766) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 1135017070347386952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058205) (lf 8264925058224903012382) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 747682759421771784) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7526974222789667537028) (lf 3244369) (lf 135253084520516) (lf 7526974222789667537028)) (node (lf 1417261) (lf 94567664025616) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 900812291967615016) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 16375832692) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 783715955561054232) (lf 1153030368606601272) (lf 99516071190675)) (node (lf 64324987412517) (lf 7379472332187444281368) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 963865983540789294) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040902830) (lf 8559919828922833928200) (lf 16040902830) (lf 16040902830)))) (node (node (node (lf 2483134469) (lf 17249042656) (lf 134149814779916) (lf 2483134469)) (node (lf 10478020865789331144716) (lf 11678277678) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953443865) (lf 819740898383806492) (lf 35737953443865) (lf 35737953443865)) (node (lf 778267) (lf 1135019264605519936) (lf 778267) (lf 778267))) (node (node (lf 110512261177481) (lf 3375401) (lf 8560036930209727168534) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 1335408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 963857187447767070) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130537656016338952) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 3309923) (lf 135255500439656) (lf 87420906365063)) (node (lf 11611185293) (lf 1008885487811166224) (lf 11611185293) (lf 11611185293)) (node (lf 5436416009) (lf 9297942734051098345516) (lf 5436416009) (lf 5436416009)) (node (lf 1049465172316979368) (lf 1130504672680280102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 734173611149213724) (lf 9076689904751377694788) (lf 1237015)) (node (lf 103916265447589) (lf 7379508360984463310872) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192721) (lf 8265105211006091182126) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 90169080578056) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1105927) (lf 3547567) (lf 130851414065166) (lf 1105927)) (node (lf 105014031999119) (lf 1008905283517022260) (lf 105014031999119) (lf 105014031999119)) (node (lf 516147) (lf 918820093407363100) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 138551887888456) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624500363) (lf 3359031) (lf 108862657576996) (lf 13624500363)) (node (lf 10920940896786378440712) (lf 6198790635077291409424) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1663171) (lf 963857189192777758) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 936833944174329870) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225023080250851340) (lf 3424633) (lf 1153012775078117412) (lf 1225023080250851340)) (node (lf 12819226791) (lf 6198808653873847435288) (lf 12819226791) (lf 12819226791)) (node (lf 1044949476249747592) (lf 918828887084367916) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792478765) (lf 1071957876786708536) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118207768879251) (lf 963877533110681628) (lf 1153049061244076102) (lf 118207768879251)) (node (lf 31339772796967) (lf 7896107267041817853976) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 109963242962996) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 9076536749378697986056) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 1153003977911222292) (lf 11208351879)) (node (lf 1351717) (lf 524323) (lf 1351717) (lf 1351717)) (node (lf 1400987) (lf 8264898036627138740254) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 14362214486) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743115) (lf 3227973) (lf 17181229094) (lf 95117487743115)) (node (lf 128104447385737) (lf 85771570872336) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 8264952085320225423400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 16845668388) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3506559) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 11544101008) (lf 86871619387416) (lf 11544101008) (lf 11544101008)) (node (lf 100344827939109294114947140) (lf 138550008840236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1107994370387132486) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026205551489900690) (lf 963877533244899358) (lf 1153056760912593012) (lf 7896026205551489900690)) (node (lf 135802505339063) (lf 6198817663272125448220) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839151175) (lf 9298167918430513791028) (lf 5839151175) (lf 5839151175)) (node (lf 7986913337) (lf 8707745983091911983112) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1204363) (lf 9445872513900345131228) (lf 78074720927756) (lf 1204363)) (node (lf 84122707067016) (lf 11544059948) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953558569) (lf 774704905331245084) (lf 35737953558569) (lf 35737953558569)) (node (lf 712777) (lf 9298122883533751631926) (lf 712777) (lf 712777))) (node (node (lf 79791760605869320014209028) (lf 3522847) (lf 127553416003606) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 963882481382768716) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 7379508364282998194206) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668560) (lf 882790748243132424) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7527046286980976582788) (lf 3391835) (lf 129755660517446) (lf 7527046286980976582788)) (node (lf 33538124849165) (lf 95667175669776) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874311) (lf 117659019165736) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274537) (lf 16846340214) (lf 7047274537) (lf 7047274537))) (node (node (lf 12147925139) (lf 107212584779800) (lf 8707908139066776682552) (lf 12147925139)) (node (lf 64325255864341) (lf 8264916047727113371672) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 7527172397661583638574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695761) (lf 7305550239107557474312) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 8560027917512914272268) (lf 4630814725)) (node (lf 85837127663780156267462668) (lf 1008901984982138926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974313) (lf 9297978754052024352796) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 16912449600) (lf 1810635) (lf 1810635))) (node (node (lf 7379454313395251101828) (lf 3309867) (lf 1153022669743390742) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 16912449603) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 7896107270340352737310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 698136016963354636) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911367) (lf 3342697) (lf 135255768875116) (lf 96217938911367)) (node (lf 15906218125) (lf 109960827043856) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147973) (lf 98967589650476) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1071947981182058534) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 810737553593761820) (lf 9002947964452679057476) (lf 47830836387863)) (node (lf 134702591025317) (lf 9297969744653746339864) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 9298167915131978907694) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566579) (lf 108860778528776) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 6125057700878335901710) (lf 4764803079)) (node (lf 999903581552459926) (lf 100059853537315) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 10469900316) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 9298167929425630068808) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957888523) (lf 3391803) (lf 130852890460196) (lf 24740957888523)) (node (lf 128104447402149) (lf 684626312492679184) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953832472922519257092) (lf 1134993975838375966) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709733) (lf 828747553519894548) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956877) (lf 3375485) (lf 9076626836764408348708) (lf 9731956877)) (node (lf 16040583343) (lf 7526974227183351070744) (lf 16040583343) (lf 16040583343)) (node (lf 15772262603) (lf 94565516705836) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 140749837656120) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615582834823) (lf 774708756708950046) (lf 1153049061915164752) (lf 100615582834823)) (node (lf 65424767508503) (lf 8265060162915189489688) (lf 65424767508503) (lf 65424767508503)) (node (lf 14161584277) (lf 7896125296833490157620) (lf 14161584277) (lf 14161584277)) (node (lf 974903) (lf 7674593206973476683784) (lf 974903) (lf 974903)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 107762072190996) (lf 13356032135)) (node (lf 29140078338053) (lf 117653516058659) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548349) (lf 774706001621647390) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 16912449648) (lf 794719) (lf 794719))) (node (node (lf 112711552835723) (lf 3162439) (lf 127555697705016) (lf 112711552835723)) (node (lf 8560118005452542083208) (lf 6641539514444890226704) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736542807803314182) (lf 7379517376979811090472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 13154607172) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 734170311808974864) (lf 8560181054193896308774) (lf 14161207443)) (node (lf 7717953587) (lf 6420223625954293252120) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114897932) (lf 1008900882047959084) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930401964) (lf 1130538760359821392) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1253401) (lf 1134993975838007326) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 7379409283991684235292) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667543) (lf 12214337590) (lf 7986667543) (lf 7986667543)) (node (lf 958569) (lf 7674737322161552801800) (lf 958569) (lf 958569)))))) (node (node (node (node (node (lf 155659) (lf 2072827) (lf 8781587002582412951560) (lf 155659)) (node (lf 1677910025) (lf 900812295390167080) (lf 1677910025) (lf 1677910025)) (node (lf 7010591510958326464662) (lf 711654510547943452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 109963377180726) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 40133315338247) (lf 3293463) (lf 135249863294996) (lf 40133315338247)) (node (lf 88255274414891845003001860) (lf 13423108168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 8264916051025648255006) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 698134917183275016) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479126669) (lf 3342663) (lf 17181376568) (lf 112710479126669)) (node (lf 11745468587) (lf 8264852992934283558928) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 918826688061112360) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 15570526312) (lf 16577798375) (lf 16577798375))) (node (node (lf 29138736029701) (lf 1008913528579162128) (lf 9076870032243798425638) (lf 29138736029701)) (node (lf 16308936883) (lf 7527028270378879615000) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 8264952088618760306734) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 140753058881640) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 7158066364012550996100) (lf 210014640652382) (lf 101164465455116) (lf 7158066364012550996100)) (node (lf 237595) (lf 94565516541987) (lf 237595) (lf 237595)) (node (lf 3825655833) (lf 810733699129049116) (lf 3825655833) (lf 3825655833)) (node (lf 794649) (lf 963880277192015936) (lf 794649) (lf 794649))) (node (node (lf 110512261111943) (lf 3309861) (lf 6125057705276382412822) (lf 110512261111943)) (node (lf 88859811120682653817520134) (lf 14362001443) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 532543) (lf 810734801861902366) (lf 532543) (lf 532543)) (node (lf 843843) (lf 1130517864806744072) (lf 843843) (lf 843843))) (node (node (lf 25840603750411) (lf 3473761) (lf 130855843250256) (lf 25840603750411)) (node (lf 11068532857727317475340) (lf 98965710602256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436416069) (lf 1008898683024703528) (lf 5436416069) (lf 5436416069)) (node (lf 62129453998121) (lf 882795697320525860) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268876933) (lf 13087473688) (lf 9076870042139403075640) (lf 10268876933)) (node (lf 93091568025198314593222676) (lf 95667712540696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418185) (lf 7896125293534955274286) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986913395) (lf 82472499068936) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 7674521152677973508110) (lf 10000375941)) (node (lf 990895282651873428) (lf 107214463828020) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717040857256) (lf 109961632350236) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056415) (lf 1135030259721961536) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3359023) (lf 1153030366324899862) (lf 1006739467)) (node (lf 57727112241161) (lf 1135024764781297750) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223011896) (lf 8265060166213724373022) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 1044920335097200652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206245908614) (lf 3285391) (lf 135256305746036) (lf 783713206245908614)) (node (lf 61026049810471) (lf 117657408552976) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 819749694476828716) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 882806692436803640) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 918841536836894748) (lf 1153052359644790852) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 900803493190172696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912656949392) (lf 900818886352961588) (lf 114912656949392) (lf 114912656949392)) (node (lf 16980549875) (lf 134149546344456) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 1153022669206519822) (lf 4764917767)) (node (lf 319523) (lf 963870386754863158) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 1008892085954936860) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 138552156323916) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217707533) (lf 3440961) (lf 108862791794726) (lf 42334217707533)) (node (lf 128105521160359) (lf 684626315713904656) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 9297933724652820332584) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 738672804676984854) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940489) (lf 3506557) (lf 8560181053094384680996) (lf 9731940489)) (node (lf 11745435793) (lf 9297861658262689251352) (lf 11745435793) (lf 11745435793)) (node (lf 44535388921925) (lf 112161729380396) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 1130517868833275972) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782145171) (lf 89620801388574) (lf 9076870068527682142312) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 138548666662936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184259268) (lf 123157382692916) (lf 134155184259268) (lf 134155184259268)) (node (lf 135805928259798) (lf 7674674271766769500168) (lf 135805928259798) (lf 135805928259798))))) (node (node (node (node (lf 1204357) (lf 1711436585663037500) (lf 9076842994153359736840) (lf 1204357)) (node (lf 3825410069) (lf 1008913530189774888) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 8264898035527627112476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 8265060179407863906358) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 40134926016521) (lf 3473693) (lf 1153051256911921172) (lf 40134926016521)) (node (lf 99517145063557) (lf 109962102440008) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107757) (lf 7379481342685233922078) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 10402988040) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552835717) (lf 3490125) (lf 129755526299716) (lf 112711552835717)) (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 109962437656616) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 15972810779) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182836929063844724740) (lf 734173610880778264) (lf 8560181064089500958776) (lf 10182836929063844724740)) (node (lf 1482805) (lf 6641602569237720039448) (lf 1482805) (lf 1482805)) (node (lf 130306155323533) (lf 8264961095818015064110) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 1108016360619688046) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2483101701) (lf 17249042656) (lf 127552744914956) (lf 2483101701)) (node (lf 1269907) (lf 810743601377476654) (lf 1269907) (lf 1269907)) (node (lf 31339638497305) (lf 8264952078723155656732) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 963882476215304256) (lf 761931) (lf 761931))) (node (node (lf 110512261111941) (lf 3227943) (lf 8781388851895389683734) (lf 110512261111941)) (node (lf 127005875364007) (lf 15033720928) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 9297978755151535980574) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 1071941932593037320) (lf 1990885) (lf 1990885))) (node (node (lf 9961448981879698046982) (lf 3162467) (lf 129757942218856) (lf 9961448981879698046982)) (node (lf 11611234445) (lf 100065222246416) (lf 11611234445) (lf 11611234445)) (node (lf 4899512329) (lf 95669054717996) (lf 4899512329) (lf 4899512329)) (node (lf 128108474212521) (lf 1107975678689460260) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12147990677) (lf 1134996726496591896) (lf 7674737355146901635140) (lf 12147990677)) (node (lf 99517816152213) (lf 9297942723055982067736) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 123156980039726) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 7231799291609604079624) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 114358739402766) (lf 13221666949)) (node (lf 10551960965571011592206) (lf 963869282075574307) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516157) (lf 112160655638556) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 117661166649416) (lf 1728667) (lf 1728667))) (node (node (lf 13624254603) (lf 3277107) (lf 91270471270436) (lf 13624254603)) (node (lf 57728185999369) (lf 123152819290179) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 123155906297886) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 10403037198) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 3482023) (lf 7305658340891777351716) (lf 44531361898509)) (node (lf 11142328850567594852366) (lf 1008885488885170192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249747652) (lf 819749697698054188) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930667) (lf 1044936279022436408) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84023517546408279848181766) (lf 13087506460) (lf 8707908146763358076998) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 83570400428056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1008905279020466228) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 6789140484234552836104) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208302727) (lf 3293455) (lf 1153052356020912142) (lf 11208302727)) (node (lf 1368227) (lf 1135007172595253302) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 7527028273677414498334) (lf 1466539) (lf 1466539)) (node (lf 2072797) (lf 1008918474234003532) (lf 2072797) (lf 2072797))) (node (node (lf 81000833945388945089052676) (lf 3547567) (lf 130853024677926) (lf 81000833945388945089052676)) (node (lf 15637749925) (lf 6420169578360718196752) (lf 15637749925) (lf 15637749925)) (node (lf 15369609413) (lf 6715425583125804515368) (lf 15369609413) (lf 15369609413)) (node (lf 15369543845) (lf 1071941933532561430) (lf 15369543845) (lf 15369543845))) (node (node (lf 936828446616682632) (lf 3408255) (lf 1153051257985663012) (lf 936828446616682632)) (node (lf 95669055717520) (lf 6641539518842936737816) (lf 95669055717520) (lf 95669055717520)) (node (lf 59929625501773) (lf 117659287601196) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104127590605) (lf 1044943975603830854) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145159) (lf 10603749406) (lf 1153056760107286632) (lf 118209782145159)) (node (lf 135802102669491) (lf 1008889886931681304) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269451923604) (lf 963869283820683316) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 135805122822326) (lf 7305793433487435923464) (lf 135805122822326) (lf 135805122822326))))) (node (node (node (node (lf 1204359) (lf 141304224719085) (lf 9076870015751124008968) (lf 1204359)) (node (lf 101715094462601) (lf 810742501865848876) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813353) (lf 94568469331996) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272585) (lf 138550679928886) (lf 6510272585) (lf 6510272585))) (node (node (lf 79791760605864921497911300) (lf 3408159) (lf 107762206408726) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 13690830883) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091061) (lf 783713204097630238) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 1130494775062216712) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046280383705464964) (lf 3211609) (lf 17181474884) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8264916043329066860560) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 112161460944936) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 16846323828) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876947) (lf 810737553325326360) (lf 8560226100085774745656) (lf 10268876947)) (node (lf 64324987412501) (lf 7527046284777389129752) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132676) (lf 1008901980485582894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946281) (lf 78074452492296) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630618117) (lf 2105568) (lf 135249326424076) (lf 4630618117)) (node (lf 10478164980977407000588) (lf 11677491246) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543145) (lf 100066027552796) (lf 4362543145) (lf 4362543145)) (node (lf 12765570287955020955674) (lf 14362001472) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110512261243017) (lf 3424553) (lf 7305739397988488773654) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 917571) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 1008893184392560670) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1107970729612066824) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387271) (lf 3342691) (lf 17181769832) (lf 96216999387271)) (node (lf 15906218149) (lf 79172353916944) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874249) (lf 810742495222071340) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 1130512369261789222) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 17044108140563) (lf 878288799225069596) (lf 1153030369411907652) (lf 17044108140563)) (node (lf 103916265447573) (lf 98966247473176) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632368042000) (lf 963865985285799982) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880243) (lf 91268592222216) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 134149948997646) (lf 1006706695)) (node (lf 122606218043535) (lf 98966986162228) (lf 122606218043535) (lf 122606218043535)) (node (lf 516139) (lf 9298077833243826683932) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 963880278936961096) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 114360215797796) (lf 7453250302387237781643)) (node (lf 10920940896786378424328) (lf 6420151563962208682000) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1728707) (lf 9298122870339612098590) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1044920335231418382) (lf 7852564549) (lf 7852564549))) (node (node (lf 1225023080250851336) (lf 3449251) (lf 7305739405685070168100) (lf 1225023080250851336)) (node (lf 11745419407) (lf 6346382606463792283672) (lf 11745419407) (lf 11745419407)) (node (lf 1044949476249731208) (lf 11543248940) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129722662989) (lf 1130534360702631992) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 87421443301511) (lf 1008895937198424092) (lf 9076870049835984470086) (lf 87421443301511)) (node (lf 34638441930791) (lf 900803495874592792) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309215443) (lf 7896107282434980642868) (lf 16309215443) (lf 16309215443)) (node (lf 974963) (lf 1153011673687425032) (lf 974963) (lf 974963)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 90169885884436) (lf 13355835527)) (node (lf 29140078370853) (lf 1335360) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056363) (lf 756691606333358110) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 138552827412566) (lf 16980353181) (lf 16980353181))) (node (node (lf 112709673787531) (lf 3260741) (lf 107764488110136) (lf 112709673787531)) (node (lf 12416524425) (lf 9297861653864642740240) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 810740299420041256) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 11141341222) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 3539327) (lf 9076626837863919976486) (lf 12013707411)) (node (lf 1466419) (lf 7895918115857467949080) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 8265105209906579554348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598604) (lf 1044949473161969744) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026202252887867526) (lf 1008895937332641822) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 6346391615862070296604) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054855) (lf 1135006070466281524) (lf 6376054855) (lf 6376054855)) (node (lf 974953) (lf 8781532959386884407304) (lf 974953) (lf 974953))))) (node (node (node (node (lf 1335435) (lf 9445872513900345000124) (lf 81373255860236) (lf 1335435)) (node (lf 101165338640532) (lf 13087637548) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558553) (lf 9297933718055750565916) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839069209) (lf 1008906379606097974) (lf 5839069209) (lf 5839069209))) (node (node (lf 84122371432583) (lf 3178789) (lf 129752439291926) (lf 84122371432583)) (node (lf 30239724216359) (lf 1008918477656555596) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 7527082316872943042590) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1130511267736879112) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1171471) (lf 3539291) (lf 130855172161606) (lf 1171471)) (node (lf 59927477723173) (lf 9297942718657935556624) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 123156577386536) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161893) (lf 2097307) (lf 7584161893) (lf 7584161893))) (node (node (lf 86321931657349) (lf 918823944382414872) (lf 9003056044246666379320) (lf 86321931657349)) (node (lf 64324987297813) (lf 9297933715856727310360) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 109962840309806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171752) (lf 8559928836122088685576) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 1153022669072302092) (lf 9463472261)) (node (lf 103914386137229) (lf 95668451278894) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107974297) (lf 10469507100) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1008923970718318656) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793297612932) (lf 3375405) (lf 7305793441184017317910) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 900806794409476126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 10403020812) (lf 1925315) (lf 1925315))) (node (node (lf 6420178585566483398790) (lf 3178861) (lf 17181802604) (lf 6420178585566483398790)) (node (lf 130303739076749) (lf 8265042144118633463824) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 7896017206044386557996) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 1098969578946330662) (lf 7315742763) (lf 7315742763))) (node (node (lf 47832447000599) (lf 819744752848519196) (lf 1153035866970128452) (lf 47832447000599)) (node (lf 134702591025301) (lf 819738699360550936) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912724066449) (lf 1135002771931398190) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415221) (lf 114358336749576) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 6789140487533087719438) (lf 1543626759)) (node (lf 999903581552459918) (lf 100066497396790) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 138548935098396) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1135017065582559304) (lf 8389369933) (lf 8389369933))) (node (node (lf 24740152582149) (lf 3522875) (lf 134151425392676) (lf 24740152582149)) (node (lf 12416524455) (lf 7379382255796850196496) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 7379472340983537303592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130504671472320532) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059469) (lf 3391869) (lf 1153022670682914852) (lf 114908697059469)) (node (lf 16040452239) (lf 85772107743256) (lf 16040452239) (lf 16040452239)) (node (lf 13758980235) (lf 1135001672419377196) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 140754334187576) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879239) (lf 783715955963707422) (lf 1153051260938453072) (lf 118207768879239)) (node (lf 30239992635415) (lf 9298077831044803428376) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443400341) (lf 8265060178308352278580) (lf 16443400341) (lf 16443400341)) (node (lf 7986667575) (lf 8560036922513145774088) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 108861583835156) (lf 7305658333200028598407)) (node (lf 55528894341157) (lf 10939662400) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 7379472335485979164702) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1008923971792142422) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720901) (lf 3211591) (lf 129754720993336) (lf 86321394720901)) (node (lf 1400875) (lf 711647910256951312) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 100066832859176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 16845930564) (lf 7986798663) (lf 7986798663))) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 8560226090190170095654) (lf 7748434236364146507923)) (node (lf 7717937171) (lf 6641584554839210524696) (lf 7717937171) (lf 7717937171)) (node (lf 114912724082885) (lf 9298167914032467279916) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 1071984265065775208) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13745439023113) (lf 774711505823563816) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 963870381587300406) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 8560181037701221892104) (lf 7852597305) (lf 7852597305)))))))
set_option maxRecDepth 524288 in
private def p36952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16402d805700aa134c0428ee5208a424c1ab8717028e143c95a868b096e0972042c15300b6015c02a8085209e43a41ab871726024be4892880321f502160428083010e052c02d805700aa4bbc38b92f925e24c14980930320a14bc638b92f906ae4bc4981c80320954be61379302a5e309bc38b835720a2150417192f125f14c1695a871709a6051c0f6850ea6070b7c1fb82b6a5e34bc415b45e18bb6178432a530184de1c2c17182b4a5ff1b7c39952fd871611ea97dc66d0b394be626985410e12143297bc48509854bd618a8370a5e705d40fb52f183c22e12977c05525be43ac26992f10a1e1c4c97752f180aa4b7c875860b25df1fdc87952ed8a764b42975c4d104da014401352e98ba21952973c53d25b921ee4ad887aa5cb1bbc02884f4a5c7256c45052e1882a2dfa96fc54125bb1c2496848a982ee11ea425c84b11514b6e01380d78462035a96cc35506a211ea48cc94712314b5e06981408a13134c28452d189a6142a44ec4d325a1215644e868f10aa24b2963c01d03f522569638894a5ab00740f852d38e821e32968c7170a154b3e38a82b6a59b09bc15c52cb82ea07c2904c66b24114b2624c8246a58f25b449152c5835a066c01352c3832e069c01352c18d7a1f4a123c671048d4afe33685e8a57b1c4c95dc4d30a1d4ae6952868ea56f134c38b850ea56b09bc38b82b8a567199c2de859890cb254c432487f928e21fa4a0c95312814ac63338598a55f201c41052ad92b623ca955c717056d4aa693b8924a54f258446052a592be249291dc22b247523e647c8921114d4a8e479895b122d482e33a920a911b234c4ab888ca47719dc9515235845a08c40a048258b8216f4348923b104a394c3338831246a08b49525235a46a2cf2952c80704ba097c03981430abe032c32a83710eea4a0c2ed859ea547127412452a18f82122c408529f8e821de294ed211105525ae4b587a0a5371c1c39852998dbe1f4c35b8730a52f1aac3f4473b8ffa200487e47398e721aac39d5295a206200c899529384ee4342948c6b70d7a1e32947c6ab0d5a1e32946c89112cd4a2e38687e892d725ac4b68948a5131c1439c494da4c21d744b287a110a321444a65261891a4982943d21112b949f64b788b792be22ae244927c904b20c42de86910cce2094455822b188d22ae4038c47093a092426285830b1e19542ef88229117104442bc46f06c12136138827308f520962de88251c4920f694384c0904b168c33386910b7a170491d8831107a22ac40c88170b4620f442b8375060e394c2418b3d1a1e129c21b87250986239447388e9109a213c428888b116e255443a894d100a1e8c3ed87dd104a393c703928901b20d0413a82d7011605345e99219248a32ea944c227046a05640c08081041a2f4c0f0821c90af168c1b18d610906089c59e80e3094e130c47188e511d2215c426885112d6222c43a8235047605640c0862d010208344158bd30fba08942208e06a50f483441648ab86864a0c1ba8b3d1ac2201c2b280e3206a16342c79113104644ec3698497115644cc17c9103085a3752455c4c90576200c88182df05ee43c47e382670dee016c01882a509be22ac4ac88f0907b1ff43dd9283250a201c94383751002113c87e88e905be0bdc175885121d63f0486c8875129a1b6441e8e530f4a1e8c3a68781104611841b0483d805e016c1338343023e0d7c89886fd054a22ac41e8859113e025c14280e302a94a1e3dd9283100e0dd417182f90fe64a2438387310d5a1abc36e878d1046117c2308463250e0d82944c80122094a1e3f387e9080e07b40f786050282157c32a528585760dd2941c80709361dd441152818e4a1e8a93fc06b017a00340a0527d8cc61f04408527b90a221d40aa527991ca49de4b0888aa4eb495c25f487791d60554429c85310ed49ce24284811ac949c609e825ea4df05f412e526d91ca23464b088d0a4d7135426b8654a4d30de41d25267821e0a441a0521ba4361e92932c81103021eec2f55263890a12943ae9258a4c3198c3ae8812a4bf0e0c92ec307092611ea92dc2270cc608e292cc42d0f8212fc407925792be239292ac439085a2ed2929c49524a30684262524f89260d04926c28b06e5492e2208222a493198c408524783520892922c22d03b20972921c2f906e5490636f8730a47f227c91ec959115548ee2e085bd167a127c712923b096e12e47298d9f1c0e1e1c3ee8421246e20a291dc49f1ca648d425a8cbb1c0e1a1491cc7dd084220ac91bd20d089d48d60a287931976367c3cac1250f0e41523c9c7930d6a1e520a2c145002a051a919c977246312fc476c85511d948be3c387dd105124be41e892f0d5148b625c8370a457110405181dd044548a64169227869e25cc465c94f119548963c392238d0a20b2463c96d118d48860ba8026a43f08b412f521d8ba217aa90dc94b12bf25844af5219845212942618253242f238c90ac96d1129484e4ba889b9256226a908c96d12d5483e261920d92d625b4471520b84560444904c4990491481e25192058906089c26180e311d608ec448c8531121480e11380e30476131e0aa888b12c221ca123c22b0346091a262c22b048d113e263844f09894806113865d090608e28ffc2290cfe129412851fd816e08928fdc55d0b2d47e620f84a1098947de3a584750ca9) (ReplayFast.packedGroup 6 0x4ada2f1c5e327015166133834b0549515e26484e0854f099c153545585be0fdc225545387f61faaa28c14d012d1a8e351872aa55709bc955544f805a083404c544d8bf613fa955c3f72555512e0678654a89301dc95d544787a61faa9eec71527b951163d794438e2a1f9aa20c7430ca924f642f893d0e5550fe49e885ea87b23cc04c543b82e6080c0e654278432509aa1cd33f01254fd630393f4a86f22cc35488e1126d50d628892d0a867134c03d860b0a1950c633685eaa85f0bec39a542d800e04b2a15c7090a17134c038850a90d32564434494592a62512a14c01d0291509e02080be91b725b446d845aa7bf1c249ef5425a78605ba1b5c34306d5508ea0693f2a843506c04a541f8dba026aa0ec6a12699506e42f88e1120e13ee26584fa839f04940e754198f5e1fa2a0bc4d30e121514285541584de4aaaa09d3ad025917c610980be8bdb17b431d85f0a8231c0c03484cb084e18849e5890509fd503e1a5934d281b04b44368900a81719c412254098dbe4faaa03c64b0c8a1832a02c70b05d2152c9f25403807605cc27081cd11e222064ac8880a7f3134402593f8a8030efc22643b7876e0eac23d53ff8e7a1d9a9fec35726014fee35c86bb004d4efe1a18142a763132c1f293b1279624169df8904a7f3165427a53f78b26161c32a53df8dc24f7a9fac6010ca94fce37d934ca7e3017437f53ef8f6611ea201c3ff080611ea198c33b066124c64ad89310d514fb636e82bb27d71c1c39953e984de0ada9f3c7090a7a4f963708736a7c723cc04a53e1819605740a15351812a217c4708907269d0276133805b0e024d4204dc7410ef5000604d800101394f7e29e8730a7bb0fe415b53db899200c427052f3842a4bca9ecc7050f214f5e3819334a6770c3c23d48f3a67623ca9eac0310c294f4e36f93cea7a31ebc3f353cf8e164f361718732a797099c38182a6828f1c2c0a353c98e06099c265928b0fd61af42f9878f09fe0d0c48293bf05491bfe26586ff0bf213fa9e3c35926014f162f987eaa7870ce4197847aa7834ab447f53bf924222c29dec6450b2d4eee19e8595022d4ee69938938a6ff0ce411f937e8c2b132436b84e08c27184c3218614913b01f444e53b78ba218429dac7af0dd61b1a9d9c4cb09fe072c4428902a7631bfc2ff84fe90bb0264207c92110b910362068467081d4ebe36f8736a627099498953ad915e21b64a9886ca757003c00581f0a753002c0f9450789a6141a442c94711090f4603b850a879b0f4422f83cca74f19949d2c6870d2d4aae03e92aaa747076c3458610a743068c33885eaa73f16f43bf539d8a8e1b843984d37a736374c2478d36a737121423f84811a8907e6108820d20f507d60fc801703e94e66214938ea72f4e5c9cc90d9059243f29ccc2cd059e43429cbcfc11f720b2c7da53959f463f1c1cf8fb4a72709b40248292a72310bc20b8429177d4e3e21d843717654e360ba81b28eff199434b477d8efe1ab43be538b8b7a199c2d053898cbe039c983876506524e1e4b288c5929e23129c2c8310d394e0e377829aa703177432a537f8196044a9bec7af0fa54dee3d786eb0fa5097e231845d0d12097a9bcc66910614dde1fa83ef08f54dd625a8406a6e705d40f953718d564dbe356878e91fb01a4265872b09fb24e44ac88fd09f94da62da85ad1cc524f6470893c91834da4460428584ca00d41908284a6db032c0a1536b8196045a3f7c80710651fae3f586b70fdd4da64b0896ea4df08b49378654a6cb066c9b2469f82860c2406583408d3b1a7c31c869c91bf25dc22d88ef11bd4d9e1f4897111b3255c46c53658ce213129b1c6ab0f1d4d8635d878ea6bf1fa43f384050c1d09261158248a6bb1a2434b535b846208ac08a53598ba61ee29abc0cb02814d561d581b2a6a709c418480269d671fcc759533580ba4cd29a8c3db054d4d3e381934d899613f29a5c35d0f1d4d263fe880323554d1e10c844ca68b1c3c3c65343899601a427f4951928e25429a0c38308f54cfe91e8858a67b025c450c8a12677256c42d5339a47a24e299bd32712214cd626584fd012e4cce47e895910b14cc600b801d02811ed636388090f6a1952997c7050e654cb613288f90511255625184be909f213c4aa532b890a203a994c4c909bd13e626584f8a64f256447e53258c82194c2cc532384ca0a12990c48b101d4c7e3828730a62b202498a531d902e20c298dcf1b0fee3c1a98cc4c90d9a14a426f531790ca228a198c33108f54c563d88654a6270e643678039050d4c463e8881ea61f097425c8792823b076c345826082330464006811ca48b12dc922530d8cda13942cc530b845212ac0dd8250a5ef128c97b53098f9a1f1c36348278fb6209a983c48f0eca204a982c68f0c5f130c2bec929125623aa12ec22d04b915e62bc862f0af920863398820a607201c40f88210f5e1b9436340c384da010c37683bd05e20a62060c0c30016030297cc06d0181210600e80170d16050241fc009108220fa978c7470ac54bbe0678583022d0ae603d82b8a08b1a3c416850fa422248a15cc4d30c161c4c287414784de0fdc17382b6810b016402d805d00ae0154042904d2132439c1ab826f2602446c0a3871522421fe487c82df07ee0ac20a3d301223609bc97c82b921f210143fc9120810f1b3c14240858296)) (q (ReplayFast.packedGroup 6 0x4534a46903aa07b459c8a8903d291b0184063814f269e241448083d310da07d4126812a92fb0bdc8b080a7016e02d405790d70a7e25f296dc3d303ed25f6269897d294e05d49b981f7096e4aec15c921f0d76523432292daa94f41dc10790d092fb5254269897d294e07cc0fb8027096e0ae490f948d0c8a035aa53c17502fa434c2f4866d294e2b82a4cc19d02fd42be01b94988d4742b485390af00c20d2c3cd82a5115e48f44a289390d461e2aa69c45d082152d6a5a812ca9a30114a67c6e109e95336322869a8e6f1c1c39b54cb80de0b8405e54c987b22412a63c0cf022953161c2817ea9871b8449954c19b5a071c6c554bf85d201bc05e54bd8e0e4f42a5dcb27085a2ccaa5cc38902fd52de33a82448d4b23d43529328a96b21b442154b3a78213faa58c5e90c961662a57c6450d2d52b6170806f276152ae48488f4a16342b485487f921614586a4b9160a6ab1a2412d5161a6aa4584a528e4ea953031c41f54a5a1aa17ec848549780e21422a08d41122ba1fdc8ac541380e24c429aad35500e2504a9aad3552622504ea0990d6a6ab435ca4b807126a9525ea4b90d6a947157c06b488b896a222aa0ec3d907b642c29c4c56d26514dbea0e9328a2c34e24036936f001e07dc0f984b722c200fc02294a8a71345849b7803f2946435a8b0c06d22c24c449b780452712435a8b0d4a500da4dbc00781f703e612dc86b8045007e4584a54d0d7243e18e432285991c96434ca53c56d2045529686b936f008a00fc8b094a381522cf4a4ad049029e408a8b0c06d0a1252548b3852922c14dbe036936f294602fc10b90d0a9474dbc17b90d097ab18643138bd4a9434854128549f8dea4d32a4ec6cd0e55526e99b85ba920b4d3c48293caa6df435ca39806d0a124124a0990d500c6393c2fc90e10e0e0bec05e84050296433c9a7890110da059c81180c7025a0d0c1a590dd26de24caa4cc56d2631525e2849354a92b14742899162a91f0f0c2f354858ada1372a41c6e709e951de019883ea8231feca08547390064362a09c51b21a95046401916aa80703cc01353cda5224ce29e4c4b7276b1a2490f53b38cd609129d6c12d275a0a929d8c3590e220ad29c4c5270a3645829bfc34b28260aa29afc87f00114d56299851b22cd143638b850ca6231c242865295824e20fa938c70d2791480e1019402a3ef1c549af42b785be0ada4b6c067276525862469202916701a445944df8992137a4adc6fb0f152566314941092af123c9c44953901647da39dc73b2529253e268948e928f01d4a424937807e520a49ac06b28ed24ce382942e92571b749e6492982ba4dfa490c4d12769247e03493b0923b05dc9aa408784ca021a48dc8072621209e34088268473089c11c42538452094a141c26505050a26132828885030994140428784ca0a1a11dc227047508f6113823c846b089c11a4237844e08da26dc4c909b5137626484dc89c71324271425184520942127c229049d0aa613382a88543099c15044ff899613fa152c26705490a8e13382a2922b12e4938450189961402477c52d28e5224e4778892921f24ac49448e19256243a424c8e11091217e470885e908f248442348879242221a437c92110dd219e4908866921b253c48648b9929e22e243ac94f10e9234e4ab88d2917b258445e445b92c2116a485c961121523364b688cc91ab25b446a48bb928e22ea2adc9530ab521164a988449213254c48a438192b60e02431c95b10c520ee4ac883a8d5324dc35448dd926a1aa2467c9330d5118de48f8636919b246c31b48bd923a18da2adc9090ab5116e46e845a870323341c048bb919e0e02182c8bd0609211645d83048013211400448439086002241dc83b0011211e423800890932124004540b8456502aa49c70f0a0d4fce03193f2a92319ac9ae53cb80d24f2a9f8c52327e10f4626983d0a70709b49c1535990124d62142c6d505094d3e034934e823b08b408e52f189aa4bc2410c80710414c4e1659312a41308ac904417f845e05fa3dcc8090f710c4e1388312856b09bc15a42b384de0aca2b1c4d50ac5090e1158242848b08ac122424b8456092a14dc26d05350a661368298852b09b414a429784da0a5a158c26f05611d2e405874a903f201c40f481d900e2072286c4d30a190e36139838c852709b4149425b845a096a130c22d04c1096611682589047201c41152498922492227ac4d109e9101603c8404a8671c4ca19414780f2051a9fec07527f94ad603e92b4a5cb134497252838ce64a0a459c4cb0e064f2c45988e1120e4d3c30e8500a91f163427a548d88de11a4204548b8fba2bcaa44c5d10c194be6170816125f1521e0e88026a90b0b840b080bca9070bdca40c167017151fe0988026a8fb0b94955547b876611eaa3cc53f25a151de17b8161017151d603892ba89c314b4270547380761382a38c1b3003a044aa37c07128db1c3c96853f98dce4fe292fc4b524bd51ae03782e527b951a647088b2a8cf0bdc22654658c761832a31c3eb08f5137e01b80e709bd518636286bb0fcd4ce638687e6a59f4ce439544fd8dea13f2822c67d208913f626584fc880b09bc20292cea7734ee4395545f907e23fa15bc26f056e0ad41f592d8a7bb09bc9ee44e189921b34270545d85be4aaaa2dd27909795136265944ca7030cf41ba52b780fa) (q (ReplayFast.packedGroup 6 0x1f54205555f8b861ce2aaec6e30529556e3358248aab301ec2845557896a518c1b0555580b6148c3818099266613faaa9c21326e555463718043052d553ea09854503c202faa09c545282548860399220aa9b1c0c152554b82ee0e32a14c073285207ea042c6cf005e216c42c92e3247a021c14393b9090e0c0446440018132021400048c98dee016c9dc82a706f212a422d88c9069d17d62d685f4aa9301dca36554780620844a1ed43d0c295516371873289c300b4a2788f309c1550e2b48858aa831b7c99745938096164c27a5295805a14bca2b46a780920a5a0e4c859110248f442d826729da0f640b986a705424a540e4553f87320a022fac5f526510bce37182f3265d22864508286aa4f0134a93553d8db64efaa9dc7b30719529e3778051294d54e602686ed078a0a62a9bc60925754bc606792f0aa6b2394260553380620262a89c3572a255146015805728a154c617583bd053154be01586f302a624f63cd893d012d54b61ab93e0aa570b7c1ba491f8de6247a4a7c6e10a8e253aa94c0512955253e025894ea9570b74a5554ff8dc253faa93c2f30dc654961dd8298aa4701f4973551d87365472a90c07b25b9547e36d9328aa0b1c24a82550b8dfa00ac0a6950aaa3b1b6414353898db64e22a8dc5470e6954662ae874aaa2f1c2439a55158706102aa89c16506dd54462888738a75f1c2429e93aeaa1f01f415b550d8dfa016c0a8950b8696025c99f82a4aa1305ac1ba550785761ce2a82c54107a1540ea8082b70d560a6414b83a9065a4b6423d83f10561540619983b5052553fe29e84f4a9fb1c5c15a54fb865a11ea921c35b248553e6015814d29ed53d637d805d0056054ca7a934ca9ef015c9f994f5a6660252a79c06f017d53c641d886101e1056e035815b01964592a77c03b07320a1aa76c06507b20a9aa75c6ed053153a61c184b50815539e31c8610a9cb1aac96854e383524872a70c1d502fd537e0368217017d537617a804300de52aaa6dc6e3052d53663218696a9af23ec4258286a9ab1b6c99188f928ad52ae38586e3294f4fa415a829924be0a5aa4ac6ef053152360228549017952163778296a9030cd414b547f80da085c05c545f8996517c8ae547780860a4aa26c849120e14029bfc6fd26fd511e03782e1017151160388545017950760389416a81301142a580bca7a7068424a867509894efe01e9456a7731bdc16382a4a6df216c42c92e3247a0a1c99182a5054e121c1c983010952116c99bc8d707d1168602d82c7289d166e2cd863d0b414b6e91e91652796007496d5319807613728b2c70300d248f49df82a4a2c305d4a3f9372839305cc10081c8a2bb019ca264ee78bf642a2489c0370ada16e44898911255a4c9c9b7496d87060f1a482c71505691ffe1c593588c370c3c36341cf839e1ffca3590e10c361fcc48247ff839e43443ff8801120b4f4c86f47ffa1a243643fc87ff21c2511486f48b5a7824fca41fc6b50eed1a8e1dc844c8c3743648b287f728d643822fbc70524e117d64788569a64e4d3a0e7d049039e433a2b3c5fb214d073e8b0851121ae4c649a788ff255a24142a581cf02ce434c81180372909073e2fa91610a22435c98c934f11fe4ab4482854b0a8a1a8c2fb81cf0ace434c84894a50ad241dc30d90e10e0e435c39986c90dba136c2b590da8c371fcca0090de8ad31c0c265806104ce05cc10185688acf435c2fb91610a961c6c28880810ace434a0e7d34f120e51a448188850e0601848689091294a073a2fbc06d0c3642aca4a45f5a2c202cc0fe851126324d3c47f87030996018413389050a96151438d86a301024ee410b821921a6159c83b9091294a05cc2b4c03b107e04844b645678826457486b9337161a15a42b382d7116a2d1c2fd85f70bea3b9c46653b9920a1a8c86888010ff6437ca0490e0a6334584482854521a9458e98c9153a95616e2482d15322c6458426c854f21b21ff43fb90e1120a437a8a9d153219e458427b854f0a224ee2a08c72517114ee686c87fd21be17949a78903110a13dc03190d90fee4244a52907721c2511ca1d515d8c322d1a8a9c6a3282245748a888030fee45349dc9152a2bb435c03690ab292a132c8b08511269e23fc480886d22b9504610b9165a1b2200c8685163a2c250442a7916300e21fdc95e9164a823458429f90d4a7730fec2255337a69e4cdc2db52718dba1cca8aec06104ce408c063812b049a07cc9b9817128ee41da8adc4610491073e10483d915ca073c15450b1877e179a30dc0b9001e07cc0fb84b7243e2d1c57186890c362d22855c03f2901417e38792baa07b04840e446a385f61a8a4bec6650bd1241638993d08d47458405382bb0a220bdc351890522a24564a64897d22cd24163519161120a0bdc401914c923f4d343cd93b8920b0bdc15d8511100640f48ab891f120a511c8ae503d814e25f695e94108d470bdc35190611006417a351c2f70576458428890d712fa42b485390a900c21bdc81e90ab120a1a8c1e99271283940f617b80a7257a42c24bed161207a153c81e897d22c2436417b80a7016e02d405782bb0a22435c4019157229a1bd49a78905264e0f4c49c81f7003a4eec8ad86cb0f3a1caa81ec2f70572504281dc6670b2d25f617b9161016e0aec28890d712fa40ec28882bb016e200c81e503ba2ae) (ReplayFast.packedGroup 6 0x3b3239bc2bb0e6e3b4c9ee931b12571c2c4954ed38e6e3b9415d8ed30dba1ce405693fb0e651cde772821705760294035806f00e21cdc769c2bb2d4a3b36b388ef28e6f1924327860f08ea11ac23886dd0bee1cdc1b084111d9a3bdc76d8ed31eea3dcc1a583e50bfa363276dcf11045a3ba476d85fb07ca3842774c34b29823242766c64908ea11ac1b0864f0c1e3b347748eeb1dde3bc42fc834b1b593b9615d9671215608bc1168ee500da07cc0f883fb07ee3bcca8b96a4ace3010cafd55178e72192432785450c19503e36e9516a15742ac02080452d3d42ae0da82bb0ca61904b5096a3126a503c05f90ab01724fecb5596a70b3259c43bd83650e660aec9fd82b52d5159c611782312ce15a9e324864f0a9659bc29f860f04de5a9ab55c22f04621afc3608026a81f0aecb5580c10a2224d4b50806f2d4611d423596a90bee0d841b7833d1e0a01c4037940f1d7e053c76756ab80de5a8c15d80a10e725aa6b528ef2ad4f073cb52cef705823c1ab51c2bb2bf55a86b2f90b12d3d57ee19b95faad3f193c32085e8ad3b23cca2755318dda54c2b4dc8f106865a6ab4ac16b2d295a6e91e82a4ad331b8c1778734ad2f48fc9915695809616349ad534d8a324d32b49c04702255a461b0836ead1f05a401f80bcad1b00fc0b38114ad171b6c01e933da67a4c8ab44c35f02895a1e3848732ad0b021404b567986ae59e2b41c2bf012d5a06a9882992cff0eec2f553ad86961bf49d6567d8d0a094ab3dc6cb058e1caab3cc231045a01d40a456778cc61244409552fa42e1302a07cecf1d7e3c047888ef7018e1bec031940ea9fb01f4a7e4ed58a6e1b3c166952e9d8b23144744ebd95ea2c540768b429d173a2c75e814d029e3a9275ece8702a23b12745ce8b1d7a054c76a56758d0a56f4909930aa6bf4d7c0c756738dba1cd2aaac2070bf655527b7d6730a5a3dbab39cf610a423da27b7c5151edd59c635886b3004d597e37380450a92597a9ecc74127b159be117823109a2011401352d38e0a4b4ab36c70b0e65137647984dcacd31c2cb3452c1a5821de2b35c6fb266959a61738732ab0b1b74ac2877aa62f4c5c07856678b7e48d2b10c04d2c413d9615d87329d3b3a7429885371ec93a7675285291d39026e373809aaccb1c349695663809e4e3204dc58b013513fe02e84fea16308bc11586410c9e42c40d956618dce597a1fcc3f90fd1597e2c584f4acb70174164965aacbb0b0cb2dc21101314fee117823127f559663ee82a6acaf0a14453840f0001595699488f3012d3cb63f98f2c9e4f3c9c02880451d253c9e74e80431e4d594e38582b4aca31294260491b8cde125c48d54a78e2e01f4a53564f877a0a52b26c0ed0475592e0d484430441592637386e50bcd591e46c88e68e8f202c3a38654ac8b19c406980cb0caa11941245643a476011cb08564183ca07ac013563f8cfa089c32e88bcac7b17442f45621878a58823e7c7c90f9e1b1ab1dc08b02b158e625b868b03da0972b1bc5570aa21c2495d56358cba58a2b19c4b703b20962b18c68b03b6096ab17c68b03b60972b16c4b703d20962b15c65d2c524aa4347432b8c96191430843278656114c1935629891a038c11d52558902129492a84beac4f127440f55e98cee57a2b08c6772c2158960d083ccac471204af556218dda0a6ab0ac6772c29587e0d1940aabff1254aff561d81b205baae9c6832ba5586e155840cac33068c2f4463791da18dab0bc66b24a558560d09610ac27041c91d5611893a1312b07d20d105558362e09384ac17041c122560990621a62b03c65b254158162ec817ea44712cc91156038722236a912c4af24495806243827708620e9aaffc1a1048557f62d4896aabf71ba414b559d83025672afcc65f102557de3ee837911be20aaafac079056157ce3748294abe31994abb55ef88b20e8aaf6c787105157ae1808328abd3127495753078cbe4c1a469c49d048d230e24095e511ca12fc22b845506520e9446988c2abcb4a9c46895e4abcf1a1c34d55e5865211641d255e38dca026aaf0c2ad26e9577e25384beabbb129cad5c6812b55576e253882aabb34844aebc67d2af1575634192112ba712ccad555d18b82199c34b55c982025722ae7c429097d573614583c6ab971e1c41655c981ea009aae3c383079557162e081090eea565aae1c6450b3957063ea81b5081956fe2429275102156f63429578ab771d6cadcc4bf2b6f495c40948e1a46655e22bac8e10ae956d60da821c92c7122c4b155b38dd613d2ad8c66b098956a624c95a8ab5f17540bf55ad92be2042ad5c7db105556a6335956892c70e9446989631021569e39287a4ab4b48ec33b833d255d568e42887a2ab431744307559f820a48eaacec7bb0795566e14f83e6ab3304141215597a95e1672acac1a90795564e3c3896aab23171c34e496b92d620b2ac7c68924894e1e9c38324aaeb12e4aba558d896620acac5d21304a556263898506ab0f061411c55858d6a1cc2ac1c96f12be4a82ac0c5d10bcd15ee319857aaaff06bc2624c6b8eca31aaabed287102155ee3f0882aaaf312b43ee882aaaef1a1c34c5571aae215daabac139276955ce3328698aae32434447556f8e26142a470c8e112cd55b63768294aad7158c32a5569820a0922ab3c5eb0bce55960279482aac701341495561836a)))) (q (q (ReplayFast.packedGroup 6 0x5b0600e81f68b1f19d4896858f049148fe91f8286ad7f172489656bd81b20562a3ac55728ea153ab5dc06f05615ae62728ebd222d5ade737811118cd5ad622c834cad6713942cb56b189ca17b2b57c3a908f55ab60d7824a97bb2fbcafc8bdca57319c495c56ab8872441ab54c5d30bcd5a9e1859518ad4b1a0c12956a3a42a5a862528252ad3f239493b8f2e92af1214983895712d2115cb48c8ed09855a1e25b847aacf7409c2b990f6acf30c2c3a5567188721302b33c4b906c152060249480a90b1254a425661838e59763418250acb7192c2cb5657892606bc088824aabf31d6cafc564f8e4a44dab26c6632c5159169308663251a58a2b1dc435089d589e2378340abdf0ebc1a055cb86820c1c1b955c584ea0c9aad2c4950989564e073963a839301940e455038962564a2fac5b30be913f628984fc9227144c48942d985b2540a793c5171e4d3c8e01c8f2285d315341744edd8a3a3b729d6c0612759567637b967aab1b08acb22558780b65972abfc5232cb555ee01a965689c314b427055698cd25712a87c7172a1d508e0319422923f147448f550b80c2542aaa9c4b12b954d3602e934caaa31744b0c554d8d0a5632a9fc49b2b4954ee2449586800300ac00045a18a721682a9bc0392a7d53d628f94f4aa371b84a8d5389806a4e22a6ac03d29a9515e01d9456a777012c9dd4bd58c462f5245dc26b11750e061358380860b09a4182484584d221122adc4cd0ab5256621d8958aa5b12349af50ab8d0a42aa7bac4ad1ee93ce62488f38aa3f01d4a964eef80e23bbaa8bc03d2a3d3b6e1718edaaa2701a4aa655018dda593a9eac52f27a953be01d8614a9a31c3ca9b54c180da554aa59c4992ad15216338957ea6930baca804929808e24a292cc48524b149d693a93209e571fdc9a44915845a24521d9c6e91e5505de1d98176a85b0144a42542b8cee589a9f6c2f52aa14f8e2a594d08a1b01f4286538380a24e0a9eec4b3242a484434290ab04a21f540da8610a77319642d4868ea75f57bc191535f8cc25932992c6890d314b3e33084c124f2593295cc4c50492032c9625163835a092a858c8ed25ed42ae259882a9f1f1244331927712be08e4ace92489f1b0aac9ba4f758d0255ea7b4c681094e1f6cb078f4e9ecb120425e43dd8d0a4854908825107ba20aa797c6611e5d3d7608295fe9eab041cb0f4f4f8872113a7a5d211105a20a431a83e111b53d1e20e844e9e8b12541234f41818e00cc9af4f3f8d0606f4128450f8a1e20aa79ec1d9096e101a79cc66304753cc633a824890431dd44104f2f81ca08ea796c04305da57ea795c049067e0a6a2c8c5850b221952793c0310d9a3c9c794c09910b64ab4a2b4f278dea00c436686212966515a791c39f031d05de0bb953a9def016c9dc4eef8a865a3a775d2ad2a793ba62a5942a85d31c2c17487349dc33afc0a68ece9dbb01a448f4eafa55a3aba76bd2cf05493b4603981489d9b0be49f54ec79dfa14547804ebd8db600f475e4ec380ee48d216ec2dd0dfd3af699488f926453ade2a3966090bb3acc105885d114d3ace36d94ee9d5f1b349944ea18a763a32749d2b910253a362c592e48dff012476640299e1600a437f8e8d1d263a8498e8f309d434fb437f8e8d1d263a8415f8f3f0fe63d02750cf2d1e5d3a5677982bf1ded3a4e9f68e930f023a3415d86dd066e57ec0058e9d009211d423592710d6a1dec99287390b7e599cb484e93857617dc74686ff0dba0aec79e8f2b1f1e0b0c19b8f552c9e1fcc7c64e8d8dba1cde3858f648dff1b7415d966d0e6e1bfc7468e950dba0aec324846b08e2193c9f5861108223adc1f285fd1c211bfe39b8e9505763a8437f8e93009a57ea37fc6dd057608bc324864f045a4fac10a86ff2162002c0f996870c191bfe39b82bb0dba1bfa750c7371d2a1b7415d969f0dff4fac75b8eb30e6e0aec36e93eb1d6e1c04324864f275e1ce42fb8ea10c1a144475780690bf21bfc4838e750f0e51a43ee82a89d3b0144afd40299e163ca437482bb066e00a4b2795fb00a23a6602685ec9d0f50b40e640298e6e00a47438ee91e713a1e74c8eeb1d5100a639b8e8b057609d437495fb066e0134024802900a20a5474395131d1e3a7402b8ec31e9e3b1c7b48ee10a5e08440a6809510be23ec98c85651d7a1df2761c0570a720b3c76e8ec31e8e0834477814d27c53af623184710796205c7c382cf1eb93a1e74582bb00164ec401496791d0d3a2e7778ea91d2a0b1474c4e879d0e3a2c7a582cf1eed3a2e7458e9d9dae0b3c7684e8b9d16015c74e8f4f1d8e3da4770856d0a56082c26e80949d3b3a2c32986410b3208ac1678ec302de3af2743ce8b00523a947938e871d5e15b4754879b1d3a458a749cf231d263a5415e8e989e573cf415f8f2a9e633cc415f8f449e6705240b74f298e6e3cca778cf291de23aa27b9c04702dd3cce7ba8e8e9e4b20dc40f4eef9dde3dca791cf2505920b0c7914f259e660afc7924f759de60b347834f399e9e0b347924ee9859e3ba2794cf751e720afc7944f75858e0b347914f739e9e0b1c7994ef19d2a0b047494eef859e0b0c79c4eeb85960b3c7494ee99d520b247944ee583c2087a76dc70b2ce53b4e10980b89d9b1ba419f82968e6f3b4c39b892b1ded1cde39b8ef905760af47664ed38e6e0aec77c8f070596) (ReplayFast.packedGroup 6 0xd8c1a344f9ad2225a21a3c83501b65bd2041c48517e2124c25384c311c62394908895f0106104cb12828b087a0d1cafc84f9245e384a27cc6712cae36a21a3c8d52422129c2428dbb1c3e55e43ee81af0c5a18d44148811068e1eec46d8377079d0a0e340955281072fc4249814b06e60a2c0418383035e0f1a041c14b01b62fc424284a7098623944af883506e60a2c5ee88e32422020c7a3841f2bf2363c7079553022218b492740838516121425384c311ca257c47192110466124c0a580830ce2595c0d796ad0b9a0f3419e919b0f764694408856f0c5a5adcaa98da881070a2c8af82bb062a0e3c28882831fda020c0448281114e103c0d7944f21190a0e28882bb090a129c26188e324220bec17091a322f21b3c37b8283113e4c9cad584f929aa465429f918c97bb2f74b77c6752cad493e40988110e9a1eecb77924eae6b06ec1f456ad8ce25ab2b55c7d5036a1042926c68526153f5e32f8571102538867eb82c120212fc60a580db106a3c7c7908e2124be0dcc21e8bf101b63c8478f925f094e121426188e3242a4844b5597589c43036c41a8e2106c65d5422591069c43036c253974f11c648444728835249a36f4742922f1c4149360a580db06e60a2c87182bb12be129c18a838f090a5cd48a486d90506227c45392e3247a103c49d924d05f20bdc16f91371f9643d4017805b1dee1bdcbad808d0fe257b4395575b97de1c8c04c524d890a441c926974caeb32eacb6495ab16f25d5eb1c8be8ae730604b9c4bf1ad562fc2baad755086a107c6815755978a10745c5575381163ee2ba8c8e525ed5d3e22784c309065d365b1841f18755d2e2428810ae9320cc88357478fde3c82ba2c63510555d0e0a5837481b7036cba0c83712355cfe241848118355cf6633973b8f0e1e4c8a2573981b208d2b9bd45b04695cce1a38828ae5f05347f6572d887e3b9206dc0db1cf53b3e91a8eceac473b14b115721886e303ab8dd7031e5d4c0e9359302ae2320dc883428f851e0f1ab73c7d12d61131e07284c6a4a311a41a04a0f89063cba06dc14b101a121406d8413088610fc253883309823c7c47188e52422257cb88837306ea384c9058a0f24a256f4b73571181b610fc70984850826129c26088e3242223944af843f2e6a06a42098485094e130447192111eea23944af8e791ce657e42e894311cc558960a58372a4a3124c25c92510e7f3c844264191809617a206dc73f01b6121425384c311ca257c6b8930727a6398a0c6c1df0a0a184a001c19100060632ab0d0ab14d7484c1284a69a1565584128473f81b61cfa437c63b0c96167a39fc4a7090a130c47292772e410b4621b844e825f09ccb7240db81b6129c24284c309260684b7088e512be121473195f91cf1036e40688351e3e5894b97962506c6129c24284c311ca49dc4719211242a203441a8493062a58941a1812f220e0b4420e8e1f187632b45348a6b0cc65c6c79c82390d0a59f4911803301b609440918783060a05cc42342d19a060f7463a412f890a129c26188e509265cb42428d1f094e130c471921111ca257cb9a971111d222e493b830709260c541a18273070a316c331971b1e72204c39f80d901b61d341a0830504ea21bc559824d068604f4b799067029a04bc03082d0a4a3124c25c95ff24a203e408586390c7e2454b898026ae5f3c8492f572790264a3479c55c38c72570ab12c14b06e212140a58493094e130c472895f2c4a36ecafc8da9249a5ccc612524d92be49dc92d924903021eec9265625890a129c26188e512be124cb9395ff24a20cd432b970d2c495c9e0a5972f090a129c26188e3242223944af973524ee316cb93925aae6b1eec40892490c5a55e461d573383425b82b98c80b061611eab97c4a309260e0c24284c311ca5cb67c78c5aad931a14b644f4b9e960d320abc85302ad521e0eb9486ae5701ac05e57298eba0c0419256e182225b82b93c18124995bf6b81925aa4f71a0cb7e4899a4f62262b92cc872c9a3012b91c1d12b5d5c866b8964d18b55c7e112821f00da02f2b8ec5d127415c6e47288e3044e3e3cb8cc37711b50d1e22c834707cd5c5e2578252ae2b257c4095713845e0e1492e56ed8cc61244b878238827b04f4b765711852206941e6570fa51a4922447c8c5111d5c363dd8810ae171394b1e570980f20ad2b83c1990356009ab82c43908422f12b81d27909855ace33696b2ae03485c26156ff894a10e4a978f3eadfb5bdc26156fb879a50b42f656f9886e31d2b7bd21704a55bd6883843708722e2a64ac4a3094a3252707c48517ba107c70756f39c26107468f524da49a0f32b78d145226e1e5c89f56ef88de11841e456ed8276009ab75c195004d5ba66a6841f17393d1e70f841f17dd2b463ae8d6a94db197c3318c52867f124c0d7867104960cfc1e64a0f890a2b445368aa1141e57e492b8f46adcf3364afc8cc6adcb0e1401356e38cda1394b2d85e6adc319d412556df8dfe0f3ab6ec1a92d61214e42988eaadb70c341b056d3898a5b4c124461b909a186c23d56d986ee11bc1f3829d06c15b5e02494daad9b128cb6656d580ee154ab69c047022d5b4612484c5008e4daab67d279089d5b362508d8ead970e1c23d56c9824a094ab63c6af0d561fb2b13d627079d5b164a088a2ad8711ec426830b0d8d53ee24983a929f5)) (q (ReplayFast.packedGroup 6 0x48440f49223023e605243bc877089d0e4e41b8d1f0726316ac09c4492e210e4e1c99812b03714442e558139c721234bcf88e311ca484493b96290c5a576ca38c7dd1c250e4e0418de702960e4c15580e30686020c81c90f528e2604c8835819885a10cc5e65817894e1a1490c84c3023e238c90a921104a242ac91181b50faa1e0444558158f020d82badc42d196d51c617b82eb05f211047e590e3226e51c4017805b1dee42244588185081e5d6ac09c42d1c716046b198b8ab01f1c2436357f58c5a554a1c9cd710726316abdbd7b72bb50e4e6d797f5096238e4180839311ca1234c00580d884237121c9c0e30725602e08f978b896e5e2a9afd5eb111e4d7ac04c4b1095a363a1c9c48d044e49dc953845b046a0e4c19158078556222ac02c31907455d7e3168c43094e55e4ad5975f1875600e25388b7916e2394c00c42d098151c60239470873b12441ce57ff87123e32bfec4ad0fc24d9c7ba57fb8306062442452c18dca4b0215ad63303b20ad479e57f98dc60a62bfbd21503d15fd60418de6afe722ac94395aaafe31e6440957efabc2192c98657dfafbe22aa1ced27712be496c1ce9248afdb0de44b7897111a223641d2820307d15faebb7928d2bf159862559660afd31aac3e957e78cc6560cade57e58faa576abf1c17b071952560289494afc303642cd4417882e37142148e00882f105c20e8dceafbf259c448953aafb7003c00b80b8902b198c24888151e715ef62a1860eaf67007c0088114aef35de487e57af89ae13442f357698fba5da2041d74101055ea6bd188e2aeef12041924bf1ae9a2fc408b577189020ca29b4d3691cf15d3600a800b022d59f634284b304a1532e24b87d1253b19bc41143dd89660f7291fc03f299507a6259967c810748fc04141b189e206c495f40db8cda167c32585ee810739ec04197b32ee20e0c06d81e92c7212e4116814b106a3c841ba82ab1f1a10240f187d51ae238e494e8495051e213423d830d1566009a94ed7db2e9a129c340929caee320d488397772e4b384c71c841f17c55c1624a9704a6775ebc02183c681b739ec91f80db2f6612d40a5808306ea0aacbde8485106a3c8478f83832ee25c94bcf8c8719b21254472875d26764a9c89f97c92f515ef6bb88cb6ae931444a8b5725ae92321c65b9725091e5e82ba4d74914d25d36247888911c65934bcf8c42ae93356c24284a5098629a4471570583421a9caff40db81b648febd9834301060e3c0a5883506ea0b7c17c82f705d60aec87a91371f96438c77b86cf005e48fab74c6b70e65036e06d96e9195a32dc5bc841f2e915ba606d8835220e5ba4b828e00add3020ca4296e909560f74444964d2e9a310abb6c4c1242e493206dc0832f7a4f4c06d8d5b1c0232dc71884ab1066441cbb69306afbb1df489f57bd81065ef2bedcc611cfe59146bb57d98d721c34b6d8026afaf356c5ce8f691aed5f563b28e6eafa7140c2aa57d1861a03eca5157cf894212f2be6c0d92f995ef66b897bd18b55f360c0824aaf971744af0c4e5257d07a60f495e0af931b943bc47ed8e2a1fb2be3c8510f3d562e91184b30d0a562abd7c3c72f5e0a5abe2c06b26ad5f0eb3a8d4caf831ba43bc533b90164ceabdfc5d10cda13942f357bdac8a39e2bddc6b50ef15ee60f481e3004d0f8e256868521560f8c12856cb90125b2abdbc7dd18754ba633692e89f6f3f047db82c11f695ed60058142af67020cbd55623ac462a82bd8c5d90ca90a3e24a81ab051d5ba6b748d5a954312042614a9f953e2a8401346a7af5e1a9c1e34a698d0a12cc90a921114d15ebe1e386ed07955eb625b8408ad0f0e0cb4357ab82960dc2bd4c3c908f609d417f8324af4f0494aa657a592ea226c79f57a3a42242aa7a5c4b1118e3d2abd0d27711ca5e7e25384c2af3b01cc0f857338952484446a973311b55e6e1808322af3301ac05c42618d160982bcbcf691ce55e5693c8f4eaf27495c92452278f0e12c49139552af2315aca8b578f89621e1c1a7578d8cda165abc5c68b03da0982b87c7130fd13f7e8bc8c669fb35c3cb2648159126205215ac2b508153f367ec8fcd05963f7a482d767120a102abc4c64d0c7e17a2b2bd6571f72439416390fcaf0f20dca9f4083ae82020abc2c83710415e0e3cb9100af03124cb0883bf2ef55dfe41b92aeaefb3da4602975fac7231822e6d75f007e1732bbdc67724760cf4411577985824392bbbc0db1c715dd60ee95e0a45f12a491757739dc23a3abb8c68509660e0c20497672ac31f540da9560aedf1244797576d87ba2572bb5c49124b529ae259868514d6488a041c0831c715da63ed8e18aecf0e0c20357278922198cb93519b81b2466abb2c2031f4920564b48814aec7022c747576181725d7c0208242aebf00fc05c575d80da07c2bacc03f017538867108fe2ae5f484441442b58e2a01d415a503fae5e40fabaac7070fd15d3e9d5806d01715bd644d897521555ade34184b31eea071c5355691ad220b2416190cead233edc15e8fb4acaf595c16282c31f81595e87582cf1f6d589625895aaa49f0b2c867519b91223ce28cac7dd229545e6257856e9e8f1d6c7184e0f80da07da5f8c00f03ed2f7603793e88b9b005408a4083810639ea2b7c7872d920d1e90992228107020c1b1834701062fc411580db08965d1c92f43478106) (q (ReplayFast.packedGroup 6 0xb049d6504f829e05447c9501d80e2010c05e4f97a09e40740a98f9697ff039c0718bfea2b31294b7b5151876a5aba8a6c21d0776088a7e6d15122b2453416082cd1f9945668a882cf058a3f328a6cfcf058e45328a8d15122b20af41648fcca2b345d415f8fe8a2a345648a882c31fa5619631386231709618e2378461079d61861c2819502fd617e0ed860eb0bb0494518585ba5ca0ef42f65859892a08acb72c84d2dca11eac2bc90f0d1d615692b844e89f3121427c974a9e63041c79848958d1e22541295853aa5e094ac28c63b02fd613e30c8b9a82af055c22756c1802a5b02c26c1f91f71612633894b2b08f54b493c8aa0a467129c91995aa918357ac4609552a6bf03b43af935eaf8f5f1c4b955e3a856578caf45845aaa64a1cafc583b8ba24f72c0ed28710250ffe1ff92d8b0333bdc99fd33f0b411bb637687d2aaa319c4aa8485d80622172c0bc67104915e7603981f2827f04fcbce4f479c8a3d1c7234417882e340c67a84151a15603633885e8b00b042c0cf8242a0cf0fec2244bb9b0322ee46e7503fa07e419abdac00d2f695ffe006800b02815ad602180b89d2b3a54747413f803a005c09f559b853e1094b5a959aaffb089c1148c04afeb19bc2f357d78cea067cc24575b83a65ffab70cde70852347ab64c1c72ff95af6b5e923aabcb1264b7053698e7244da92dc08f05ad0e4e0418de70726496c0a59846a4b70e4c92d882102964da292dce39094e11fc261925b18b5458e33884990216458aa1bc2c120093f8e25896c89b8b1a2c9db48c39a4e09dc6be439387265d0a407d027272643423aac75d101d0e4e15d8e390eaa0e4c461808317724b241c948c381062ee4c0697ab055660ec041980d11863504240981c9187020cc06847f302e5d6a3aac755118654fc1c94acf88fe0e92461ce39089e238c90892150eaa129c041814b06e22b3c4618ca50d0a07a491190ab04a2047c3c087d50fba06d4c038dc49187113c47288d1072657a43a6942b0f7611fc461847f072657a43a6844f11ca50ac3dd82ab302e321c91d961101b20604af24acf8106379c71c83930eaa57a43a6844f11ca2344a1587bb08fe230c71c847f089e23941c987552bd21d34a1587bb24765844b88963901b2060422095e52fad1d5671c83930eaa020c6f38e791cf611fc22788e3242223944af83632bf2482c6d497f525411d560418de71c721d542538e7b1ae22b363ae92588eab052c1b88343089e23944af88d111c64844041939b094e37cc5668acf1d0a35f492c92a10ec61d5431686312af2576cc028e1f0fb2441c1559845286e110417b82f91276460c7f18bef011a1caac25c8e31541230e91d961101b206041d288c306f23532c24c10d048960eec1d845f048d611e9059368b08b1d8c3aa9805126150de1339437054560161be87bf300a236aba2cd87082a363ab99d2112e8a5ccac21c47f0985610624288128f6b1c4c3da583f8602121c22d480f8f82203ab9ac37908325cd2bd2c4b32f4a56aaab0c95f2bf13e3625a82ab09661a147c6956108110c96953845b072a0c92beac75d091e257cbea863110255f56180848f254e116c1c89728ac8f1e4cc12914495a32b447388d7f0ebe3a12568d6470eb62b42b23d7d51af9208624d8820aa7710acb67953a9773606421c8bb887cf0de425097cf2c8e0f9a9b4c5c926d244b2c1ec49b08f560ee15584411e7922de24488b6b0732394b4f58318cda167cc18859cb06f007c00c813eb06b007400b8142b06713c4029583189ca172ac17c41907d160b633686550b0e17ba3d9c7b30fa52236446953aafd71244bf55829808e06ca1c9c3931a3d600693c9800b01b60a4c068dceb05310b420d8e00aedb12ccbb658218716102241ec4a7107960262a180baaf6f172c8965785ac5e1faabafc6bb0d821e327efc01d001e04525e6c01d02290e4e5e68363072539a63408e72979b2f347348c251fbe3012b4fc47f300139a66d78083096239a4b64921511c65a7c6e7973d8906130ab4fc4892d92485447184c31c7139a66678bcd872639a45e680832d3e379cc048daf08fe130c47192112ebe30ecbdb842d0c6a5cf2bafc47f044e10b4709973d86f26082b4fc49b0106310c6cb8dcf1c02089c2448379083660844448f2f2f0a38c25e6c0831bce2f34734980908fe130c47188e52422257cb4f8c692f6e18b4950569f9cd26024c148bcd979a365a734c8370726020cbaf849b104239a46128d871b2e36a4244969f300139a61c9975f2e7a12c424d8821010639a46e78ddf2e37120cb8d4e698962126c4108489305a130c47188e5242249dc79796252c7239a2c16c489093620847188f2f11124844c15d6252c7238fabafc0832ebe30946c38d971b7a600e2419802aebf020c5e6982b185e31a424592f70f82238c472921112be5d7c408582b979a12c404184830986238c908982b2c4a58e46f6582b979a12c4c14c4830986496e472895f115639ea5e6c0831886373c72384891156198c4ae896724222244b128f2f24b654ec71f8e3103022f342e8866d0bd617a49bd93a2b04f10aca2d953a873b0e744725751873a5d42c12cdaf0f0e39e2c11c1bf2ff9102e1c4840ab0431f74b9957df8cc65f7a1c9c3931ae15fdebfb88e2b003129cc00581f91c64844ad5581d8106605c6525815a42a) (ReplayFast.packedGroup 6 0x20bc76585711cc93cde40388309ddb1f8467e4ed380da3b4a76bc2c700b63b5a771c3431ded3b262a1816d2039244e031814f12253ad63cc8e649d5b018ca4f4ea78fb63472750c03732351946328864d0c7e179a74fc8011ea10fe638a83f89d235f047564cff809a549249fc825105d0276161809c8ff31e1c7294651b23e54e4bc440058ca200122cec7050e69001678480050b3a3c0c2928e908b3b0014c8f80430b3a5fe4a4a87f9321a3dc23fcc005323e1674a4a80432ff21fe428b8f088ff364347b547b58ece4b92390c16d0181167600287210b3a19447b8459d8b3a01b40028eed00de3cdcc8f846d08e61ed420982c507b2101c67f47218a421c823dac0050c7e1934c8880c32cfd1c8678486518a22647c39c459db23e010c28880bd000a1444328863f1e5a05b40b3859d25ca1c8429385151ed91c867b1851b1ecd0016288991f0ca218fc7648721000a40743da8f2d02da059c2ce92e5321d1ed6c8f901d301e3dac972816d0ecf647c328863f1d3a639c2ce47218a72603cc8c44798e7a1e5c3b34005b01e3aac390980f1d5600142998ea6800b1fe47648e9f3212191c269826d0c7e202c32884790dde1ed475c98ad1d2e1444378980f1d563b8c49f923d0e520014b2c47f984da3b2474f86ef315a3a5c13399090e1e3ac432384d30c7e202c32884790f6a3ae4378851100a2603c75585331d4e3a847718ead12821cf446787a71d6a54c43fc8e9a9dc764243878eb125ca1594c8f942d062a603c7558ea11d5a64549ff4ec98a5a3b2276cd46905513b26c0785110a5e3aac03894e5323e603c2978eab0a2201c4021901d09a609b4c5682991e763b242938f789d93099c1c780bf03fa132423b865102c605a476c8ec901ae0184013986902e23d04771580f84da1b8cc0759259006648e3fe8f58b15b202c40484d331590ece1e283b2a8872024a21591f85d6647ac90c6cd0a624f6a9e2c859264e4f149a1591fb23e0bbc784580f90162024269980ea6d705749b5591f90063beac8ec02b02a6025ac8dc5732651646640388311f115f0640588072f81645e4059344b22b202c40387971d5a5f0619b97c0aa6714c4a9959138fb63632c88c5211e91643e29685331ecd6436290852d1ec5642e35587e6b213202c404826d09a21bbc363590790061fdc7ad590580de0b9405e42db80de010c16d80bcb2071bac90e4e938b521d6c74959018dc60bbc19b8294b1ff1e6439e83210ecd3b5e37b8ed6b1fb3edc16682c7219d3dce0208f72b1f71e1c82258f9894a19fc98258f7891e1d7474958f588425f3a271c6db09c517c603680410be163ce971951cb1e3181cac458efb1de148c29a91ccb1df402428d90029f4b08441078fa4b1c7638c8e68527236d638e27b851b31c563b62ae859cb1d70f4c91e93cab1d301ac05d56d785de5b5ab41c02f2d05639e19a942cadaf0cd4b6b58e58a9a50ba9a1c70326850bd617a86feb1c746fc28a91cca37b0e6c8de50e5a1a2439415f8fb8b1c300f414458df85924052c6ed7032401583e25386812c1e624ac2bd8572bb5230e4618df2b1b719942f358d98c9618f42f358d78d0e5682287c67d0a1d4cb633685e689c74cb427158d58ebe339a93ac47f0eba49d290ec6652439589e249828b2c4d5106b24877710165102c69c37930455fdebfb844eab2b0e0c21f9594b1a312143ae95b71541633e3468836b19b1c2428358cb8cba2bd2a8cc47f085a48ca3b4c7692a3163263b787cd1045631e34698c5906e208246fc30111be554ac61c48904715dee24d977aadcf06a4b7356198ce25862793c05d1e4d55fe017957eaeb71104bad4e698cfa39a291fc167247d5c8e0cb972294db196c53653258cca4c92c60c6df2cd1534603d94d0b17f00bc86b536f80724dba464c2c7119102161638084a5b701cc96d53af890e4ebaafbc4ad2bed517e033945ea2c301cc8b052038992480a749c65b1d2536262568d88a8b7120ca2d584f8c4e613ac5ec48f102162ee246823ab17349dcc4a56af85225abab8ac4852e2962de00a800b0235516ea2d823aa9c30654a7058b5a51a4c1ac59c4a51e7d5c5e0929716b16312ec23d58af802a002c08958ad8e2e1b1a202c4050c1945fe16682bf22fd0c46188874ab157204c4af98a9894e54d2c53c48326096296325863d0bd5628e24b8822b0af615c4ba450f8a1e1a3ac50c67d2bb5627e33e84a7260962762be844eb13719dc41158998cb6197462656ad892a5ab29acc62326b10e162ea8384a6b3189c56f4387870e4d62b43c22d2d0d625e1088b84b12b120c11d5893890a5e7aa70c5d929c1624631189c2b11f0784bb3588da42e2a82c45d20d2bb5622625384f8b10f1f7461c52cf891a4b3ac42c4970f9e208a2cbc6730b2d04be24a812f07960f241369706b1074eb4b28588184da09bc17e587f888606a48fe587d81ca2fdac3dc6231c4d52660818026870b0e14a4c54e1870a5382c3cc4a50985616e1dd985ab0ef196c32e865918ad4d663e59358b0eb196c32c8b44aef35de48685873a85a17a41e285e6b0e323ccac356c389265b0ac37c483090a186463256eb808e5baac36d2772a5961ae868832121fd61a602096eb017d619e02083cead5f069402953ad890612042428c1ea09f412c87d814f204d3e5e7cb904f205a05347df5175818e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a844b1896908aa48c29b1c1072d594d6e92b9650a67b12743e9527d89a2135cc0651b1893a092a2f7c6710bdd442e33a960aa1cb10dc87e4f918a323f027c1c83707253de6212829f22ed3db63ed927d21550aa638082a89ed71a2cc2f4f4d8bda1f4c763c4d109ae19bc2f44a8b900e08ac33b926a939f3f2c15f90f4930f06d43ea861293075a4487246bf8b561a3a010c4372465006e010801a89ab192434c40218d7e1ae435884d309a23d34398401b93062a2c35f89870a9a3b1c54589870b7a0084403801b2476273c54d80e520710086403801b0026008408b953f0229006e00d801309aa4d6c7b3d2352ee53d362e18f4d0aa12ae605b87329517134c26889870aa21afc35886b905f61cca35fca8b1d8e2ae47b384d109a6153c2de86bf0d721e3454d8983100e004c7b684d504564d6c7b58ebe9edb2a6c35f86b12de21dec19e953f20723dae07289ce9ecf134c2688a8b0b86153a763cec7157d2a2e7ac8a8a9ec70de4b644f618d0e183a7acd33d1ec23d648854f61a36213442698f671ede4cf47b085211ed613547c8981a9ec33de47b6816d0a2246c499e84d109a63d847b18f831ef13d9e7b38f6ca67b149c296851523623db428884d309a24cf47b78f71239213540b685caa67b1ae4358942ea3634cf47b68013003614448d880bca67b3db426882fb267a145429091c2a67b134c26891b70a5a47528d8cf9123614a36344866b0d3146c626984d131c5442e26984d1221646c429991aea217148428d91b89faf12e4b174f9182da3db27c4c6fd29d93e0e26a85ca9edb13442698f6d1eb23df629185390a5e46c2271c03d09c53dee26884d72fe93db635886b90a22134c7bd85151ed93dee35886b90a2213442698fef0a421cc47f94f6d8a5a1cc47ff4f038972487a763c80d270a3b1c4c3c98715153b1e2de8a9b101a269c4c38ec70b7a1afc35887771e061d6c55c4f03a27e3c3426a4ec78d7e1ac400984d1004208ac77e89c31d8e170c2de8115138e1ddc75f85731e153b1e324877e930f134c26889871e063b1c7b64f0389a63c0c28b8f591e113db67b684d51ef3134c7ac870489ab135426b86910d2619527b6c98709a614548914987930e134c268851b2211269e4d384d309a23d647b691090a4244327b6c9a70a2a269c7ac84d30a5a446a7b3c6b10d7263927acc5110d721ac43984f57885a594279dcf3b2ed53d4e1c184932b993d46c5a952c9dbf09a4135845a9d7312e412e49a7902a3b7c5594815902a198c4d38eb915361344492927712be5dac79c92492cee060406c87bb0e9a036a75cceb91ea2249493b895f1e7215ccb3b4f51902a198c4d3c68f0cf219fc33d84d309ae27c45568627134d3bfe0729570934f617c4d34eb9902a261c75c880d105d261e4c38eb909a21a443498eff1dfa49aa4c3c4d12215205654588150b461344269854f0aa208cc40686b90d62009400986c30e6602dc05a8edf130e020c3e981b30bd93d3605a87329e87124493b895f1fae3ce240ac5a3102a168c26984d10aa22a6c2d589830c4e02cc4d34f3ba51a59da76fc4d109ae199476f85e91e6b1eec0c096ec9dbf134426b98da9d970364b934eb989a2445a40ac4d509a2135c33685e72f1a16643dd874d01b2205275ac54d0e713ac61f894629d471aac35a877a9d431c2c9f24e9f80de509a74dc14d01253a5e02b81510a6e025a748c05d005e4cf2746c6cf0e55396e3e895949c13123c3ae865b1025256eac79784927f1b9440b937c8fdf1b4c75047b58f6a42642fe91208f6b17ec2fc90a28ecf17a4ad985ea8e0b1c14892852122311c16299851b223519463cc873d12b519362a594c28c7f1d049b1877687b70f6c69387231a250f6e39287291cb500163b380050ca26424c8f94950c7e3d341de8f7b0ffa1fcc1ed463f8ff6200c1edcf7d0e0e3de2002d91f0ca252541ed83bd0c7e00143f787390e09001632883db323e52541de9539321200142a485470a761ed432885470c7e1fbc326463fb23e0014328949507b654e41de863f25ca14ec2a3854932121ed44018f088f6b3b7c7a88e9b1e92641c38a8f350b420b1c3da463f8c8e18fc41286988e0b3d7c326c8031f110f6ec8f865107b61bbc67f863f0c9a17aa1edc65107b6151c38299231ea11c1632883db0a8e64944008f8287b7647c328949508ca11cc1e581a9000a4b941ed8e9f0e0a641cc8f8721000a24fc1679896927f1944c8487150e1a647c0028e971d223ac416287971a291c16403893f1ebd0f6ec8f8651292a119423983cb03523a3439099090de20014c0787050e0e1c2c1ed8e9b1e923d4c7ab8f5b1e6a132c39e93f104ce23fc7ac86d10f4e24c21edc47308da1c1c385840907b63ad467e8b85083e34121edc6470c9a183474b8eb91d460f6c2fc8e089d6b1c2c38382c30ff63d0a74fce9f1f053a2629f94968ecf647c3288e9d0ece3c323dac85931d64f123b3cf3b0b461944c84991f0f6a639c3b38ecb0a961c147448eb10ae23ad2765c5a30c8e18fc34b86510b461d9cc8f98e7100e20bc7b38eca9e7702042d1865132121ed47b694e50f323e442aa870f1e753e4638287071f221fec7ab54e58ca2168c3b3991f31ce191c31f86971d953e0667f94309edb19443778051323e18fc32696809ecf1e747c44f3b8f3a1e647c04ecb900e) (ReplayFast.packedGroup 6 0x529e03b8508a9371d0438786c68057015c0158e9aa93344ac82c81511f91521e2429878a8f325744b392151122094ca11d76b1e823ce2a01c68729114f9633385c10d354ea60e981dd13651c4638883591d620aca910c743019e158a009c013244104be009812ea6ff004cb61536b802662129a9c0132dc94cf60099858a66b004cb75530980265c1a97ac0132f714bae0099486827b004c09e461b8026186a95cc01325714b160099640a587004c96147cf80261f3a93ec013258949be00995c8a2c3004c8b0526b80264d4a84cc01326111b1e00986c6804f004c013507f8a565e42826c33d26d53dee96886b50ac5021602d808515193dce28e949b1d59344e32592e5292a3dcc689924703520ef4a184d138dde344c9f38f731f7a41349728587205615fc88c81530a6a2e1456f8f7b02de4ff4873504d841a084483f8cff21f1344e7b992e50abe15fc2c3865300a252543778d1319fe06a40ce92eb21323ef4382904d312e43e284cd2e50afe161c3298005294e01dcb2b816f1f2e2c32689cf730c8a4b942bf877f0b0e194c3258051292a0014a1883bd248e4264a53965730ca344c3148b8aa1333ef4382904d03f22e127b9c01325ca157c325949500a21bbc13687391ee602fc013838529c2085caac909921f13dce7b980712133200c88d504d800a44648158fbd22360b3c0a982c70a6e43e487382d900ea05bc59e4f7b853a4b942af857f0b0e192c02894950dde49ac8268f7b27ce3ef416190f92a4e54c4a18504d84da49bc02a806d1ee601c403591192056426488d904d029e0f64063893326fe447a937c013017e009c1c294e12ab21ce488d526b80260a742af864b04da1c6c1628f7b1ee602fc013838529c2085caac90f89ef7595ca988f809ee701c487c80c31f013d660b1972a9eaf01c4a3c4f4d82a24cd2764c04d29553a361768ec88beb5a7494a44fd8e0601a42fa84fd1d193b1e4ca8a311ed228e2565c02f00b2026255fd56f0c1d2ae655c8abf1a761d6c6a14abf8eca1d746f04ab99bc635143af8df6951f2a3c3ae8a909567107cbb64aada71223ccc8e4a9b85c253ca546c05b2d052a2e160805b005e3bdcb4180870686052c97a4a7b9e6e3c82529cdad0f0e39d23fcc7f91b3d291e17b8720943f05a4bac417982f249bc22e84c493eb1294241865d13e35c0c11d49e9885653924f2d2f7242e3f8a4eac5b52609271e0639422936f09dc19349b3802603dca4c49ab802603fca014815a12a3ee40ff907a8d73004c7b9802701e606ca26ec4dd170610b45bf44dd886610e467844d78062137404b44d3801e4ea2268c22507da0872012c67f0d1e24b447684871ead006e0d095cc8027006c559802514f6004c26984d127ca135c35c8f5913d2261c4449551102a62447a681812401205635c84d700362acc00984d12aa206a47ac8ec71029267621f94e88d731ae400d861915651ae626b8f591519135e53d801b15661ae432d865909ae226c4ba98a11356186455644d780362acc35c84d714f647fc4d9865b106e00949f284d3133a238c9088987314217f455644d780362acc32e80250026134426b9619136d26ce00d8ab30026134426b9619138d267655f8821133a287a4d5c01b106e29ec559802527ca004c26987d50c2607844d5898711c62a6c54a8a1f10422afa4d5c0250fba279235cc01b156629ec01293e50d72168c3478923242a48444f88a7b00362acc01293e50d72168c34789232422628449688ed242a004c26884d7135647fc2fe961913aa1fecbfa49ab804a26aa35cc6b9002526ae3ed89f4934f11fcae7499d94f626662538aa08afb10b42be4025b01a2664012801309a6135c30c8f6b13a926661168a7b0906269c30c8999100e19bc7bd8ec724d61f440c0868b14a6600490049998026134c26b8f6b15952646476898d890663d2361c4b703b210fca8a46b1906e50aa2f7c1392c650096a4280130d621b0c123933d0bdd004ec068013004a189c4c64025957200940d7927c804b1ac436189ab0fa6291c54586790d16189c4ce84d31332264423f9651130e238a009c2330026189c4d94013804a004c7638f7b0fa206ca4cec6271339606e23f981a930f485490891ff130e576ac0dc42b0981603e3458f0293e3134caed87d50c2606d48ff89f0b01b006c55957f58906577abe0c439094e4b3a523d7c1087210cc52357c1933a10b44cc485d85922172bd7c67d2aa55e262da9785896263eabb9d0f322860d2c82c46bf8cfa1afab64c16b2475460e71082bf059a460a4e7c9cf21c53d3635886c309a23d32b48d03321ba0c8489c50d5a0564354190911cad03038c81c48df8962237ab3fc1090b314a1e9439306acb3129c21c945aac1704e4bc545ef89a2135c0d185ee93873fec4e190029e0704e47815595b03a488a54ac4a51541270e28b9010902b270c40a8a94a37f46fc8e6851723b94d7e246935e8d73134c26886b8aae344642fd909a957319c4bd746b98aa21ae435884d309a22ae42a75561894a5cf2a92c4852bf15396c5992172ca126ce4d989a71319530e32e848331f1518e32d848531f150beab088e4921b2434493457d8afa1302a13d86d12494fc624d92aea7cb19fc4f849c78cba19644e349ab8c4e18644d553c5a90a1f4a918c7dd2279258e11c92773151115621687c1090a)) (q (ReplayFast.packedGroup 6 0x1224c1340df8b7a1a7204ec22b100e1274426408d811a045c04e87bb2e860bec39d409d811a09bc139809d26ea5eaa04ec26d2e8609bc04681170576037c1e9812f204640948138f930db20e6c0178287113e229c91e840f27960274815903728661444ac3412f8296023408b87bb0d821acc0088019003e044c09789930ef23c3430d8a5714b21d7440090fe8c37004400f811313260dc43e0822b0d761acc362827304da12d4540842d1df6434430d839f047e41ea4c9c22b1491045ec8680df0296004400f8117145e044c75f82711d825d0c046827304de101c23d9027204a09b48118a41203e0e641078993044a200c17d902e9327265c4c589930fa23f644d74a41878617949c69029042600f436d8f930a5e61c49ed4a2f84de023413984090d661b145178807278928be11586b3002209c400c8273003e4cf423d849d26f9045e0a58011003e037c81a81131e2e3c54520801f0022023400c814b01be40d4089812f2206045c54784b5306e415c517842d30ba279a517c9e1024a28ba547c117003e004400c812f1e2e09b486f91031e2a09bc1388273080e11ec0da823f210a0e6450b8a4514b227842528aa109f2238c31694a0822f007c0088019025e3c5c13690df22063c54137827104e612dc79e847b047e42141cc8a450872265a046d7430576037c0a586b304de004413886c504e6007c1e9843d08822a74089822b011a2a443e98f1721e2045c25b847b047e421417c82f722662a3c7e34117ae861acc362843d15221f4c046814b003e0f4c06f8441153a0064bd581410296004400f834304de43c408b82bb20ae018417b82a11f8e22b4956815122520be42c691333242444a548c14b0022007c1e980df2e8610f42208a9d022608ac403849d321a2132046c14b0022007c1e980df2e8610f42208a9d022608ac0468a49900e290624e9910811b5d0c21e84411d9e1eec0a58011003e0f4c06f8a9d0226045c33a8f0d011a18a452484e50c42179c2e88a50811b10f42208ecf0f7608ac15d826d07a6121c3e08a811dea0be45208f09109a08fc046939520ee43640ff87f121220fec870408d8aca09bc13e839f1f4641e4840805b011a1bdc54882a709ca22b4757907c9e131ff47844a41896e12d44fd8a410d0a5c0277ac441003224da54eca9d24763bd2786ca170f8228b277ac6b30d8a1f4c81a82f91de71ff48174ecf932e1f044d74a9d84de409415d8011004606cc80f82f905ee40bc7c98a8f8dee016c99f82a681bf037cbd54a4bb02a238a06fc4b502961b0435d826f04e2006400f80df02821e341b040df896a287406f814b045a58e44e286c10d6609b477a87792ebe0dd4426986b08fa0be44188a7724665bc4561499f933e2a747b48a72942754644de49c581c6036491d89ca89bf456422740df8826052c137827301be643c20440df81be104c26f86bb0d8a1f9c3ea826f04e63cf44ee81e126ea5e9c50a44df81be264c21c8a1881bf104cc83826f04e60f4cc46990d0812101c767826d138a284c06f80e301b2052c0088271003209cc77a847b31d6137c05d943321aa292c1908fb51de602345474ef3935a1d744d74a4b88261aec137826d21b643b47e193cb115a4b8ca8e913b248262048978525140d137e1388ef504e609b44e284df08f5271677983211e15137e28880e301ce03640a5826f003209b400f98eb138a272c24a84e5057243545258321219e412486991651e1a1d8c47884de9e1b26bc52c842b1501292e137801904da007c86d905321da443c8b288f12a2d27164e2899f092a292c2158a729d9f641cc46990d1426038c0a586c10d66006477a877931d63b3c4264a1381c60534c8a814b0d821acc0088271003209cc77a847b31d61de47868a13017228443ae8fc29e1b09b478683211f6a0beca3958eb892e12744de98eb08562702786cfc305f6200c8974ef58d821acc13688071dea1de41908f0cb22b08ac4e5590d8296643ac46c0e3082609bc1398f3d321a26d4c469375081a26ec3ea97a6b11b038c13782731e7a26d40da81e113a61a0cc465911909a643e25a8370b11b038c4e084a5311a0942c86c0d92c3d642622e8406b20f0aecba158eb9316038c4c9582f86f260baa71c7d129c5638e3849448b1b72cf4c5ac5b10b5e2d2ac56cbe50b6a2b8ac54cbe50b522f62c4bc67f1d2562462da8cd0b10b00540058114aa5f54bc128586d8cca1394959864b0bd15bae00a800b2dd561a60d4921c87970e0c21f83cab0bf1984072945ab0b344143fb90fcb03b1a249f2580d8946611ab80c4a52e025c5ac00c4b927695ee62528483241d1da61878768867f1f4419f94caaedb19642d598f8aeb312e409c8258ae0f05d426257038cb212943b295b6802712e400956eb8d124bac09a825aadcb129c21c96cfab564834bfa55b7890a56dc26149638906258ab61c18124ee5daab31c5eb2cc6179ab5dc6891229214e4298158ad3b48548ff40138d124ed4009825cad2f104cbfa568388721214a725265a4ee257c932976aacab14ac556564187ee5aeab0cc02f057e016cb4b82a6ab9f0e4c4c255cd815a029401355c9806214ac02d96549d430b8c75055158196011c00954f3a43e52ae22e8248a77f19a4344849d098a556cb2193b504ba032c0094acb830a10acb67823491e71b6c56588f3277d) (q (ReplayFast.packedGroup 6 0x19a4403827104e61a64382899309364a0c23d89cb093e12e425b8a770906130c47188e5242249dc5078a33154648bc5304993845a052c1b898010972047c53b8807109a11f425384c311d221d40aa89c514391c16116814b100e09c4139826d102e20641a0922d08f5165e334814b100e1aec359801104e20064139801f01b2044c4c9811509361c142cb85a3104a16f439892d11efa3dbc23d849f14ee056443a89cb11d25cf22cbc14b1326004400f811502261dd433487050d2e191434885968e0b052c008801f022a1aec35980190b1a29bc34392bb09ca1cc43828a8694df052c008801f022a163434b4a59ac221a2433b814b0686201c11686c1003e0dc4905977b0ac6177c32a4a5594fe16d4c7d4a518eea0d02521c5b5298528f63ba8a72942316ac2da8aa293ef1084c4e93b893b3049426f49858906130c47188e5242a49dc11d862d0cba27dc51e971713090a7e36086bb26961174138826d06d20d9414f834102ce05ac35d86b304de09b439989d91402295c5084a01a272449c3ce913093b31aec359873304de09b452b8a110f0e28023dfc9bb0f0e276214fc29f06ca127c3df8a428813102453b4a43939629dc24184c311c6484451a8ab5244a27b2517c26f04da43bc86e82c1226128867ed82c11ffd284e10b861093f7120c330823893b727e44d68f3f15850a7e1b283690d821aec9a5829e8f8728d455a97af155d0a7e5048ab5096e09bc51a8a630f0e0a7c87747bf8d821accacf920b0eed0e7e248865b31ba0e7c27c4407880e2912354c7c30f7e1aa24dfc491083a1302203c40914aa272c2038a43131a25e6aec88e2880f272c2048a5514b226fc137827312f212dc4ed8ecf03b210443ea9461080e278647192113141276e204862714a925e64e5840914aa29644df8801081229544e58a59137e3c5c33f84a50cba25e4241826320fa516cc6e84df02e6189c02f8f40937f25e424182632dda41e44ae8969242a23b430c98f514a2290c20389e1094a19fc313825323fe017c0b99478880f09bc13984b703da5a5c2034409939627ec55d89bf0811266e21c8421133526fe13684a7137d10264ed84090d66004401186c50fa606cc90e4a0b83da37124fdc9cb08122aec25384130906130483b88e50f7649dc811976a93c71eec81149db88121aec36289db13c610fc33285d1035217a43f4866521a6500a4f1c6b30d8a1f4c34386652b02487410a95a1145e1dfa4edc9db08121acc36287d30d0e1aec4f186652b024e743bf49e38d661b143e9873a93b710244e5848304de276c22e988f2c5e278c5098a0b13f5284e137840913b61174c47962f13c6272c13689bf8cc6120c26189bf09f1282e26188e31e2a5e8a4f9d85524c1135632084d4937f1eec47296c30799267e2e08a80878f0f2479a83c68813272c4df84a70d8a1aec3f3826f04e6267c209842d081a10240da8a9d08ba12dc4ed89e114a256ac909967c93b709cc13690ce933f129c4cf96cf158d267e25386c50d761f9c24186b304de0044139826d0cc6275c83b896328b61eec3e0818101b229441e683cf087e10f422e84931416104451092cf133e61b4a6f8a8e93af120c91949bf9396129c4eb97f511c648444df49d7884229bc53387db2c1d274e4189324937f56ac55449bdab5627ca4c5c7dd1335000e001898b0c4e275a48bc4930681000e50989bf122e1f74001491794261aec36287e8800743544e98a13137e10844ed84a103fa09b44de838f03520f3484587bb000621ec48b8ec10cb656fa760c5f30d7600644eb862b286a500a4dec6b30d8a1f4c4de8ec12355274e4ed8a13137e108482b90d113a5435650989bf13a610844ed90d1890a48ca82bca13137e10844ed84a1090a415c0da81db136a4344316952ea1a3276c2428a13137e12842109057036a076c4da907d13ae08544ed848531ea239490e895f2e1941f633f952ea0af276c50990d113ae196c83e89bf21aa1eec0d486bb20ae17b47ab821ca1ab196c21084a12b7d43463438a130d761b143f493b6a0fb284c4df842113b612844de8ec12b7d284e4ed86b30d8a284c4e981e120fa26d425290d10fa626f42168ec12122275cadf86870cae5684ac090d3945e4e92868c26f04e609b421f976708ba433e0d483c6a123196c842c485085a4d6c950507d942658e44e94a13a0fa10fc509507d8be61aec35980190d8a41f43e989bd085a3b0495d91910bf21f9c8d5507d8be61aec13786c504e609b40d483c708ba1f9c204507b9e621dea83cc65b2e9541debc984c0a0af1aec36287e90c2541264af960693c7129425089e2a047060490e4a1788fe120450b4fd98cfa20b27dbc3010f0e3d2a7dac65b09f13cf633b91b0945b123c7494a25943227745168a251452286c24298969e2f1f044f04f158fba29ba786c5c30efd3c262a485ec9df720b43cc868e9deb1aec35987329d831f044ed4eaf91c61a1cc1d4a9d84de0064011827303e65eb40fb4a91a41a2552547c73514ad2a06333959694af63f47db90eb057e4362524c6bb0d6609bc13690e321ea0b0415f913731ca3f2a4d7d0e3220e0e644d74a41829609bc1388019003e5d7c0a08361096a298a4c4c989024a28fa517c6bb00324bb24d7c39b2dd9265e2de86949327004400f811310425eca30dc1b52cf904be22d9534822f) (ReplayFast.packedGroup 6 0x57c413690e3006a127c35d86b331a202342b280c90576098c89b87310a225ae2131c7972b6d032613690e304de43d435d86b30e6644dc1608a08811b12e401a87810d821aec3598777144a5bc41b18732806b5d7c8a288310d821aec9a5803505763bd4517403587ae451414f80c91f8a059c819816d224e098c0b09055018e09b486e803513120dec3d08f0f011a203424f8345069e205c8a0835b063a236c45987a9072a22944a887c486b700d41ef434f84da5a4451489ff05f62802131c6c10d660d6a064d14504da43741bd83d7053e2624046845d0d821aec3598011003e0afc064837f07ae0a7c06c923b04c628641ea848d1381098e06c923b07ae262413690dd053e032415f83450f423c3c24f8262819309b486e802f13120afc8a2837b07ae0a7c04686c10d6641540b2815d224e40cc1a780c906b715942b8877b22710d3e1eb905502ba48ec1ad87a1118e0a7c787849f069e28c4131c263130a236a064c31701920f7e98b932284c709b486e802f13120afc8a2837b0f42231c1eb829f093e117422c8451098623a4428826320aa0d3c1ad815d147e2854819832111661e7c44f923d1ded098e13690dd057e45141bd83d7011a1b0435d86b30022007c131837fa06605ac893837f0ef6046c89c86772c22208c2f291110ad657221bfc16b224e00bc15f837b0aca19cc3ac95c9104644e4888837f2262280429b8e97287e56721bfd24127be14449eb911e84c7047c040914504da43741bd83d701b205bc2d1826286f71b5436c83e122710d1618b834513fe0d9c50a4263818e09b486e802f057e01848a2880d0d76098c459889f114a229c1ef8951081e44c43d1945112f6144441d924106f60dfc3e2914091670a141439139072a0f8640b914087bf1bdc030889f114e48f420782a728a20f841ef85110a4a450c8509433223d0f563d088c707ae451414f8f0f04da437424f845d0d821acc53f8a1907aa205c3bd91410db2268c88088bf14060d9c17c82f7146244c47e28301005e236c1ca88b3224e16fc3918a70917f1aec15d9271145d22ce13690dd14060a1c1b382f905ee229c51891311f8a103c74b834e8eb315940b385951f8a444415f95c887ab0f5c14f8a1914fe1e84787826d21ba2624046849f22725a443ac875f063205ac0b388db224e28047e282bf2b92280c88882f927be440488f83d511651e861eb829f04da43744c4808d093e117435d88bf11c625244c78995098629fc50c87a10e9a1d643af969114e605ac0b38673224e28047e28823057e572492084e522211e86787826d21ba451404691390f3e0ca43d088170582036401a85a32282280c4d1910105ee3f140b7805b0a6e047cb4249a384e609b4209839b079229124cac26d21ba0f5c36086b3132a2864246831f138241ec89c499587ae1b04359827304da26142278481142e48ecb088f3108260f240b585e50ef6286c89391110ad644e24c7c94911c6114c2618a7f14320c0418c8a310f3e0d9c1608a0293131b0435d826f269643ba4c2c481090626e23e1c5c326b91e3e330945a87af02344bf4237a46e4892046c08d14ed050620a8379159d02360a08aaf011a48ec06c849d013a050411b8481011a0504bc38a1c846f127c26188e311d2485443a8237156a27b42da91ff02b2081c12389a2846f238c90884b90f8502364e58271100e1e3c11b84b904e608b423d849b011a052c008801f022611f44ca826f0cba29dc4c29025047649dc472844f09860f5c531498581c6287211bc9cb046e26544c78237132a09c413680d901ca038c42a89bb13d5215624184a50cfe530c261814f2ded08de4ca827104da27044f38a7f0cfe16d4b158a19093608dc06c80e5147a0d0211bc9950cfe29fc2da89c12c56286424d865d0d1e249493b827304da08ec11b8489030229143e883ce8f1f26543c78985146227044f38a7f0cba19fc7f185b510a926163c789951312128c4ca878f0282052c4c489ad136a1974138826d2e36261490289eb01b226ee4ee849b14a126b60a59837024a20dc82d4989937628fc52189de8f1f05043c798c52f551e3e3c7822d132a201c4d6849f094e2134539849b131126b6508865d13362954518499b8cba1efe241989e8f1f050436086bb0f1e1efc41b9144932b0504557498f93ea27b24c5c48331b926264e08a1914fe58d433e9277124a4ee22b7c4891e5d050653b8141013a29bc2b784b9096a266c22788e324222624520967513d926264c7898b215515be0a0856f14b228d22b7ca7714de050404e849f0ade10e44c4844f11c648444ca87d5215657b44ef499594ee29bc0a0809d093e15bc21c84bb04de26f44ca840c9313052c4fc86851312137a4cac44f11c648540da967d13d915be4d689950ade263a4dec141013a127c53b8a6f082626f433c86871d8e113c47192152422554c4ed49bd8282027453b84bb07e6104c537849f276e3b1c22788e311d2484443a923b0efe03642d18155024a26f2537c8d302812986c4584bc94670efc22444c78b5a131c50749c5896a10424c9d20d245d1c169068f4e8b2f29fc3c38a3082835d7c00c801f0296165c0a0826f04e21c141b0849f14ee29044e584830986238c90895bd13d91c162cb8a77094e272c24184c311c648544f68fe31469165e34486690d2e168c344822d0b2e)))) (q (q (ReplayFast.packedGroup 6 0x99c03690a30f6a05cca26431fa0b23ba489086e10a9624cc8a1912b0a364fcc4808945063e40dc0a789c71d425dca18fd14327f248fc89e97730ca1024e0429059210e020402b802d041a024c12a82bb05f20bbc1719105044a43841cc82812256526429a80950392216c89092e30a7a0a1c56f86d5140205ba140d0f320b2015c4a790371d36216c42c92e3247a0a041438285062a1a8489e82a501365dca12ad0590dc209544a785470b3a4f9c81b91432242148ca7c4255a0b2020489594990a6a0c7c0e4c057012a2164993934f29ee43cc9e391428127421c106802d010a416402b80810016024c851807b00f2448487985230e06072412a949926a10956370894f0a8e167481b94f922850726291802d00ae0aec17c82ef289e3d3488290e110b644ac971894f1d6e54dc81b83212279024e843820d005a021482c8057010206d410e825505760be4171910521e607240158093206e253ca4c425581020954870835f21e601fc15f87090a7a2e14a8d853522550d7e82c805701021c2c03e951b22421ed4a4c852328410956005808120b25b5c81b814d04aa01fc30987b50e162b94a8d816e84ab5b5cafd84f70e1214f4a7f951b1a264bea042d087010a002c039806b00ee01d48518fc9224243cc0ff802d03ee438417794db2ff2279c291856926664d0a042cf1d1e36021487092e7224225448798051210e056c7e4802d041a148c17795fb2dae536cbfc913d206e0c54199832d0ad2216c42c8863264e4d0c3da88c92256054ca7a8571228603c41af80c5029209549a948c985de151c39c456980b63c6cac38095220a052c921835a810b421c04293fd21e502160ad8fc9057e2324890853d26225524a829143225602140ae9037132a44f4a0782f9220a14d42b448c982b63f2401c8841225605944a79037041a148c15f805b013255ec42c913d22ca003475b484182b63f2415f80850a3e052c0ae8a8d2cd640dc42d914325c60d7c9ec8285227907de0ad8fc9057e00bc0398077214655548904085810a44d40ad8fc90a6a021489a81f705f244140ad8fc9005e016c15f82110132216499393df0b274d3c890456982b63f2401782bf00b6084404c8859264e17cc9a1831fa5ce44820fbc085226a056c7e482bf00b614d418f853d224207dc2f99343120e51a442f9513323a0d0c9f0903683ef021489a815b1f920afc017831f0a7a4484aaa90a30a6a164c843817500b63c6c78e856910b2647404c903703fa277c494937303ee12dc4264569810a44d40ad8fc9063e14f489085350ad1164e042913502b63f2415f805b2a86513a18fc085226a056c7e482bf0a6a00bc02d86e11e363c745858a0702a640dc02580cb0b2613d401385870baa195442093112242459442c89df0131056e035816105f65022042c085206e032c0ae93bb227a1e7418f8fc90a6601ac0ae804b05821bdc367872b127624e4971923d02b6448429f80bd01760bdc882931329da284218fc085206e057406593bb227a1e7416086cf023e3c6401785372b3a3b5c49d893906864b8c91e8087050e0c7c18c88c91dba448403b936c810b047c78c891f1f92016c29b81531daa021248fc2c10d9e01ac0b08045142a4484034891f22860d7c50b8a19126a27a250cc0b706e5285e02289ea942b01140b0806b0a7e27ae4f580bc9423421c10990a28eab44ac3aa914294034fe489e43c1857628043fe91472a0255b41e083b1220a4cec1678fc8940354e4351c7fd228d16ee88a86cd09920aec2888f1b1e3a1c9440187fd220a451c06190e104ca00f416090f314024164508854328fa5054a87912b21460f4c351805f03fa0864843953d240605cc47888f511f618644248881121240f42dd4a118e36280482c94ad2286445428891210a9e4fcc0b688ff2a564ab4971831511de1e84843838f268d28060b0835706e527fe0b089f993d6200c3fe9105228e030c1ba90e1062a53524f5c2f713d3200c88249e780e601dc3da49df841a081c8439515214527763228643261a5ce4af049db8b7a5e324e0c49d313526f636f86dd103926ee12d82590c7252aa4dcc0311e5126d6018852f287926b629795469347003c00581f6932b15c436a82852d8a63fa178c0c305e23e024c7c48f3155262624188e311ca485493b91ff040608e21cac47f0729261623f89e88d97001476444798d9611e24bdc41931a525460029528917f1994af348b380823b4a04ec09d277d229e3329580914b125c72d47c585ca3a7a3dcc2fb1d69147628e8eac8f4719ccc6447a18db663823c8c00529b916262c492208eb31db4b5347558a8651ba192c4870649163e20d97ec87cf201c98143e18952566a1efc7152fb10f5623396d8872b10541f3438bad822fc21bfc4a32c450dee243875486b70014a7d434f891e5ca216cc00505b10d160029150863b12acb9a4263a4160dd2088c38b0f71032624e92830eea0444af295392b95023624e858f2bd100d62ea85e880470e240e99374803f201cc1e40198fba5cca008c3430d821aec3c887872289000e35d86c50022000c3f3914b00321f6c51c40198d8a1aec3f3914b04de43d400c8023097212d40fd90a507ca1f6c5334011806a1aec3628597096a1fa48ca8a5e800728d422e80110032008c00f95f1011a198c32d865f0006573c7988a9e811b) (q (ReplayFast.packedGroup 6 0x1e4487086db0e162f741e98039210e13dc28987b52405019e01f802f222a3c6c3c890e10db61c2c5ee806f0072421caa791210a26515c478932727e6018ea56914280731c2c137802f1e363c7401c85f300c6019c7e4806f17ba0104a099653096a1ed40ba8213116653041fe802722c2487c18686430c72191423d80d7291e1ae2033c063225600bc88a8f1b010200c429580672146016404c90e12a4e1b2ca9c910500ea451c10294990dae025442d92ad265215ac2b6913d05ba40da04cc0672146018c89580810e163c6c78e80c5220a4ff482c809905660fc41f5836d284a0dca062c02f222a14ac10282c911e5019e01c85f30e1601e403392bb2241019e0a391050e165c24062802f00c6020427b85510225018e01c870b005e44540338fc900c6150489087b500ba051cb849105018a26b497f914680c7019c7e4802f222a00e42f9850d224214643859673227a09bc78d87b5028e01e4b8491050d96018c062821121c24164abd818a80cf00e42f9854d282617c43da40398072549c870806703923f242a687c4839300bc88a803d028e428c02c815b11ee23ec48c885f318214bc10380950c56052c346914b2a5620e494185c882b700bc88a98c127aa451a033c02f222a00e4a9390e12256019cb2994fd00aa01bc8908fc90a3213ec47f92ad20fe44f436e966880cf00bc88a80392a4e438401e81472146056c7e487c50a221514890806709f623fc95686153182451a0adc0392a4e43840ad912b0133054401791150a560d648a180990ad65e443cc9152822744ac01791150a563b6c1ac8d15227a1e648a1403980721ce2031d105018a0ba4385802f222a00c428c83592d32450c39a90e127e61b7c47f98f3228d00e601c8fc9220a3c6c2888063224201f4a7e86cb018a43849fe802f222a1b6c7e4821120b2015c4dc40c59e363c7416490e1009a536cbfc8355075e4972031c0391f9201742889105005e445427d88ff120e4ab442f93d52afe451ca9c90e0807309bc03780412ca60d0c01c85f102ea22cc2888545004e052c0999121018a4164031940d09f500e603796530e162f7478d879121c2428ca7480390a2215342a2912b2242019c089415ba7fa4162089c02f222a13ec47f92ad2f220266495913c8073010403796531e361e44870802f222a52fc1b282e909ee14543098d111bae09dc6b1402f805e3f2408991350072501487940398072044c89a802f1f92152c04c9121053a01a438181c90be2428c3da815b0c9a0c7cbb9872104321404882890707b23b620e4c113226a00bc09fc2fb1f9102660178fc91dd2044c89a402f8072044c89a802f21c2549c88285e5012720048a3402f822644d404991210a7a548c87995212146081c01781f725b900be01c8113226a024c890952321e60afc2f291470e1200bc04c912b2a360a0417c839b2209026601c8113226a024c890952321e6016c15f85e5228e00bc29a809910b64b8c9f3951d05f24412049c02f022644d4040852301260aec15f82c921e644149fe870b028e4164a8d90a32932081c1af81c88127148c02e84f7005e024c85187b5040e506c04c4093812643cc01c8113226a051c88284ff0511024e01c8113226a148c12a802f009e3c6c78e95550e06428c049912b129e3adc2bf9037227a178c36a8285064255ec44f96191d2207f491e83d302960534a8990590686095c09f4093805e044c049913484ab00bc01c8113226a1b8402794ff09ea44842a3912b04aa43cc15f8093aaaa1c0c851809320b201cc42042558072044c89a804f29fe44842f2914709fe441401782e7028e428c10393fd06be095227fc6d9005e55fc1cd82c911410a262f291468317545481b41138072179435140858dde33fa01cc085226a0a24882818b010a44d40899121051244141ca80391f92421c0168f190d9e0b3427f90f300b616849b7885b10b206d4971923d043a0a1c153838f07a6112227fc085226a00e47e482cd0d9e044c8908289220a0e54843820d0a7200b4a2e807d05be428c10e93b1170a53f402c91430a760d5c895949912790e5637b86f321e6450c03e82df27610a2604288032269044e042913513d2021489a908700723f24089818ba1c20144a9886a28227104c02e86f509ee083429c802d1e321b3c166809910b621649719327050e13fc8ae838f0f6a4dbc87982df07ee111a01cc085226a421c022859d21c21b3c32886a122421bd4401910505ee218c47f8903120e21ec971888528d20e5401c90a3042e515422590f307a60b049e54039807209940b98067040617eca1d945f07a60314225844701660e3c144818b062a03741198113206d0e562ce90e10ca21a848908085226a200c88282f710c6240c44288ff10f6421c01c804529be428c3da861302e6019c101943b1c4e34440c782c10729218e04291350dea01148ae90a329be51fc2a481612256147482c46a18b3a1a8487046fb913a43ca350c085226a011429f80711006441417b80bd1eae052c0b08167113a1c3c82c903721e645d48a14651808a021489a85110a4214cc890912b00e205b44f5459d810a44d44f4856981861a8a1ccd31d22950ba644e91208127147c7a64085810a4164370908701263f2477480450a960bec49991212286132c03186fb063e253c174816d206e43cc05e8033018e) (ReplayFast.packedGroup 6 0x441404990e080eb00ec01c9135005e16ea037c039226a0b1c1608fc91e5a4382024c03b005e00e489a804921e60b1c0374049807600bc01c913500924384166806f8b763f22024c075057600bc88a8039226a1b3478d806f2762450c3cb82d9009240dc3f7857311ea25049ff8315078101d601c89e9226901be15d8039226a00bc88a8f1b1e3a0054005807500de01f482c8fc922420b3c8829349018a0cd419690370e2202543f740c5a6920a4c14b83a90d561ab496c82b306263ac2049c6e9066e57ec14a800d00160ed41d482b725b21ad41898eb1056101a654590f2807700ec7e48039226a00bc88a8069010f4ab4c90406980763f2401c9135005e445447f8069058e1c74879889d269a4482034c8ad10b600ec7e4802f222a00e489a86cd1e4e1ff44019121228e44141ca80592a6617d40fe8207210e428c1df945d089243cc1e982a680b3016c02c90f328ba428a01dc03b21e60b84687803b21e600e489a808721c20b2c88287c5210e52b48a1806922421bd4017911511de23c4993915d27e6428c82c821725f1021e0349121007643cc16d8043007244d40179115295a48fc4a3816d228640dc82c912b0f36244a034c03b0df5019e1c49604807700ec8708039226a019c16285692209019e01d90e100ce3cb489e40678076438401c91350dee00bc88a86cd00ce1cac49d92ad0fde40dc034912105da059c80e4069805e445401c91350dee1b3447e8067807643840218039226a00bc88a879d22560bb4746816d0e42448405e8067255a1fbc81b83352e9a62bc9e9829280cf01a447f949e807700e489a86f7005e4454160803b2242031449d949d00ce44f43ce87970ea9019e0338399228d019e01c87fd226900ee0179115007a00e489a82c10d9a00ec17b910500ce23fc48392e328d20a1c20d93ca80cf00e489a8069293d00ee034802f222a00e489a803b225605b4a4f803d058223fc48392e328d2021ca89831506d500ee0179115007a00e489a82c10d9a13f4585816702c240dc82c90af2782147201cc03921e6019c870811300763f2401791152a7a23c499380930a8a164a04ac8b52285024e04a873880cf019c84395270125019e01d8fc900ce00ec7e4941d2242044c01c90f3005e44549a788ff255a4c642b5856d227a0bd481b4093a20a0254a9c80928227544404ac03b027d019e3dc912a807700bc88a852f0076441401c90f3005e44540338095210e044c17990e08227016c36d82bf0be90256033803b220a00e4879952721c20be408980950bee44f2089c2f92a81025615f802f222a1b6c02d80311e363c748a393d5136a535447888fb03fa081c18a8321247a217c42590a3206e2a341438175008e052c1c781b306de08fc120834306ba0d4c2f382a108f6174c1e9954a80cf450c033913d0e7a00bc88a86d3007243cc37e803b220a016c018826709923c6404a952721c20afc089914727aa26d4a6a88f111f6081c91e892f10960a9415387a9050e0d24c1f88d7305d044e01c90f30076441404a952721c20afc033913d005e4454369805b077e0be44dc809983fa113204ac03921e600bc88a8067227a1b4c843929511e24c9c02d85f5057e4384b6b90370062083447d885f012a053482c8153022644aa033c03b220a00e4879805b005e4454018806705760afc870952732020cdc84383bd041a451ca7788fb10be5d0c04a40678076441401c90f300b600bc88a806721c2549c84385f50dae451c1de990080cf00e487991430076441402d802f222a00c436d85f505f2421c033912b013240dca8590592a0a05948909555214608541ba83152646227c993815a81330cf4a844067807243cc02d802f222a1b6c2fa90870076441417c86fd00622ab4a86903720b20cf40ae80992d360dba01dc03921e600bc88a80310076019c458840f2b0d00ee01d90e1005e4454288851922421c24b4c4067807243cc0179115006261c4033415ba68617cc96d40678076438401791150062019c890815b214601ec96f93d52256451c0c586d3227a64041e2908726325b5c2b69036831700bc88a932928ae15ac2b69087227a0ecc81b415b8076438401c90f30586016c017911507b253b415086fd0686450c9ec913d0fde5b5c81b4067807243cc01791150062019c483885f2b0d019e01c934f21e500ee01d806710b6031695680c4822754142c940c5805e54f488a4099805e4454a8b8565007243cc02d8031155a41fc81b913d008e507c82691432a1a4162033c03921e600bc88a803b0062561a01dc02f0a5e445201cc2e3005e445401c908700ce3f2401d90e127fa416402b8099220a544442e40998076438404c80671f9200e4843814702b6630485188f7228e05cc43f8f22807700ec0338fc927fa5b5c82c814d206d00ee04c80671f9200bc88a8039210e00ec38593fd20b2015c062885b255a4b8c0ad910502265514870411385923aca062d511012902660338fc90072421c10581ff220a051c8514067805e445401c908700763c6c3c8806f21c2594c1a18067206e4ff482c80c70f7244ac2b6814f295a450c04c80f1064244f476d85110a8a271c89040998ada1b6c4338865128623d4c7f9389227a144476d406780de02649fe806681331534b474067a0b201bc89580670132505c8904099a146017c01791151e36))) (q (ReplayFast.packedGroup 6 0x4eda3aac2b7004e13c42f447418fa24a0a39fd71512dd1cd653d86548db307f436c472b8a0e1424355800b09e91c8627a88a68e3b18745554711ac62076c9db85d10e07183c38983d08027126490480f9098a042c00946fb89922a22120c3d304811bd63f580008db318a44d24651808a01c405d459d83021942264c4c90b861b62265d3790d39132655b898109961b642de85a314f22a642ce84c9139a2af404e84b70972299451b86f3a45e108491b44c9890a197c26446e989da58f236dc4e52e165efc0c088172fc208d22bac2f905ee155a120c7eb0481132626484cd0b5a1d6c2ba95f88b2713942c987bb2dc663643a68ecb26191b66332935d09951b5e21089548997132c4f746d38d1219ac34d46518fa248722cec4c9099a283c3308efe8997167432884cb0cd229e49d28aab0c4254644d296e714991b3634284b32ac2238c90a921104a242acad581b50faa4edc555459d8b3a2a62328c59d0b7a2a622cec59d0d0e132c36986690ca226022cec6cd0d0a08a45558a79134a5464ae98a4d12de585c2ce866113991b3626586d30cd226042e193a50d991b5621c97f48da712cc26586d3134a29e4b8d88d313991b4e53c86211e9e3abc55546cd8c422aaa365c4390d8f1214b2846c58cd61a5a360c65f0d7f1d6cadb46bb8cce265a265c8310d3a132426591230a76445a35cc0b304391ace05982208d471d6cb3b46a1890a5d2c3fa96508ca3170c34b464d8d16568230acdb1024a33422fbc7131ead17d63dd98bc8be3189c5e5412f894e0c04240812e8a3317c48e1851923a917c62988525236d16ee9cc84dc8b43197c35f459d899a133c45e459789065e7a2c9c66d2dda49240c08967233652c22b4c421084e106c5d9451d8cd2208a280c34922b6035a27fc68905d2097227ec65b2b06575a140c03d050113ee25384850cb613043fd88012afa628227bc67d0d1d13860ec9633043604c409a82b682f308ac0bc865489b720e489644098902627a203d017234e0b0c8c344058bfa17e485b43f182ce0fae18680d687cf009c0d980f9302d0f7e24c824887b30c1c1b043d788ce215a1e0c8eb121e238c90884a70cfa196c77d8074876b0424ae143b3ab3e584c75195e8875f0304ba943a98b6a58aa1cfd0b70bf242ea02cc6e50e860a22001c00300b10e660019514872b000cb75436f800657321b5c00327510d7e001949a8027000c0094349800626aa18fc00313650c4e001936a85eb000c99a42f380064c22174c00325e90b9e00192ea85c3000c1ef413d800604f216ec00307cd0b6e00192b885b3000cb3742c980064b1215bc00325850ace00187ce8547000c93e42a1800649ba14fc00322c10a5600189208527000c84c428980061b1a013c003004d0a06a9e86db29ad09ce9f7881e84e3090c122845d0c720972137c47f313d09b6258922884af23b4b3842558cd64e92120c7df0001000e0018ab484174c2c90b91f8800729dcbaf8003094e082c3c38a3506ce0d945048a1d086e120425f88e3048209bc13881392ccd0906908826f04e227b485587dd14c612d4c0a420baebe000c35d86b304e209cc10583690e6628243928f7f23d220c414f801e841729dc2538a1d0902130c4719211244656ac41489ed15521f74b1c8a62840b1f748f341f786025e3a0e4d20d1529062e89b82c121e9056e24793070eca4e1a09fd1831c424554163916c8227113c92b837a818b1f0427c4069a4224854342806904a102562da98f681271f7400040878fb60002001cab500060f5c55d400387ae20c400140118eb6197c25395b68007021c4bf83d7012610241c985b5225a29240018a0306c600442cb914480231b049b04003a25a292413690e31e423c7c13790f50d761acc362827313960044001884d27864dfc19d9039080e44fc14289af073e227c20984a1247a113c15188e90dee1bf4ad1409387ae021c11584990022000c39f408781260f5c35986c10ef2021c89f409387ae20c2043c75d143901d632d95b680df4854908967d00d3570485540638972007a02cd2c325950126a0a8404807719cc411403982e6017c41d402f80be031ca5a4001807244d401791150a5a00e401780630076155c0318001005e00e42a9803a800300e489a8001072a27a2000c02f222a018c7e48039226a000404388ac800300e489a804900c63f243fe914700d241640b2807700de01d481b800103fa0844103820d220a428c8438059077e51748798ef7054e0d0c1e98143028a4bcc00682570c0656349c6407580c63f2401c91352a3e4f8477190f280df00bc88a80631f9200e489a808710b501a601c9135005e44540318fc93242018c7e48049007244d4017911500ae138484387fd228e23ec42f884b28a254cc81b8211040e011c88290a32a62517403490e080c701240179115007244d4366806f227a01d4895879d0ad6018c395893b255a136a031c039226a1bdc379806321e501d60248039226a00bc88a816d13f101be79690e100de450c01c91350d461d04017911500921b948a58817253e1ddc18a85651d7901be01791151e5a43840248039226a1b34379806f0e563bac49d406f807244d401791151e5a4384024803b0f3644ac2a1912113fe41649f98eeb11fd0126024913d00de01d47e4406f80de43cc15d8039226a3c6c78e82cf059a) (q (ReplayFast.packedGroup 6 0x23a493b88b91e725dac06c81811bca5b7424996271c9e0d044f68d1d04ea10dc92d4753ab1e28047358c511c1a585c00984a11bba1d4c92c4a01ab1e39d462c8e110eb6585c25092591bc927b672787271a3926c641889b08b6316c473949bb894626ea4f1c499300926b6c018ddc935713f47084945908e2372467c65b0d1e4a949834845908a233a199c32d066611ea3d3c7dd32251d863ee8e0c8ea71d6c3ae8d6881b739dc06d8be082ab1a1425286c10cbe1214adb84f909861d843a988e32422576c91186f90f4e1e2a06dc0db135a38dc0aa8d6f128a39d21e7d5c5079d25162538aa111c623944af8ccd13ce25144948374928b0dec6f24155938e036c4d68e37168e35bc0aa8f4f11ca49dcb268c5882ab1a2448a9801023e04ecc4988e910ea055406c871c82ab05542d188310da51e2e3c58945119d036e71b89ad13da26ac06d49b3a422488c66649aba41631644d588311e3d26ae331953b14f626ca06dce37094e121406d967113ce238a06dce37094e271c4d689ed1c6e20c421c8485168e130c472895f24ee12e49058c590cc63ce4bb592492cee26ac06c81810f761d3406d89e309e2589c53d80c108965c4c09e903e93ff202497e49e7a42a279c66649fd809a0a624d5c485098626ac47249ed93da38da4fcc17f004d27b62538485098623944af8e752bf23982009c66b002526b61b889ed135a38da4fac6291c9d26b66d6920b18b2198c25192f72b6e13e4472874d0f7649dcc4a976b01b206044d6962706e527b64e38e3713da2d1c23ece6112ae35ba01cc47d007100be23e802e8d5311f435449ef88fa508a421c47d1085002623e8008909311f4424483b88fa20ea467c47d119d237623e88dc926311f4498484788fa211a4f6c9ed1cc22d1cbca8a0e93db2d1c4f68dad25ee238c90a8fe3199927b662c8499111e27ae3f580010fba38424f4c11f036a4d522bdc0e50af527364e68ccc93cf4934708469b90621a6a4f1c5bd0b25277e10390a4939b41540928dac913322640f448738a9e1c4ca3a457b824a05544388873242a242c2bd9716938f271c739463192be6104318932a9397121425184bd11ca63443ae830124ea18c63188324938f39dc2d8c65b168e38dc4dc85a30b5616c47308e4f094e622403a87bb0e9a5b8a4ddc4a11b1926e632d8485313d26d632c84089367497c6f249b18f2626be5299144935b36b46f284a3022d26ae4af92a11bc926a66b78d1d04ee3792049c0931c39269632e8c64932f19c41ef485590aa27d24cac5b51ce92646916809c931f0e0c15a49818972600412e81d1027925fe93092571ec9223e335955b098a011c447438b892a556c33595a50356223cb68838b26a9223e25b84ff01964ed21ccd611073248ea22bc0d91e790f1ec23875f01da54b422b888f2ee10a2e249828b07060f1a4a8c4a7241e554a4a7c43910cd0f061e092f6928f128c98249438922627a49ec8ed2d3d24ee02f8127125749dc4af892a9273238c4ae84c11267200483c492f8f7650c2495c47d0922198cbb5823b2bf205cc01994f087c712cc114921524220f8c46d4929870610f47c64921890a247eabc920d31e91beeb3e86fb03d103261b180c88fe309dc16987f12c025f349d7491983365782489c47d0912130c47292770cc613e4adb8f392ed61cf406397fb0d51024e3f58092920f0f04c494903a84e4ee237dc47d0f82017cbef88ab2dda259c0b981891122073479c94a91105133e336831f09e252c2266c991125911f637d847d099e1334b1f88e50b2e29e2480c483038e1a0ca9748ff894a516a47ec743255d23ee14997be91ef128cb8d48f38fe62042264c185086649a223ec4c908fa2ac2478c499020a092a11fc5bf2fdd06b611f81ad10b20e6416d80770c99235e2fe91b488fb11f44e648c988fe63d2034caa100d2238a45ac70710fe1cca450c0fb021a009a44fc349247521fe36f86dd1381217e27285bf31b2166231bc24708ba58ba23ec67108fa19f443f885f0c46189c54989b103465c2c552865915065c74aa885d1099e1334a4292c914b64dec9cd842d274627f411486372ca1217e469885e90bb2174b08487f90fe189c30c88d3135121fe30c8ac890cf1d744c7447d88fa219a12cc2472c3e117c22e80ff01e60962433c6191555092688581070cea5f5c0c9824888fb217c33e865b099e1334123971d08ba11f43dd962f10222574466822913dd218e04f821c84e309c4b18819f03261f1242fc6271349217634585d1033606b442c958d0592009c282864c90b31a2c2e886710456096c90f94f3059211b4a254857860209b2426c4992b3109c60ed962f2c6209c4233845d026a1314c28834890831a2c3e2825b108253ca425c6770ba21f440d785ea908303cc16441998bb207940cc94c48fbf1214c7a47cf83a607741a44259ae461f1417382588e231f144dd4249849211743e2825929e6075c38882e68f8b04d409880268a0312e409e825880d301a4155837483c71ea425b867104b2487c0f186450692140438e47a9826a58b238ec2a328151c4632285008df7132455846d98b824d72366c55d0511132653c86fb0e3a1a1c3d486fb0992273436c86cd134a1c444f747a98f521bec46988312be21c723d4c9a50db21bea3cdc5c1274d1e464af92772ed6278c92447798d0e) (ReplayFast.packedGroup 6 0x37a247ec8910add09be4cd826e85bb23f416e426f831a1a34615893d18be09bc32c98c5189d09be0c6826f185524f632d92a1127a25a2537d7bf1e6a5f2a528ca5114cf188c59e4a658c46311a531c6231975297e32d865d1889145e28b912294b704946c94a598c2218340ef946c94ab19f4c2b4a518d1a172c52689ac8e07076c34587032745136e526868d0b96136a031c30700c52936c5a85b51ca5291625a844903ca441a518ca31148a145c7c84a45a23614c47de4a31a21244342928fba942f08bcbd84895808a013c10e47b3946203f401346b1969616a45a1464d894a610a2b4c67f11290fe6069856283cb0fe42b481e487f315a41fc443383de079c01341ad948206b21fcc439085a2ec20f2cbbf086637020d6c8392d7d06360f2920b031a0fe434686b10f8e212c8b184a70cfa06b40d182211e7a03e44f5864d314220b43ea87810656184c2818293124259e2326c64d12ed06b60f2818d07f206b442591630cfa19dc24c935926ca13141f385050f66238c4c38b048f67189cb4f8ad88c9b23b422ad69f164d0fe60f28b32831b482c0c6916308aa08865229550831b193424c867122c61154aa881a32e3a1bac12580f913d608849bd87b3031a58140854221a2c6126433881a3049603e44f5971d29c2285c3e5836f0a0a063403f83f90441115633881e5241661d424c9485098a06043138ad915ba11545744a1789320684a708a16949318eca73464d8c9a01dc24c82da948b56ccb8e464d8932521432695510ce2068c8b1971d04964dec07c89eb0c251936346883303ca12644cb864d00e60b6a326c11f0c2619343ea9357214a01ac7e582072a9a2b4a3b9c46f2bdd10461c184108edb1dcc3b68288946328c40134a43894e606a520c5b50b56399251fc5030e5a153a3bbd7310eed28f6935801e9473129c2588d88946f42f41038fec946b5254a7585e693873dec32a45198a32270a518d26b294528be31e80d69453010479e4a2586160d0250ec01d0bb255aa50cc92d11da610a4f5c1df13d5285e125810b81f2042a504c1df0c1e01c410e457d88fe15f434741e594124b2450c948503ca196433f920b0d1a376c23f842d2e025c4450b8da483cb482c3138bb703ca2f6250dc389003d286696485f0942f0d8c2264a1580e26022504c1ad259252145044a1191da3d3c5ba4a099966482c3138b7316de19640f24a078ac61af435a87e887bf16ac5ec41ad893219c41ef81ad0989079623f85ab313d04f634584b9243e09740f2813c940716ac71649f58b56330a1f0c7dd07c127ae0ea802693cf14142a849d183aa064c10f49cd8a0a183a4e2d7af17c926ce03b80268037126400d495b8fba4d9caeb438b85561104c1042f3855e2712070c44d14d1027671b809d01b62d1c07082f3094e0e2c1b88c59090635bc2619205199a238c3169215242226cc12982512bb61e0408f81b50faa1f7470887f1b00e0dd21c5c4a72506316424184c311c6333490a9211136659f40f490ab0f02294c0da811f0faa1f743b48e1111160abc14942f381c238dc5a3809d12b6036c62c838b1ade038c24184a70986481447188e50c5a484493b92a72bb608d43ee81811c22563c5f08acb05e637921c5d2830eea1f446f287f109062b2c4fa80d907151fc65f0958f13d50f3e2de84e50aa10bce24b891b29960e0c1e740e185e6038406d42f39c6e036c4ad89cd013a129c24e866903fa482c4e8843911c6239447492152422279c4d992a711a222e46b78ccd0f02294cbfb967d21561da408f81b50faa5f444459807053a0ab41578ea705e61fc46f249cd813a256c06d8991a41626421e7c74d102e0f3a1c5c4e52715027673a8e37168e02745018e60813b398406d809d01c3234c5f0409d9c6e256c06d8b47013a27b42538ccd154e038204ec1fd1c6e256c06d8a530f26273404e838b096e112450349cd968e05144e6438b83fa036c1c59781140f10e48804a03894e5c6c62c49f1855a222a4f6c4b90139038634285ad08723d3cbfb88e311d2048c0909215242221d4428967d105a42ac38f81b70f0a1e0c3eb88dd108e0224070815885e712741c1892905e60acc18996df1e792436486857893b3120c4f849d19542113c21c8b9a932b10e44ec495b92b639ca085c10b004d256e5a389ed12b6390463189951335256e4f680db168e16d471b89d1318a256a500c48308fe30b24adc5b512b6627c2418c5893db036c46989ec84fb09f413f8944839b0734442c885001127b63db8e7293a3274433e962b18b127464cd8c18811b20dc04649198baa2462187c361061e1dea194c0e70ebe0ca24d8c5c9135b20dc896495b8cba196462849218ee21dac14447ed8cfa25423dbc62717c11c7e38f87570f491d863ee8dfe8ea71f7470d4735af7242aa2d8c7dd1a01100e20187b70fd916863ee8e1888fb5dbc95485a0879719647364275891208ea06dc0db1ced055633386910e69036e2d880db168e26c471b81550cc60f2c25392051ade0c1c13a8e748797198c23e84a72e3613e490289ad198a1eec6b481a90d0a124c49083cb1c1911f625c958f12b6129c000971b0ec1055671b80db0b6226c45a3815518b2129cb0b920b1cea37945668d6e82ab0d0c3a98155259211f20aac9d1180605546284275b006198c24284f92b6e130c3dd874d11ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224c908892512d2488cbf8868e85b7371461f41e38f52078c09882db0e3a0a8c22f80ff06920ba4ad74ed58b5263e2769c15d24753b3e2e48f049d97124cb434ec99abe3a4c6ae4ec7861a3ada760c47f04ee5ddc22c83a097eb0aac1b048f38fd6021a033c06717e913ee24284a709f624e4472921112be23ccc504eb18cb663424d6c6b1135925e64bc98f49d2f1c9416946fb9156257490a86fa908312cc2b440678c4e019c57388410cb210242f8484180ce06344204d1397962e645f2893d878e2d7a466c75f1c91173e2e788cc8487120423f8b0e80cf019c3458f0304851a862d584088a1f1214749406780ce13de3138b7480cf189c0338ae71279019e31398a91d62189c7608923242242ac49688ed124a49dc121868d09ee3a5c03386a11a2513de760892d11da19fc32c84f7152a143a760c67f0cb262a43474bbf89025db2350ca95177d143e259867f04861a3c2878925125a257c476836509ee1a845cf4c8999121d9466e4eb7896a4d02125caeb01da2be2070c133026e009a033d211242a127440384b504560d94b3e81e9244642ac41b8367036a047c3c087d52bd250ac44586e5055a0d4496c877b07121d0c1a480d7054619c4033834904965ab422f80e09313120c75b89892ca22224104969c9d6f48042418989041e594275aca9518213ace1b38eae9d630d941214eaf889a441c26ec4dd085e4e3a50bca17004d31ae3af8c6a9d5b16a462e4ea1ac72575c61b4e9f81ce61f274dc6230c4e2dc2736ce6d0ac5322e3ad875f19153a669b8931e9d2f2d7ca968b989d232bd4a968b149d1b03940738c169cdb1d2423d46e98cde1ba2573c5a90b562b9a735c481090a35b2556ca0316652a2e0278aac949b49ac545495b895a256a480c4ab1201217e336885e931319744c44a41949a636a264c48909911ac652086b08ee7124c3b9438b896a0e2a00dc443003513fe25b84fe848317cc12049db89ca276a72dc18d0139194629f865085cb0b94b20401989520062710c4a52a5d261e33e8986937f12844df4ddd82963d9a121c6270485162620f8588848762a41214dc5aa5a355a6c4c5a91c7535a671d85a91c5934763ad98409a2b23b43654a2f82e600ba03ac75b00e90c2e184830b0ac5233e3928d0890b34b9474c44f797922f444678b928487090c5fa4257b09261da121c2430be2095c27b8d2f1b6619f446744f78cb228bc42c84f6945f10246ba4859a16224b212bc5f104ae61240c646778c4e2e9a12bc6270cb219da121cbf50be2095c12188590cb2189c2048b8c90b3196412b82430be219f4347892d11da1efc420c62717311efe2518aa084af17c43df8da5189e2f64251865d04ad1efe32c85f10c4e19da12bc67d09061a3c12b892c8cef1efc5af458989065f3a121d59f031906ae240895482bf1a2c2e881ab2b1a04d40af871c835719c4345885901fe53ca0ccc68b033206ac07f80f30f8a0b2412d41ab8d1606640d5871105921f1451741ab892a06ac12141798d16201caf486772476590c2c4817910812efe3ee8bbe9a27575c5c84cff96961e1c58e4cc58f0e38ea626c42117412fd63138bd897e32d0c3b28b14945f487c2348a2f29e50c462b08310945300fc5144a89a75a2a2469b4bdd8e1218325e6c21714ad2dbe5548aab01712ba643f87308247048c090884695cb193c23d4abd855e2af240dc81b0ed655aa567c54d2d6a2a72565c5030e0e184a564c63927792b1e2aa85510dc24cba561c6af252d2af63f2840c957717445558aa901752ac655885e8956f1c4ca0c4ab58bd217ac558c7cd09e92abe18480d6955b520c2f288229557011402085e8955301b403895a08e9719bc49088230e960a4a551c5d715452a962d58dda80ff141403f41e7913a55bc206406783ce019a551c7e3022107c69d5988503e12a7e0928db283e32f340f84a9daef22a74162924e953b436415e90ea95273e945498fec9533449487d82c521d107e60fc8fa3041e3ee241fc6ab107d22a611788a8952708348464a8f8cb619645ef4a8d824a2dd2545c0270216035a544c48b0912311253fc5390a5a3fc253bd32d078a4afa28bc517226d296e33794e289c7296c65941ad8a9e01142aa418db19e29dc0c681ad14fe29e42714a878926499a541c63b2cb529fe34698db2f6d29e60d497ca89c706340d68a77319e15941c7831526b25efc27284e32f9529de0d6868d106e1a342e486b1225929c638987070aa906760ce95e089b71744306807b276d06b60c681ad0e8215942e8818d071e0c54346883909b5138e1e2911709c6438a26dc4db2f7e139488b84e32bc20f1487141ad831a1a3441b891b035929461de95ca93c31c2430949b186c62fd249ec68d136123f6339831288ab16ac627426f8c4631320c6c26f166629440c6826f31962c9c57a847f2976115433e8b052ca223944759277121e480434781812f961ac222ac26f0ba2189c57193a30faa278422a426f94a20634137893d11fa32cc61f867f0cba29dc93b892514e21a3a53bc56f318638b4539c1812f9529c62da8e3a91fb08b41378a51127a063461f88fd1c7a201c2e8868b0cde195424d868d0c4e2f2c7b593a30e2620dc16e48fd915629bc4b388fd1c5924f66e5826f831a294413785b518ba24f45389277307129c690081812f96290249ec26f0b6a) (ReplayFast.packedGroup 6 0x333cb1c8c5b1ce6120c0104a4598ea303cb1c84832466348a51dd59f0296286a511ca231cf1263e25b898e94470db451188d32e7e28ecb7985ef2df128ee25384bf11c648446678fd70bde39a4bb495da94470db41a1814b11a6288c62d40eb845203aa4f4c42919d5232e1b388cb0021276633089d891970da441b88d313d25cec46540eb8906129cbfa88e51dbe03aa511c3c719c6288c5224a1b8d0a286c2418951147633ac522c43701d5286eb908237184903ae34284830cc2129cbfa945b1c42258c47180eb02e648540178252919735f44658c6693d334cc4658c24930731d420e8cac92e3197cadc4955813e009a49ec3832e0924560b291e0832b06540d280268ae31c942b848d988422402135c26904d6236a465c8cb1b2e0f1c6dd48cba6be6034722486b951a2e9a148c291004d208e94395aa832317443328689122a600409d813d0546064438e47f1ac06257200cc01911c50fa6210922f12ee23b44b988cb12e223643ee895508a61144bc789e907d106ae0d595ea8fc3046c0b747858f0e56523abd22508fe10b454841ab9d8a06aa1f0c973119625c446c83e08de72f0c3f08be08b9f1a1411485cf27b917362e6841d25c117365c08429176116ee33285ea884b124493240f9ac4a03e20e4c1c92ba51056253981f15410e9e1cb88da86ff238c3df433f894a611a13cc41506f204ba139d5d317d1073693683a6810f1224afb401197c600440438be5179607341398ba5172e120425187bf11c6231c90883010f0e3d2cad5922503ee2f045ed980b16e509ce5cc893d039a1d7c91d80d906fe2e9a0e6cbcb039a2f6413989ed16ea2e642538aa111c64854908967d03d2488c85581b5023e1e043ea87dd0fe22f0a139c9ed093a201c91d8b75094e09cc550969f089e0b445c7842116f624a45c8427381b2052c115834311c6239490a9211254e59f40f492232156017c3c187850fae1f745cc875f2ee20c9c13482ff060604b4435893104f209fc1b38b811d6e2dfa0e6cd1317b1021e0438be481f359f40f490ab02e604a43ee81cc810f03e404382732b520dca139cbcb01f2021c1398b87174a2d7416884370906238c11b923324220cfa139ca1b084a09cc25185bb12ee23b426182d109062d522ddc4a32b56170c9d38be08ae31e7c2b89280898f170c9d3442596b23ba477b84832466170c9d38ba881f32f940438011093603e45e48ba5084a56a4570917916e6223c3798bc0884b2f242518b5d0906130c4719211244a0a0c19fd22f16e62f6cb1c8bc081f3021c0088bcb09361094ad4833f098e16b407c85cd093610842dd45cd8936113c4719211245e16ee5ba888f178503e6ad4849b16da223c5d08c4d2412590c12080d901f2027443b82c9023e4d52263cad715a6223c3798ada867f1094ad4833f22f22e9a19fcad7046e104c216833f15b110961b48ee904e72b8c47b8b5e810f2f945ec801106c60d940438bcb00262dd424d822b100e0c1c2538273089e238c90a92112cfa56ac85583b1836a02743ea877884e710dc2dd842115bd021e00882730cd20d941d893a7013a10945be83630e661c1c0434425860e126c4038363098e08b4c008b851e0a047c1ab8a990849131e5b48725224a3c1c2d68add170a43921d8ca1b0cd20ec42a6854716fa0d8c399966d0e0e0004183849b100e2e24263874d066e00a45c28982898f201c41184c7089a2e141de8e94898f260c3fd94812cf643fa1d8ca1b0d220d94183849b0cd2201c1b183b1045a600448a8b85023e0d5c2128acf2cad109656a8b55098e2e0a1d8c3070936201c5c487251e0e2e14787849b10462e241838807170a3a641d8925f0e4a3bd487e43b1900e126c1838b8517120ec42a194152cad0ec6403849b060e2e1428885530b9a5d3c1a080432d6a53aca9c944700aa0ec400f835d084a17cc5224425884a504489744258eae3c64840909d21fa446c88690eb24061094a644f1990065e0a78bd6651e2b00043f987f722653c3e40b873a9d33126c411849b100e13b4a6585e129d6531cae54b7d89361dc436f882295bf3adc5c04a1b94362f4c2d38adf1dd21c8c3c385c7224a3a648934adf86d21ce4391912502da3f043c985230a5e44c488d910d0f0e53f49728a5716f9286e1b183650e72286c56f87230b8e44925b4cb6915aa2d545c18eff89665c6a76bd1b90a5e40125e3c68512a12b7e5e38b5b1dae2b7a5c2c44d1d6e112a522c7eb0f69286e2d385ad15bd207e18384b5143509ce13987931dba4512139c011093619a4957881f062a09cc52283651e1e2e1419b83631e1e1d3477f4b85868617942a3854921122e1489b8fcb055e606487a4f0fa25a3c162d68ae2970b1a643448687013a1fac0fa80010bfa4292522c66909364abc1b2833706c6438c39c80c1226e3f2c1668723170909ce1838f1f09364abc3b5881f100e24841598a4504e53bfe2d180110b8e14445e58eff089e23a442887a5123611348af918d0e4a535277fc43717113bee2ab87090aa13bde5d1843716f93bd6218938e9dd72f0c2108bca9dd32e8c2538ee8989b31345d1457b8cc215ea774cba315ae5c6c5ac4ee3acfa28bc0f44edd8f0e2e9a4f7c17313dd00460088be69db7042c904401197962f940088bd89db306d43bc4ed7894e5c6a6e2c4812dfd0ba633e888924ee)) (q (ReplayFast.packedGroup 6 0x2b520ffc17915a207fc245865f16e6204c4ae896911da577c6ad8d971c8a3edc70041ff95be2da204cc2bb02f2008421780991bea377c6e784850cbe2a44c5540998576008421781ff02f202641b28ad11afe35ac6ad848b15b5026615d836d14360aec010842f02f220d404c91a501320aec010842f02f220d431f98252351026615d809896e7122c32f881312ba25a490888ed2bbe60ac6cb4b699d0a391c66d82371b792b7e245865f102625744b4921111da577c6cb8e45244a32da50dc02102f23d1c5aa8adf1cde612450d4b5582f239ea56fc75b0cbe54ecc248c6683ff05e418a8ad10efa0aec010883503fa10bc8d2844503fe45bc13b8df51bbe373c69b8adb8cbe62aa0ffc2bb2ac65574a3b908f23ca40540ff82c7219a0fdc8c24ad5abbe23944af8179260e39ea0adcd5b02b638c2569c45f29a52936007800b03f52676526899c94ff2b4c53f8ed695a7149c29985351fe52b3e17c844c953341c41038fa2952337d43ad8df2951b40142908ffc949b34a468c875b1a4d230602784f4885f10bc4608d0a82b7365c723830102b502ae6bf8d5b3006306a04cc0990041028605580a1004d29161b4877c885f10bc21a8dce933b34a46858cf51a3233ac2518485085625c20bcc179318a5d044ce4a3b89062542519c00b036526760bc836513390c2e185865493831dc43e689c0839b11fc0e6981a9437129c51d8de7094e11fc4a8862d022e316a4ceca1b03fa05e45dc8837133a39145198d96933b20dc50d81fd177205e4253899d148a28ec519c7870f2628cc8d44a3b947636a2522ce6f1be623146334a3b984a23146c34a3386d21132150c1dd0541288e0e983248543074c1504a1b82f2631401049e9ac6253843e242f585ce18ec31c825d04b6119c09a87c505ea05fa4ced59f02f1263e21c9232930710843ee88ca91bb1f6446e497b88be64224b2c389032e56ba465d7a92fe923062158cf48dcb02cc112431790fe4cba136c30104da047ca81831711810c96058924a862f168cb0e42738f0e36ba0bcce391cf235c40bc973f04e61b9419283172e82129c4b28aa111ca384c20f88cb1bcd259661d8c2f12f6603c63048cb844e232a39fc55d05250c5e192827302f25cfcba096cd1332238c4728965044e379c2158185022e0c5c31683790e7d25966128fb7187524f63e897be864b09cc372832502725e2cbcb43258dca36bc2518aa111c6231c0fb811f2f165d0413981791bce36bc251973f064a045c3168950919706141bc83168dcb1b94139974111951b963728cce91fb125cbbf48fba70657cc2cf427384e623ec66784b911fa58bc5f148fd827223f42538f030cf22a8447192112ed220aa47ed63317c523ee13981792e7e333c1d284a711f62a8447188c7127a129c55088e3082a23f249ed6311b5e047c0fb48fd9b6a3edc70c4325864a1a0463048fb97562f141bfcfb706fd0e96b9f83a5248a19e44a88dae874b0e945bc86812ead09ce34282730dca12940108aa111c64854908825304a220b4415811f036a1e043ea861328e21dbe3b4888b055e23ec44e42738dca1294388876f1542238c90a921104a206d441587d504e6267473996b71c251dbe6f395191ce51d1634283248e7f25446c746e58dca36ba1d2c95117550c964a88c24862f234493b823507420e94190831706491c463418e7282f31274798817881df218407746e58d0a12044a8417982f2398a2d0c76f11f905e62b2802103fa1b9438897250b4235f470f8cd9106e1f740bc893c8b43159401081fd0e225c9437285a11a9a321c25088370fba1cfc0bcd42b02f258443f58a33235916862d083c718b5168641b856500421c4437295e928563a8ca0c942b03fa5c9466781792c2228cc8d686210b411c46372856500421d143888cd903c624f6be08c668e8b20dc37285650042321c25381e30e7f306c330811712363502388c56500421b941e3977d03c6333a0d5c48103551b962b280210dca5f0c2528aa111c61a1490a930b1c251b9673c8d710aca1c4441b873f078e316c403822b093a57a4a1586e50ef61d1475b8de68e2335c424087108e7f1cfc2b28021071e232e41b81fd1d65231633081168e7f11fc388cdaf0d0a254473c46d78e0658c232bc027056e1ba2270c1310162065410d43e18162110427043278f2647c2076c43f127900867318e39004220d4008865707c203b47428cd90cbe3f5c2f783651cfe387c568873f1ee903b61b284a70efa2b4473d84850cbe34744b28969118a23b4adc836701da17bcb7940ed8826321c63a8983134e329449e8c0501da410c193816731bd0f8673c8657094e008400886d706d239ec242865f0eb63474adc895d24225be41f096f2820b04143e2871103ae293236bc0211195195e010865706ca232a32bc021002239e434288cb0dae1a1425394b31eba195c1b4898f090a1d6cc2295b913d2361a4c7c4a71b7a34a46fa9225241a269a465c8350efa2b4489f46d7894e1b5c330848312a21afc6de46d798d230942429844804338e400888cb1cf2288c1b2802087c3491433c95531b5d0086511959f02960084209842d2de6286c21b8c75131e33d2010ca232b3e129c51d80210dae0f8424184bf11c64844709922f1b5d0f866128c3b0f0e0f8491746d7981e33ac6818483245e483436b4021948a) (q (ReplayFast.packedGroup 6 0x54c52d89ac8fdb120c3f649ad80ce24f474d499d8c4e2faa4a7c62717c924cec488b04899b360c266865b09f6364a496c939242a47fc129882324ee224c472896912661b1a411c05f13de08e2287ce5b06e10f7633f921507ba47fc129945b12c6070442644cd8a1e054c411892d129e133430c8db8929f18646db44cd8cfe18644a786232c2a368461196e7114a369c6c684cd2771253e30c8d94925b186464948238a1e054c2f9894f0cfe26746cd8dbf0c46368c53c8dab2772248c496921511da47fc41182d1036a396c67680b32c95267652d850e929f296c64c450f8a1e360a426c033005d208e6cd8a951a69143e0a982f51046019c4ce862717522eb45d78ba50cf6143a411c2f5109a2674b77862710462d62426c2f5133a21342528627175a2ebc7588b8c909b32645b68c9718f2196c4a74153909a054c6c9499d8c4e2e8a4bfc6271775258635b97e8909b21340a98dca928f1e1c6f44913966638ec6ab85b512c1230e5998e3b1c7a02546ab484d82a6213448988c292771864c3d49138d1a20dc15a8793034a1fac47ec761198a47ca3b0c7db0ec1230e42681531666230c32e97891c75230e7a28c3e909b054c2f84271af5e317212bd6391c6d064eb128e5a82a7095c6c1825702a6213446188fd0326376c1388619185923f64618153109a095c47e48c384ae230a47ec249185523ee32e84fa909b095c3138bb684e3128c0828d3d0f4e37a20c9c2711855041642694b313c6064c31e81049187120c33e885f92a237a23d3c67d0f0e1d7cafe425782a6095c42f87a700ce230a42fc85f0f4f0ad40d287eb0f4e000242fd36310be189c5ac48c38c32189c5d4485f8d1a20dc48d88238cba189c27d8bae84af095c0a947f19d5a313a3aac6190c465b9c62447458c4e18645b0467397a61f4442f42578ce61a3441b8257056a03fc0d287eb0f261d143c987eb310e294c8f947458fb647cc3c38c5c8ce7120c12b82b50cfa25440d284e18fd619cc00042b5896e0e0cb19843f03b20ad43d484e08cef1fac00087dd0fb63842339c7db0ea5095e12b82f58d1a5d0212bc2f50e8a095c33b86270cfa2f9c24294850ce519de11984fb0ced1d1617a86270e890bd69b1848b0cba13ec17a47458946019c3a2948516ba2d9c5ab882316c11d1654784fb0e8919de313806717be2d9c5f98bed0b52120c33b474597be60345cf46cd8b7e164a33bc67b128d19d6240979a8ce72d94c228b5c85eb19f424189511cf903fe92995ff01fe03cc17a41a593d206944f481db081702a410e415382a6360c0a9840b0ce619d43138ad68ceb296c31f467382a6102c2548b1e8817054c20584870cee585469784171841102e0a984a91b65054e0a98b2702a619cc2058c2b093a0dc472d82471ed22eda205c487081519ce0a986730cb637aa339c4fb1bd518fe30c809c8b9316d462e415386e2054c346863f0b9226b231fc6730eea23f2318c481182d054ea428153169a632c27d415382a63d1431845ff8bfe448a318c48709464eb426188e524ee10a4254c65b09f510a66ba963518bd054ea4281530851122e3138b5e8853128c21484878c32396a214c68d275a130c4719211085256ac4e34429a75a130c47192111d41054e241865d09461a3420b989f1066130c4c588e311ca06049089277312a054c7e584292b56396a214d84f0ba2019c34595e10cda2aea20bc65d094e4812205c65d240e34f21d3c379095260fc99b43a5ae3229a21cec66d0ea90dde1b58965063d0c6e054821913f107fe9c988fa83c70b1c82e4021804238e20adc1d3081500e62728039261900860108de68227129497b88e311ca4854129893b04a103be25280ab8cc66342010c02116a900e62ae859b2f92217a010c02106ca05e441a9646804300e40558429085600841b381393022105a010c42b004203bc1248bab17de056c5ce40ef81de34ccba88c1a81df03bc215811302b7128c97b97d511c9044e12683a52e8903be6be8dbb01de1efa055c039004205e40ad83670156092441a910703c61112055c44f11ca257c93b88e302f207fc08980aa83ff11fc6be8c67044e59dc9248f392ed60c6c1cb84a711b5056e73c8daf139635c2077c8e512be49dc471847f1afa36ec63384a30602089c92483a72ed500e601c836906ce35c473c8c95159900e6253803903fe11fc1b295df11ca0084905895f08fe39e466788ab0e8900e61b684a708fe008426188e311ca2344077839d06ee00e40ad4377a422230c66c87c12b7a3d541d18e1f089a0ddc217c4b514d103be253847f01de008201cc021073a08cc2538565029611fc26188e504523b7c47192150d0a09441298d1f1ae22344953875d007218c21cec4a708fe130c4719211242a2394bfe8edf073a336463397f72cfa42ac911805f0df2244a1cec4a71ae225fc62d41ff88fe008421481ff0cea52ca0adcacd190d00e6181803881df10bc214815b03fd00e676089b7006600e407741ff981e0e74261415b9eaa2e2a04cc59b25f613bc36640219bce05e4010809902b60d941b38ad119c634a46858d19085e121c56d415b82f220d40108099133a0da45228ad11f1607fc2158d5b1c62365c723815b090e4c1c18084b10fe107fe0bc8ad103fe35ac7388e311cd636a425395df060218c447241ff82f207fc7238d7f2736) (ReplayFast.packedGroup 6 0x63e1f880391e8a19fc26b81c70cba063c1f1868f0a02168c49d8f510b26186471741c78c3231020c7c03907e2135c3398f450cfe063c347893b2dce35a20c7c923242a063c61a96611881063e4938851124a49dc491921529961d3433f838f007207f4246952d047608e407480dd031e12ac67d8e031bf6569cb7385af1bf1063e129825100be05cc0c78879107629740e38a7c87e319cc1c7803907be3d140a581a9068607f452d88fb07e212949d6841d0d86196cc688281105e188c62597032f963152417c65b094a19fcc2587558f6e5a72140c039035249dc44988e512d2620c83c841305011b0e0fe812d18bd10769d684a50cfe0abc24a91ff04a6070420e8c1d1a9e289c672882324f226fa20ec67f094a1744749948711c623944af927720f21edc3dd9431189d070633f84a5092a094c8ff82af1aa2307c5158ce7083a0704a2d884d13150fc601c8f4514b6297c2e8867f03520fc4361848f0eaa25744b38891071e00e452f867f242a07f461f882f0f6e0942417c4ab1bf91ede90a822904a609ac4114755b17a4c1c70487bb286238ca361cc451c92240c71a97cb0ea90fc633f8c131abe1244764862307e119ce1b383de8a03186472143e3924624941f1921512be14047048e032cc23902280ce43038e381226bc6191ab1125690a88e3275a24e460f898d1aa110be4818e2c87e3354cbe58d5487c719fc4918925242a257c8ff82510956380c7028c3524c2351a147c49508860a3c002896c87bf0bd4346882f06ea00e4c3f89e287bb30f47048e14879b357c6098b112ede35521e1c4fb195d0a3e221849507065d6c09c9775051e009a1a2c345124509a632e8855094a0f7413483e2825b215432e84a50cfe2a844c588e311ca485493b91ff04a662ec02f817301d203740c7812d10d221e21dcce332a5a49dc4928d890d1d0d161c1843f085d0b3eb3e802f03d10abe32d865d183d0a961e4800503610a063dd96fa84373a7c5ff8c8083630e0cbba8195027308c4763402d807206c40168057aeb23c0c322813901520fc4173402d8d1a5d040d880392eb2086c10a85ef097258bc3f580011e06191c09c814b045a0d0c0fe868d10663f2c82d908900ae00b414083ad077a0ee496c90f5139e1c04a1c82a485031a3441987f32291086e10d8497007206c4bac81d71e06191c31c84b9045a1a341128195061a0a04792421b807206c43468833220e17bc25c962f0fd61fec00041b1897200e40d8838303b21b0c21f977526ea0abcb1792452c66190c09d8195043605fc280804327a20f32140c3c328f506c625c80392c5e27a201cc039071e26241b2819d8c4e0e3c4c480390d1a06c40ce974724be0f7c76741b180720e3c4c4868d2e8e067492f8f1f00721a343a08838833b00e44e38e5a8317196c248893c820716bc347403980720bd43db86190c4e019c3398bdb133a2e6c5f6867f145900e61c789890502633c01c8bd506ce1ce489b98650cda06c42e8810330e63f2c8718a9b0315040e78f82cf058e0b3488390f521c60d541a24039871e26241408a1b007206740504039b19e0a042df810302ba246c01c4103b19e3f2c140838f131216fc2888a1b0296159482d816f00ae040c272819d222e155c2a8802709ae5b5c03e89ce833b17540ce4a1b861a04cc2af80f701ad27e62df930c93ef3194b308c3c8b431aac35685a0936f5efc1df97ca85030e3c4db891b0c32036c2e889e30a22139488b8a7721c64a1414049efa6625e724dbc68d136d27a64e3809c868b0d441a249e38d1a172c520912c9397010cc3349c78be623ca4dbd74110651ede30c87b6934b123432e82388e5b1cb4397828887bf2b9c1ef8ae08f6f26943db838f301e26224d6c30d294526961c78989013a019c09e81b18ba206c2435c86b15c5262630c807492ab208c128493d85d208e2497c0a912a924b63c38cd091f706a4b96487d824a2d323f8c6231ac11e163118e248eab188c71547458cb6197460446738c4e2dda287c65b13490d3e3ae848f0f0901d628784cd290a01d433f84af0ce638dc1a78c63158219744c484830e8a24b4741474593122fac241867f0c46395c0d488a50166386c21095b51c410d3e266850f290a01d43398e37095e19fc0a5874530de130c47188e511d6485493b92a7121e094c8ff93b9024e04a462c865d1312262cc4a81730066063c43c887d107621941328ac5069e03c23a2c4cd290a01d43398e37095e19fc3a2865d1312120c4c584c311c6239490a927704a647fcc4a8127025205cc019818f10f22a9c41d47458e8a1d544528c5113ee30e2339c4cd00ea521433988fb0fe2317432e84fb1cf91fc6257867f0fe219744c484832986262c26185a90b5e238c472921524ee094c8ff9895024e04a40b9803311ca060432e818f10f220ec54b85d10cda5f2c2128e548fe312bc2458c5f0cb6518c27c85d1035224bc3f848fb9c7619fc61f8e3d0922188c7498e2514de38b2339c0750a1e521447d8673136e26b44c4862314b624f45eb49b78c4e296c5b246738ce626b652d80668ce7133425789ad0cba262424194c3098616bc4729277312a036452d8672935b296c24548fb94b617c203ac153199a054c2669485135a32cc03a8c0711f6337203ac4a3136e330c03a8cd2936f128c2e88c011316298c0c095e0935b)))) (q (q (ReplayFast.packedGroup 6 0x197433f814b04d209e4074868e8207197433f8e2701d2040a13cc5af1c4903a649192152cfa249493b865d091a2694c5d80e902e6096690a8229096609ac167412d804a30fa07bc02501bb01dc6594025825a35cc12b8025025a317401680dd1b62603473240dd8cda186406e825904d213942df80f70abe166212cc6231ca503766db80dd1bdd04b60128257025a096413c40878462021a13cc4830cfe2544697425984ae00940968483078e096433f89511b490966241867f03fa254416d412d982e120433f89511841009612b812d05ea35cc30c82790cba0d0c0a581fd0c465a7c19f802504b2238a17ac12d18b90b764de83670e6509e60168de8825b095c13c82dd025a120c252867f0c5e4ee46b3412d8cba0d0c252867f029607f409683c7152a262c47188e50312060c90a927723fe094cc4a8a97005d0b7633f802d05ba305460882af27710b7633f8a9511d6243c9dc8c4e84f3095c13c8343143607f416d86191ade09a43f842db8cba129433f814b025a2a54a61898b11c623942d185af030206240c1921524ee47fc129989501b200bcbf78a8484f3186450d8c5914ca09a605984e50b7e5f2c2a88505056d095e03b802d04d2329c60382570c32335432e842d0c46258c5398cbe84d309a40ec807704ad09a603b81d90476129c241865d1542262c472818124ee625406c82692f96298a134c67d260a168c2d797ef0c3232f211dc077190504a60168d3c81bb09a4241865d094a19fc11487bf2f42238c4c5823b242a48441358189030603748ff8253105617f40948885287509a611482790906232413488e284b3120c90a8269094a19fc8ff825904a50abe2528a1884b3017c2dc891110d22204743425799a2330c1e38c8283b301dc600414389da17b4ab68052823b0b6c71640cb90de4afa043c66d0caa157c1ce40778c32021c04e868b03b64edc31b8077019604740a185ab1406115420b8d66828761dc3ea867d005a1a3c52a892524ee257c1e682592c56581c12b411d80ee1864043809d0c6e032cc3b802d15121a2c0ed93b70faa19f4b17849f169a20ac4b7895f17e2204a065c619010e02741578077810e1864016868d013a58c408e82610ba21a2c0ed860f0e0601dc0a197bf0abe032c9609830823b174434581db0c1e12e408e870300ee04ec0ec42618ba21a2c0ed860f276e1c4c116880725d2157414997bf265a1c0c2c8826108ba00ea157c68b03b64edc2e8860f045a201c33793f5055e5e2c4b2870300ee034c32b42af8d16076c9db822d0ba2183c337880727ea1c4c3f486bd0ac6034cb184259954a372c20489b90cb2378a12bc409188909062da899a83ff30dc5978e15075235220ecc2b72bc1074686485fb2395021e0e881d7010e18640ec81ff04ae38346a58d8d09621e9c70d41ff8bde37fa0ecc1d104b2075c30c808703b200b47068dc31a9630e4253842d259d0766b1987a903b204c44b282b70816009a043c1d103ae096401682410cfa0abc11382dd03fe054c0438d6f060236b20ffd759036a07fc6e642dd83ae09640168a0112f10abe256802d055e30646288c230f4e318a0ebd631026a04c415b81d6855f603cbac8c2d036a07fa0ebc1db0d72075a0ffc41b06f2256a0e8c02d03a2054c0ff82af083a26ac01681ff055e07440a982dd07e2589216ec4fd1b1507fe33692452c661ea40ec83e10c8a04c41bb896503fe009c15b80a930650abe0e8815304920b746d982af083a19f417a8c64883b1a2c0ed85d10c1e4e8c0eb8ab72f7d0abe0e882dd1b6617cc34682af0f2612aa16ec41d03a21a343c98495106e0b74255c7eb106e23f224ac1d10f26054c34688372a3226bc16ec8070cda08b416e441d83a2364c40381530cda08b434688372a3236b416ec68b2c5e076c2e8860f27464ba422e871305b90abe016939b094e19f490782ae83af174436b41d19e065d6450d864303ae07441ce43f1a09225ba1f1c4b11b250f7e4798b4687bb1104b0d43c3aa3230aa1a2d62f08ce076cb18865d12c60604b02821d01521f12138c923242209c217ac2271c3a35ec1808086855f554c73e427184e23082137c1a90dc9071e52698b7258e046a0a3d2ab028e154a0c7c7bf1d8a19d2016c38f1312063c01c802d038e3d141378bf709020abc3a284fb18110abe01c8f45114a25e45fc426f807209bc47d818f005a18646664281886e27ca137c26f038e120c0c7802d12f219741e1426f805a063c0e38039114a296c241861912f232aa0e3c02d031e32ca0e0d2770f6d063e01c83df1e8a06a433983f1031e12940e088a5087e071c55088e3242a47fc0da86b304de143c30e989884df00e40e0843f07be06a40c78f450ce612941f888a5038e0a0455088e3242a47fc0da86b311ca257c13785f52df50a061c780391e8a19cc1f8818f0382229421f81c7068607f409641c7868a0abc9d684a50cfe0e3c01c81a903fa5bec3dd81c710220a043aa895c838f18646bd41c1831e12941f8838f00723d141a181fd05ea070455088e311ca48544af812d13ee0f7432d98d12cc2318a0e0c18f071e00e41ef8f4505ea4eb425283f10ce6052c1a181fd055e070424a91ff0502071c1a2c6191831071e252867f0f6e24e20c7c3f100723d1433f818f114a297c1a2868f0a0224ec0e385a30b2635a21a2c039068a) (q (ReplayFast.packedGroup 6 0x12bc33f955312ea25dc44d88ed04a621ac5218b3280cf019c31f43e188fe2752148c493087e04e40d8838312da5dd414843c1953e0f021e6d2c9004906364fc855f0799019e033818d00490f36be584e5123202844f382a284d309a41eb419d833a2b621e5c5fd1f5242b416390a6878321f458f43b980da07ca1d4d3932ac609121cec2e704b50e46526889483a7074ca5c4345805e2f2a11dc02f16bd062eb098074825311fc4a84075805e019c313861917c100be01283650476062c01784cd0c3201d46e584830cfe217a017c18b09661864017823b0d1a20dc01284b30cba04a44108d69208a09c66628d92805f08ec244867f03fa052c326842d04e2238c4728e2124ee00ba0c5c23b004a0d1426689890316329c3f68c9a868b0d1425383e2868b0e441a2867d047638f4455895d2422364c662882c868b18641a243918722127c30c84a7096236b4b178c8c87231a3441b80251042186411d865d068a19f46b4868f124648444168cc514a6075c6464345885a610c4719211047619f44168a53068a0372094ca75025238f21bbc2e71da109c633f84a504e107060e088e483071f6c2d840f98cde17ac54585e6805f484490a865d044e122413a98c304d6031c019818301f200ba1a6d84324ae581a138c42d30a508ee01292c9187e31741a6823b06ee308211dc23b069a19f413893b8847708ec62743778782317a1a7c4852b75021e043839c869b0d9401241b1887e06c2147c4a3069909a6a218268848f002c12341a183420a3a199c00506650ad62f782b4867f19fc38842f5845e207a031c22d00c50ba61c7898880eb0e3c03a42dd8cde1b6a16dc80710350abe32e894284db126c3a5426988de100a12bc22f1439091e00784ce8477631c012418b86ca054a096ca73318504a6bf386fa82071544c71855681ef19fc04a40e99156375206ec92d192101de3c3826c805b05d40fd4025805a355c016802501d2037407b86590cfe068c30c809d2aa2136403b80e70b561a3c492890b0af21d7c71d4077966e1d7c2d498f700ee115c59c40dd805a0372074c02d01d2009434688d302061df441c8093227d040e30c86231c5e04b471140f781d200b471640938eca233203bc5a9121a4ee2016c257005a024c33f80770cb2040c15780f6820701dc09440f78d1e16ac58a402d812601dc0748025005a062c11d82470cb200b49cd867f04d223ac487868f0b4a03dc08142698c9a091e016939b094a351449c921523fe06d412386191a7d08ee69d90911ad903de05981a30dca087420980f6825b068caa88247281613b407989ea812708ec03bc07704ae19640748269005a024c252867f0259024e5df8b2680ef00b403b80250126095c13482db0cb20b7407385ab2d3e2394475890b121e1a3c319857709b2554216ec07704d22c1216dc6590d422bf2167c1e1249509a612b818b04d25c0c32c84811daa39f2134c18b004a095c0498077005a3284669930712d223b4464824703c232a2123c1a30ba2091ca05821f043a117c079809f0635095e04980e9004a01dc0c58cc3094a5c743dd8fb51ccd062e4698024812718fc074802511a618640c584fb0346502c4698093039307fc3e788630691062e32d83ca81d3072433e80e90316230a0e4c1c900ee320c0c5802d04ae42446ba42579a86241c6a241c98952095c252867f090203a40128269152a5c044719215242247fc12981b5023e07240d197cb31423f644c387d50f0222744bc86231c0e222c6cf41c98392027213cd5d511c509a6074802511a62d3212bc0e9004a01dc016818b194210b430c844f013a23944af96070c46068cbe58cc083170094074868d0c32027441b95e9034655442ca8f3c81d33d54012c2570cba062c012811f04d203a46b4884081d3095c0c58025023e03a432e891284d3062c06e4257987e062e12b818b0cfe009408f8259894a094c90a88e32e7907fe0e9896483b3329cbd784cc8317076433f8025023e1294129921511c600b4c218eb4831319fc2418951094a19744c584c30312060c47188e504b262e2096c6b10af90096096802503162ab433e8c3f0cba1a3c49292770239062e012812d00ee00b40c581ff094a21545a18b1529764b3a0ffc65d0cfa2c1410d989524ee24944fa868e83172bd422a8c4f136a305a096c025025a19f461f8d571c760ea4599412d80ee0094096818b10aa00b43468a67106e52eca6184e5220e168c2ba83748317197403b8933081208ea096cc01182e2bd42e4867d09022a54a31970111c6239490a921124ee47fc0da84291842628491187d50bfa1e0404e89870ede25e40ff4103a122359207bc1b51c4100960128e3b01d203dc0128103025903a60128e3b004a355c07480f7004a04b4016865d1b96364c0c5834f1c79062e114867f091a364c46f87870f2619b43468785016613942df85571df620dc4de87330aea0bbc8d4839122e103a607b867f004a04b432e80e91aba0ee450d86191c8209a43118e2881d304b407b802501d2040e6ab867f085d03a60128d57025a03dc0128a1b068600b407482790206185c0c586cd1c79062e246865d0296372c715818b1c120ba479c8033030609644ae42798cfe09a413c98f71c79040e0a58e430d9a040a074ca1b0cda0d0c346883701d224ec05984e50b7e155c77d82dc81d3) (ReplayFast.packedGroup 6 0x115422b82c1217217ec8c74457a2e617ec85944559dce455a035c06b2da904ee09d84fe885f277c7e544298cd6494c033441d8d0e4e7a20dc80910160a2220bce911685100e7dc853921f90fc601280211c7e00942018e0102f2373c62184ad07e1100e01281791b9e310c2f78d9709620fc601297f31c8d0f866d2957519850ba633386d880430094174802102f237b463098031d010086174802113a619a4ac7957507e210b43e183950f26294c28483e087e326ec201402185d200846f28c59199a10b4bfa88e307e25fd447488b911c6260c4658e11242a07a408f967d036a1204342883d0f021f5418a832511160a7473a84099d4e26a474b43f1a422294c91143e38b86132c3e143b5b0063302174c41500410706333967e8253129433184832fea38840e088e2804304a41748021004a129ca8c83b51d0235ec1f1958f2aea38741f48db887c7335c3ab83e2876b546425388b718b10086012802102520ba425383b5185a37c42048ca32b1e55d41f84409949e34fc0a586850226105a1dac831083637ac24184a72b5625bc1138edf12ea226c4af92770d021f6c0fe86a32cee10243a69325193e31ec2e083b527c9106e25395ab12de257c61984852bf2583461442e985d2102e01280208813124433184a708150ba609482e90811102e4aa954c881320c46fb8c311bde198caee896f0cca55cc321842487c70d946dc42e9aa3239d2094c2e902520f8a1f8c3f11b850f8e01281790cd20f8c204840b194628043428951082f0d946c2440b804a05e433483e308120d946158d8309061a044a84409986237bc65387db119610dc1b48cf687c7129cac783650f860f8c201cdc31bde0fc61f48d8487c718746ea412987c611fc2169519199a1a141b2812887c700941b281790cd21e4c1ca87c30a12563c216951914a60f861f084a71c220fa46d643e18fd61d4c72b91d7234e148c22380b1202d0ba61748d3c879b1394b59834d902e179a174d5191add019e46982e900cd08861108f2b233e1fec8f542218f761fcc7958801234103eebeb821d296e03ec4f540678442234c9648153013a0f3431b841300cd08860a9809d07c20d3433881a30ba2587c555822113a2087c0ef88a0869b0f8405b834d079a441a1f0c1a304490f36469883287831fdc0004067804a019c1c98b29162e2c1c5a78b51094a1f0493a438b804a347a1a6c0252dc2373c2188d0a868b009472842e98cd6054c04e86872c110abe0128f83031506860128cce81db06840764153a90a054a120d2b705f90766344898082a71f6c2f986f502a6076433588d303464b2441886990c8617a49d086eb26f61f4c1c583748477129452584c283b30764a8c803880d3129c03441d9804a379a041c025010506760128e7a831b00947c1418b804a2d220c4c0252ed1054e9648370825b1d743ad8d54812b1a0cb804075aa9662c2033c02507262cd201cce39004b00940968038805f201c17a8290804b189c012802f00ea2eda012c075004a06240334025804a196c03a809509f6374204ac067004a025423e81530cf6196c03a85b504821a3c6e4892524ee257cbb5924903021eecb5886171b8d025601280670922054c33d807516422cac1578e930b4616bc59285931645019e012807500ce30c44838c26804b025403a8025031306240ce4025812a01d40ce818d02a619ec012865d00ea631c552868f031624920c4c627031225fa0cec075164d06366fb82411ba5062e93b802500ea631c6e58241141e37820c4c241176502560338c2b00eb063403a802f03ca025203ac19d0316063432e84a7022e00bc0a580750c320764b058be50cba129c08b818916e9076632e84a7022e00bc5f0419d831a00bc2f8418d825a062c32e867d0be2129c08b865d315a629a0c5c61902a6019c24540f785261ffa04ac68d3025023609d97d080cf189c046812d00ce02542548bf2812b04b4046890717cd019e07b812d0cfa02340338bd1179e02545c94067a416019a046c12d01ee052cc56808d00cf019c07bc0f7031600bc01c818d177a12a45d9418d805e0d14253834d17cd062e0968ae281ef062c07b812d033903de0c5818d079a03da0c6c15315c501d6313818d00ea2e9c0a9c025005e396a03ac07502a654646c9818d8c4e01d40a9818d03b219f423f895117c9076603a8153005e0094a8c8e5a831b2f2c096c025005e121a033c14b00cd03dea8c8adc80eb0ba403a812d193603dc38281d8825b03dc33e8075196611fc21580dd107903de07b8075005e2dd203ac62700e904a6529883c80eb01d407b802f174d01d607b81290c4e186432e802f05d201d45f08be5138a2edcbc285af12de2f4c93b812c825304a407b8627047504a633f80f705d201d41f083c107c604a40c683f10c4a37521f8c67f08fe25443128e52825339d40948de487c70ba44c281bd128e29aa1f0c075068a0f8471b818d0c4a38921f0c345037a331453543c18cfe00bc5f28129176d063608385bf031903de30c8e5b004a03dc27b4193913625d4ad540f785d2064c6d884b303260f8c30c8e5b07c203dc32d8db281ef16d42b483c101ee34ba1f0c19307c2197461083e30b6a019c046c68d01190f861f1867f0966064c26683e11b25064e1f18fe3113625d48bc894f032600921f1cb1d164e18645a58e5b004a))) (q (ReplayFast.packedGroup 6 0x3dc158844714b61faca658509070e1c6449040f787ee07841fd85090e3203da350c49b0ed6289207bc0f705110cb6c2d9495065a111c2f483ed07e62b922f8d35d1e65091e2e0824682930cec3bb400f87e2274c25683f10b8a05f4080800b001a23c41b48365029205bc2e0800f0be2525442c85e90f621bb22f8c21d044a014c2f885eb0d464a6435046a383c2111a350ca4d00420fdc52b8d088be317442ed8a4d0e72174e1fd8f14801f002c10e8225001e10fc0fd8475906257c2185c47506150fc60bc83f08b8b19bc33283f082fb17140be83f186d2077639c83f082fb05f432185eb0bd21bac27a85c102122a0498e869c82fb57443b384ad06d21dfc39c816502d6574410e85c511e2192c327817d0ba617445579559004e0b9c0ee80790d42124c2f846a1895a08740be877f02d605943258aaf004e07741128369088d17c653d82250826616c2f8834130c617845188a571a2231b46828cfd1202302a2f8d483107e28c43f38a5700023bb468845c5895a0da41b281790e72089410e95690f262ad4321864b02fa174c2e8877f2ab205ac0b28aaf004e077403c87eb088e1c6449094ca895b027c05480b302da059c0b084ad0b8a19a424d877f0aea55a43218aaf01f20adc55845c5895a05b49c2459f8c7a53322bac63d295d146652493a4895b02cc1b4873902f202cc1b483f190720f6c89b439589060e521e0c483094a0e5690795aa8717584c418434bac2e0bbe9b1801084e7129c5304249a4662d1a09ac7c1090a1b1c710857511c902fe341895480af102c0bc805708a602fc1398365106a0d2c9b184cb033a0d9c3318039095a15f41c5843510cd02fe05f8793026902fe05f813582f2041641a9144817f0d94bac8f0329a2191431c928f02f220d402b8453253e04140368367251202fc022803f0b3e17141ca91be820b0d9cbac8f0329a205e441a845325121464a1698ef0b4617149b18359027e13dc26b894d0a01015e22982ef02f2015c7eb81db2c621b5c41a82730f2604d409885d9125e009c80c88950a5e471a02bc45305de05e441a805707e20414124834b8c4e1df42e2839523bd015e1778179106a0ad41a5805702da491a02bc2ef02f220d422983c100ae525c139879323c2146c8ec43c1b1de556411143958b4e17c21a5c44307b61fac0c4873923dd0bbe229868f02be0f043c383950d161424344877f2aea1e4cac782ef259a1c2c35142ef872a1a2c28486890efe55d43c986a30e7202c41ca850902ca05ac17c82ef276a097c1a5955b044a119c35080210bca0f22351d1d102da148c80646a1a366148c7fb434b8a5e14548008fdb06963e72347c68b08a6187471b468d9ac239541bd8dd488a73894229834502be128c34644539c4a0d1425b93b5023e58e40af8e4f0d02489c22989508d1b0fa4703468bac621b5c31d868a8783563c0af87230e4a0f046828cfd0b3b128c1f443c186d2563c2ce96310fd60f022ced5750f261c8c3fc859d0cd21a2e0b2935c8cff0084712459d906260743be91f10f3a24521f0c605140e19520afc67f02be55d45d386211b59057e33f83e12aea057c9d385c30c5236420afc67f02be0f863cd801082bf55d4b1c8d8b274e0ba425383e12aea057c61043e1aaea09342c488e524ee0f843c888c513f636cc2ce8d828cff19fcaba81d70c3a36b233fc3e32aea367a33ed6e50b71094e113875b04a516ae3ea8781300d08ee25a8685094a337c49482ab1a7211fc215981b047638844718353036a4844bf298068b4b129493d43ff8b4a05e42d542a582f21df441a8627227d056e1c182a52b8d008e117802307fe056a33dc1b112d919ce392921b2ced1976be38826829b3f0c818814d20a5196e35597ba841f196c108820f1f41196e7d6820d20e5196610c94008caf30543ae8c568beb322c640875d199516d66448cc88b6330746358c548aeb18b4ad643938726062a2b4c2bf2ca9136626c84ac8a1f020c0c544d9887200e2257c5f509b212bc53686be895712ac2d885b514da1d6c01295b684a712443518f3b2e4e2574019921504d60944517825289fb0404b5744cf8ad2135c27f84fd11b213ea18dc2170635044e0bc814b106a04fc26b84fb099e13fc2ba84f70a1e1a14089463fa24e16dc31f90dc8b6f0afc87787370dba1b8489c91110ad65e4447a89090b6d18fe371873721de0b0c8809527041a420a2f7c52d11de4a8c2f746378bf6446a319c4832dfd00960128c948c5f0094c124273804a09ca0bcc02502f1004601280108c5700947b943db804a0f6a1c9c0250725189e0128ad08c4b0094b794623804a5b3230cc0251739185e0128d328b6f00942db45f5804a31a22f8c0251cc517be012862a8b93009461d45b9804a35da2dac025198d16c60128cb68b5f00945b145ab804a2c5a2d4c0251a9916960128d7e8b2b0094643457d804a35c22bcc0251ad515de0128d5a8aeb00945064569804a348a287c02519d514060128ce289ff009463a44fd804a340a27dc0251a1513de0128d2889b3009462944d7804a303a267c0251a4d13360128e788997009462d44b1804a3092257c02518cd12b60128be28957009466d44a9804a397224ac025167d0726b0f81a30391123625986850f2225bc44b90ab04a2122e3ea8ed8890f06a423ec7d10bd5115e3e880f888ab) (q (ReplayFast.packedGroup 6 0x2194352883a80bb0074018864502da07040b3805b0d0e0d943c99497224e40cc88f856d0a26392a02dc3650f26007488840598e72040a018c3650f26007410a911100b2091c018912702da0b6a018d1011e220da41b2831502960a7c7e2852b006243bca7e95f500f20ff42009301223e0ccc9cb805d2d164372018c031062a016c16180972d16216c86e92ad066a0cdc81987ef22710a7e0a5816702c201b48199055006e15b406380f110c2219499388f5215e44c4a0e9301053d091e02c801d06ca1e4c8888215001e0da418a814b0562449c173816702c20b94819905521de00dc2b680c701e22184432932711ea42bc898941d048d0b9e1b2879306d2003c10a801d00b20ac48938f131e2244447e2844d089651541f683f321de0d6c9e1805b21ba15a481942b18f2605b42e18fc5041a420c226844b0e720efc2e9429fa1de091e88f8513269d01661b28793042a1dfc0b6832c803b00743bf82b1009e007412382152b52003c1b286470c921a1c3c9805905ce104c48e829f065a037452984b31e7e4854471844f04e10cb67e2820721410a7e00781f5053e0fcca1242e780b20d943c986870562007412382152b520b9c16d80dd14a606f47d3821121290b9e027800f03ea0a7c9c685e502de124c1c1833507910b6e88082111f89016602c82b10bca4f8c0b3801d0aea05845578687048e530431c800f06d24e1424d8a8b01420e14226873a85630074184869d042a003c1b4836502960ac40b082db00b2113426e93e30efe18e43438793270a3a242f5881705ce43fa184c63b29b10b9e87d90fd209643e40be862a85b7007416d42b1803a08541b4800f05620b6e332877f0c8611f49c242b1889a07e2150c4391a1100762e085c325ca05ac0b682152b52003c1508147009e55942ee84f50cca1ab4217869114f60c2c1a08463092619540d9801d0ac50a862e085c325ca05ac0b68247042a56a400783690542520c27a86650dc21bac15886992be2190c0fa85eb2cc61dcc24985d307910ac627a86eb0cca520c972869114f60ac40fc8665089a628c41842b18bba4e3418589168543013c26981f9243a57c4226826d90624c74a654247801e08b4344823f02d605942e085c3276a096c9728189096e520c332800d13461744af882db288108fe344877e847b17349c88bb2844310148c94215801e016400841dd8bf217ec8654197a50620c20c4c45d24a105f63ce8797224d05263429844828f2a6410682031f4d04fe0bc81dc82630f6c9b44129890a5bf2089c6eb0a3904263c38da4820714b4297900c820350bca4340f59a2234146368c0b19d21a0c51d405382f220e415a87eb0c5e1e4c0c491f2801f003c0d4840b00a60166ab4960c80a7003c0d181a900b200840d381970816014c10a810101ea06041b28d93004238ec6628e2d1b9630fc65984890cc2488c4b7897324ee21442b8823c82031f149aa40f5801e06a40d1836900b200846844059801e014c10a81a9081619941b483652be21a1c2e895a10c221c4c2238a7b0fc60fbc1fa830b0f2620c41368653003d014e00781a9081619940d181a7095a0da41b2822300a600849d385d103b6077c0f085c10b860ac439c8a351f9a03d468785e50e7206a451892d100b2258207ac7390e75014e256800f0352102c111836906ca014cac783e30d161a3cafa87610fd634346cc8f791c05014e00781a908160d941b481a3095a088c0298e3d2ad2126c33280591c4a170c9d380f50e362df4b36873314e23bec2f2851d0e9a34243c981011c821f6c1388406820338dc138865c81eb15542ab82b900eb179411040598936201c3328197034e06a42888739151628c4aac807b13d60784453926b04621f1c03a4053881620349c285c11c7620349c285a31c5a1d6c61f86731a11003e2568225095a087402c86650cde102c41c843f01ea19c431e8639001e12b41b48365062a57d40298aaf02620594a1484cd01ee13ac0808103066e044a081d12d226e1e7489f4101a7d64f9ca4440f78bda3bec97f855680a70164332840b087e19b4338800f00a60da41b289eb025103d602c866508160e3c3368671001e014c25681fd06d20d9407a8225043a0b9c4f5843f020101660078053095a07f41b4836511e20164084833901ea0cbc112821d05ce27ac15080f708160e3c08040f79e1a190c32386490bd612ec23d83ad088d01660078053095a0d9402c83e30b863c34112821d274e05bc324837728520c2426883f3003e4e1202cc0f7001e08fc4788053095a0da41b2840b04de087421f810300b262942f585d502520054557813103f504a6205838f03fa0b9c080405982f2102c41c836504de10fc1b495f5092612b43e5953100b20ddc173816f099e151c09f4059802a007418481fb06821f1441f80588207102c007826f087e12b410e849302f203dc275823f00a60d940d285d113d617ac11883092a620eb41a084bb0291016602c80d6820305e4266819d09560cfc01c80250c4a04a425740f791e258f42f486430c96003c7868179081620e42f68053095a0da4137821d028e54c421f80f702ca2abc1ce89cf099d03de081816e80a712b41b2800d0016040427684fd081619942e185f0801f12b41b483650b8a05f4005810107e2089410e8247001e201c24d87390f260cb402984f30d42) (ReplayFast.packedGroup 6 0x5a7c6a982cd05ca22242b78c47045629ec2b284290022238cb4f830706c6341424c8431170a0eba172c68509664854908967d1056574c1d842cd831a1252163c2cd112e25bc16342cd859a485447192772a5a311c4af930705ca521446992551c490b96a428dd92d3e38aa166c2c712ee23b44cc8e24858f59f40da84b3215656ac3ea83450ef2393a09cc429188d008e21b802306ca143a011ce0714f6497c1158c47058e5fd447180290e9a124c09c84b52e260a44183802300222a1c01382ad3029008e7038a7b24be08ac62382c72fea238c90a80290e9a3cfca6588e51c0e29ec92f822b188e0b341638e07060e29ec76582e500463962172c8e314f6497c324864f27b90b3672b87911cbd0b1e7038a7b24be08ac623848300521d34320864f096a5c4c14883071d962dc421a84c111ca532c660866308490b0e6c08cf306c634e215ac4a7090608cc158c4c311ca49dc6238a0f1c950a7e2d6857a85035bfc6eb424baf4a358a11dc3a9089a4a4a10ac485094e1304471921124461a1490a96a11c4223944af92772ed6198cb3b9249116e3ce436887bd0066232c3db81b9036e031c3ec873d1289071610d824b1605070e7f085fd1f5506ee2b982148253108c6e041238c8a1a62044c123011220c40e14123894a1b042548089894a052cb8d8c47031a10a40088439089e238c90a967d01121294b8d8c470296063421480110872113c47192152cfa07a408f9179093a201c6cf82bb0376381c1b184a52e36311c1158129047502262d68439089e23a4428871f10ea238c9089215094a5c6c62381b7038a022c0448a050d0a07a4aed92230f061f5c09188dc838b16b4b5e41c382961294b8d8c470852004421c844f11c6485479f809d0b8e22fa094c6850b5a12940a5831509021d7c54a8069243225ac472811f0f024a9caab82ff065103b647b8d9e812b33043608cb8801303bc0044023801e381c14f92c9062a008c04e8c470013198c34184a5045212142d286c1098604a4adb84f911c623943a7921504d649dc1288f39038a070c0638033001224ac4238843012a0c142ad845b117a1eb41cb88ba80470a7c65e80ed004656a40a9402381da0a7c4068bfd00460ed464e402394f6121421f838309263e3c47292f70986323c24f8023052103b614f8c7f056a03b4b0b8c8f17fa128c05540ed98fe0ac458080ed06ce2ff41408c6c856b0a7c1588b0103920082158c14b085259145fe429f99760a7c15882b50d96129447188e5242a257cc59952518923934ad48d6326c61d7492c8dd6856b12945ad834b2b522ed45668b9485630274b418bd2853f0a7c04e863317a50a964719560853f1294055829f001e2e5214fc4a50156121421c94e5001e358a14ad90309e9094eaba80530999091e05c80c100e2153a10ac2c1050a0c84451894108f1082e37582950bc2157427a41e382f220ca0e0c68504150696242848f0aed06660ce81790315035606a847a82fb22342644171887e102a0a4c09f06350426357990a820b19a40bc410382060414c6a8d1a820b1d743ad8ce08207399467287651a55040614980b481ff02d439040f58dfa516205ac8a7009e487203bd4650d31015e02b90a9040e3f3a02bc20904223ea2029c03901ea052425180570156015c082840b0206003c33e80530c31015e07a800f08160524251805700ee02d408085c8816b52142054077890a05e460b85a901fe4d8c03b86270af2107c4b840578816003c081817900ae305c9b1862702e101de17785ae80af042431680f50eba0524242800f0206015c1b680b500ed042607a875d08160ad40a484a3090a04220a4c0f50816003c08181790c2e1d740a484b126c605c63be88350c5e0c9a0a4c103001e185c07a80ab01ea040c00786170816188c15a8170820b102c08180f5033206940828149096205c626c89f2829303d4082840b0332128c05584ca82131364adc4107887a3d4a081c103020b003c2be410381ea00e40818663094e6342081c31509963c0c152864500ae041c4fc410189020dfa07ac179033903c6248814901e103ae11b80ea81e31a1412940a18e663bec39c40979dba2f9202ec05d1f3e418c15f906080bb01747cd82c11f31017616681e280b7016c8be82bf22cd016e16682c7229d016686b917f286e3f7200ec01d0a6a14cc28d8ffe806f1214080401d951a14e429191c8801f0d9400781790c5e1e4c082400f806e003c1b28215003a03741388439089e238c90a98b3274e294a01bc365042a00742e186290ff1003e1b28369001e085400e823f02da05942e193b50ff21ce413884b7089610e420140318212399200ec01d042a0da41b2879300621914344805b006e01747e280971cca028489385c300b208447128d9d046e32e2050c01d0062191402e80971cca016c01b83650f26085434386891f8a56a41b483150296168c29580a121ba0cd419b816f227205f4898863f31c6154407a40a18a563af42db82cd2261025e02d83650f26025c893856b0ada44e419e9032812f085401886870d1200dc02d86490c8e0d943c9800f02d640cc19682db0ae607d41f6913907e60cc202fc33b08f501762e081c0806f016c018864506ca1e4c18a816702c22abc02e8511014205c40b0816702da052c893903320aa0a7c01b856d018e4284078805f10c2))))) (q (q (q (ReplayFast.packedGroup 6 0x170c18493a0856b43142fe91d2856339b432a42918bca154a03bc68700ed0a362c192e8851717d42da428395461f8c98a832b0abe10ca140d0b9040e3fa2131c6030c1216420f9c06d1c1e4f240f9424b844a07e4008420f902a082410742358036183494d8a30835f1c8c00d41918f8e5aa2050c0a1028329fc2ab801a8277169c00d4139914e205c45f4113a906044c27a4105820a19a4287410d800a4b942bf92e8820f006c28b91168107020c22340918122006a00ec555003a006a075ca31003503a618e87f30281034e06989b2817f18a400d4095ae260a4200dc01b1c490236b49982c81133f7cc1440698986238c113826b0cc6600c4729277242a5a0c05f85a480cf10f41454037894e606c471921108561a144c290ab07623882011d2d91115006e72984a7004600dc00d80eb188e120c26188e524ee238c908824d068a199c0868821104a4d7200dc01b090a395200dc02300360aec033806904c6311a034c4a70986238c90888e51caa00dc1168a7b00ce0d14331810700d202747ba82831c0e367cac7925f17a654ec6ea40698f220d1201bc037188e008c9058067250a006a01bc4a70906130c4718cbb00ce0b941a24023894e008c01b8c4709060ac201bc02300d2006c03384a7068a10a4008963b086a022c47188e9242a484445c803719721a148bc81c12fee094485592231b3a381c08f81b50faa1e04445829d0e4a0b5201bc01b00460d140338429002258ec474885110ea022c15d80c10cd601a425380890b5a02540ac849d01b21ce479e87252b4e2a2c2b98ff2804701a40338b3b160200dc0118b4080d3019c59e801b00ce0d1403482b5188d01a615d837300260dd200dcd0f003601a4623808d0b2e238c472921124ee03a4086c48314f6019c253834519762cf46b0962901c618b411a882b03021f5408681258fb60272086c689045a4ba42e887790abe4afc27882c8820f129c72a80ab1ac103a662381070b2e23944af92771caa3ce4bb59677249203640c0874d0f76589c0744107894e311c2cb88e324222394468808d00ce126c3ba95ab013a041c005828d06c61a7c65d8d9f2f1648bc7034107868a311c53d8cbb045a1a1c94187bb09364ba43d187410f8e09842af855d1baa0a245e982c909921de43f28e06811b120c0468685094e165c471921524225a8412890ab2446047c0da87d50f02601c083408d8d0a25446cf4069803601a4905810d011a3582086ccbb01d7019c4c88344811b129c0468aa111c6484490a834500ce10a4342917917a64934b5082512156488c6cf81251c0d02360338b3c80d3019c59e8e55068a03ac703813900d25aecc00813b011a043438e413981d6381cc4988e3242248542538cbb0d0a2794b5082512156488c6cf8125823e06d42d540ebb126238c9088485068a019c2148f75013a03ac65d8ab317a503ae1a2819100d3482c03383708037006c72584a70d82395200dc06700d2006c62382b51679006e1a28e07094e006c4f683e91b3d006e00d8cba80d3006c033806900223da404e80eb2c722c02075c34500360ad4623849d111e32ea034c067094e0d14214958f188e2c04b8d8cb88037019c34280eb1c0e01a40929179046e25443ab8b230872120c24083830022311c00d8b12824b2c6c0448d9c80d30d8c03440eb80ce0d14b3a898302720042034c685094e12d449482ab00d203ac47192152422605412890ab08de5aaa034c067082610b40348d38820f260c703406780ce003c6b04067894e0d1455088e3242256ac03386670b824e9472740679ca6019c1e38e4a80cf129c0928aa111c648441a28c47020e0d2cad5834517a6019c7274125868a06bc6234107988e049408341afab523582092c345024a1a1c91d816b0d8904961a295a91ca6114c092824b18fd0496240898f1c9d041e4188c47068a56a408392731ca6129c21c84c111ca257ca42868c820f0d14ad48e532c260eccaf18ae9228a44dc3fc872506ce343a011c023068903b607691ed0fee47d2076c7fd0fe647ba033c66b00ce0954abb96c9106103aeb28969f090234e2011c023058e1594259810701d60e3c07695a9188e049400897a5118a389a092c023058e041c075838f01da56a433f40eb858e008c083856501d6371c71397a52d6e00444528e0681d70b1c01182c3188e041c0a585651306381c09288a500225b9421c80eb1cad0496623848300420a0400841078aca1a1c2e893dd1112238c0838125035e311c161d5a9290a34e20d7c56513061b544fd97f51c0e00440c084131dc904966a98dc70936115a083c5d10d0e4f74471864d001e354a076cd531a7254646b14023859a15940118e070fba5adc855809d12ea1a1c2e8889b2cfa06d43bc860f15861c4ca0c80fe80470b3416382e511c6008c076969f166245e471440ed85ca238c444856501da2c4c5918b3105a22c2c0838181035e27ec62340ed8d0a0494aa687d50fb602743bc81e1002226547124023859a0b1c17288e30046364458d80ed1a5a19341688c471b0233a40d7810680470b3416382e511c6222453d8565096a0b9c01182c31b8e354c494925f2e263414148801101825d8a161ca7b05a2283c1618c47125208ac92f8cde80470f4c2598b1316462cc41b1802316150b9e16682e511c60b9cb4f8b3085cf0b3416382e511c6) (ReplayFast.packedGroup 6 0x3aa0ecc36d0139072e808835b200507167de833f1f7506ee01a803f2e3d06c600087fb30b1054e0a9809c833b033c0ce41a5888600d20d0cef32069034e33285d12b42034c32a419d8b06158a0bfc68725d105e605b803482e702c439c416985ca238a0b1c0250cd61a240b5816529e5056e11f8024829362dc0b7413f873e17ec110413989065cda098cfb9040e4252088c247028102a6bd280da812b0e1c0544083896a0252011c00f004a0d9c041802300a6003c012836704a6020c0118b7480a7120cc3c88e3242a4844b3e90ab036a1f543ed877917c1008e007802506ce094c04181310b42170424b88070706266447192152422014cb3e81e92156488c0da811f0faa1e0417980230ed20a2432782b30221014e4038c7129965b943a68ccd0052014a098cb9901ef120c25384c311c6320c90892151e7e59f4855848b1add020e24b88070cce17041c1843f02b606c419586a7285a16642cd88170b3d014e34385d10b2204e201cc4c7004b05e40ce8039010613340078367081652140128053099603bc0d0402580a6052c2bb83ff182e009416440a9835e1e92041c40b290a05e400784cd00a602a404181a9006a05e441c8131027e13942df80f6810713340418839033a04c409f89b7029244fc32d92712c9d05260d284cd0eba15dc2dc86192dfe165209fc6272fb902a60bc88390152136488340a9801e102ca42826f02f21334029808310721ce41ed91a3086e00e2041c50109ee13ec27f80ef09ad019634e95730a92190c4be40358106085c10c803500ca4d5405481632e55019601a8169027e020c10b8219082607f40408a7b02fe3c1c840909d04160db46398cb502e60b4447488e71172213c16382d705aa0d0c03281cb00ca05cc441888710f622c4791880507ca0aa201ac0ad010600d40ec82c6806b00d40418687042e08640a4813f02d202cc20e80a50efe150c30785d906de192c2d183c90be602b420981fd010206ec93581c501b232cc253822f16061e3c575422f90a6113a0e2c5f3083a107c06b811f038a2bfc5fd80e5196107160ab8b048377071408c841e806b02cc01a8189824a000201ac083006a563c3f54035880200d43f540d1846208bc1b7403581060bc401a957301060bc401a84d502d20fd421f8217016602740b8946b014a02b410c86430c8e0eb49e6810906de0a64a52818926ae03449bb8375067606ea178c3f507de51ac05980a50106085c10c854905b20c241d6836f270a4f340c480d10187007c1ba403587ea10fc10b8169016602740b8946b014a020c10c854f0d264f347848035018624fc1b794a503124d5c0ddc2f10bf642848109093212e06ec84f42f1a21240ac873911d0376447a0c4d6db058d05a604182170e7202cc2a2854d06123d8404e87b502124faa09fc405008a0fa4041821903120c241da831f320a085c1f48169080a525c10c808303120c241da831f013a1ed4126927f058e0fa40b48405008a4f3408487eb09ea0fd418f813e83130fa40b48405292e011410b965f1eb205b42e39905013a108c2c687b50c860dd49e682c7060e0d8425a81892d8e0bc2211c3e9010610142e386670d3229ec2bf858d2cbe13bc211865505e2118cae583748847176c0cbc19706e9101620283e90e7110160b483e9292e100a0b4c3e901061a1c10b8219076205a4202831f07fb2aa4a464169842e020c1f483b102da020c34383e90e72100cab78a13042e0ec477783fd2aee171c4378831263a05a2201c40322360cfc886441fa03e40bc2f79028880f126c49095ca880b011414a440386b60e5c88443fd8c762924ab78f6087d305241fe8c3f01660fa4252809d0d06104c22788e3242a4844b2e85fd2bb50ff620180b307d20ff404e44039c7602cc1f4809d042e1f6c000840102124fac46781708803150c29f854510e50ff620989d687e3313c62e86c118bd0fa605982170106086405283e8869f197c1a743e98cca58f41e4c687291a14fc184860e876b01141d9c6650ecd0ec63438309157e1462091c63d02450ebe07083ea863f020c04f82170432574432185c1270a0ea418f83adb0c252e422343a98b821a74ae886430cce267c40b85ea84171a1c10595a082ff0ad40d78c7682d34a0c1ba4149810610a410c866b098a117c9d9816901e60c240a441638432085c04180a90d12097425c97b526a902a6344825d08ce4d5405481630f8a0c240bf41718c6e427209fc361060e0dd2041c2af02e2020c0c580b3027d006e297801a874b1c9c00d439d8a62006a1cbc52d0035023e047801a870f16cc00d43858a56006a1bfc52900350dde29a801a86e7187c00d436d8c3a006a1b4c52500350d96291801a86b7148400d434b8a3e006a1a2c51b00350cfe28a801a866714e400d43318a6e006a197c53300350ad6394801a84d311c413441dd83ba0ad209ac42d02690c2e23b830a865710fc33d432983fa13720adc43f02b50c9e3378486832319bc0c840f580c203d2189c14b0851032600780c8820b0414189415f82be014a190c10531450c7611483a484fb1244411426584ca09f218dc1fd1d5d0c1621a842b083e33ba11ec5cd047a2e0a17fc6e111810bbe00b8a328417199434387790ba2487438985e925a2002c10542e78a4e006a166d20b00210b26055857c858f0db400783728587)) (q (ReplayFast.packedGroup 6 0x31606280e1056a09dc8b383651fa50386686875f1a0d02ce0f0821d0166002c02780eb113a4b44a3687e5111502ce25a80b301d607841118a7b0d0e1994af885d1114e4edc3f283ef10624b4440c80150562033677e801b043102ce0f084b509ea1ab4af898d7268a2274418836108c2044a025c025274e02cc0e4800f0246059c0a0804b0236033400e98b702ba0b1c25a905f256e0d82059c2c7004a15d4184812301c205bc1f580b3013e056c07c85090805038609181610282007409b813302c2009400793a703fe0adc395814301c1048e0e48123025a003cc5b816702ba009416384b50e7205249d3963682931ce429e86e100962b1c9e796db023504b60128123058e1ce4059816f026604dc9d3812d03fe009a096c123058e1ce4059816f026e13b4b1b4123aabe0092081c1091e29035e8568fb1057e42d2062cde90ebe3722039c02d00060044039809f02da059c0b08025001e0c242ba80c5125e06540e940c5887e0e0c06b83eb08d2118499d8213120901ce0088003087e491a024d3cd06c100b6001802d002202c42209246805b0044001802d088202c4012922b14460b3c1258021113e0d240cf955b004e11849c2816501ae20c4091402d888202c41b38025001e48ac167802d0b8658dc71d8271270606ac039871b00921e7a039c2410aa901264a49211104e38da016c02d064a02c4220824b059e003c0d38e3b2ab203aca4181ab025500b6058844104960b3c9158367001e0bfc9888e3b0f2609c401695850356006c809402da3660d947fb402b85e648ca001c011000600ac0b5961e8057004400180250d3a234c4184003805a00e4012802d0d0e000c2098061001e012433493a52aee05b40b5816500e60aec1b382f905d60b7c3c980c5020641447e090eb01ea22c4207802b205d040e820900d22d241b4015885b25c6174414280ff23c5031606283331f8903fe40b9566818b28e413880dd05e612fcc1d88e280e700b400880490006296c2234049804a00b4343877f004a00b4343800308260044030800f02da1df4024836705f2110c544807301260a2c0968ab90452129425e88e311ca485493b8103030208740da80ff04a203143ea948882075dac4fd8e6680e7071c09585d100e603fe0ef92d10d56258407f40738d0e08743088ac311810126012800f02da00b441887390efa55dc31d804900e6295c081913e80e750b416b40498d0e50540248f60805b000c008802d00e605b40a4815f03ae1cac39c88310397072c1b29122825704ac7e183692239075e00780730efa05240b684470e72071c08184030a1a55648a68a5682bf0044001802d02920094030815f088e125c1c8811282bf003c0088003005a01cc0b6814904165564283821d1d460dbc223414980e605b41b382f9088600840a494932b121cac3b082710442006c8e2414986ce05b40eb412ba0160d948e74073801e01cc05882f9003a1424a538148805b000c008802d004a170c039c0250612111c1939384805b000c2098011088600840308e371b9637f47b18cb2800700940088061001e000c058815f0256170c8fe8223005a05d4526855103f6179400a807305861f82095c15f0022000c058812b005b0184111824b00f600b2095c011000602c40af83670256491c01081d78f260752095c011000602c409541d58fd609c43b0901706ca475a0afc011000602c41b38025001e1a1c111824b03be075433493a50b86075ca448ac31182057a0ebd2b52a424b4417e86ab1d460134b1083210535075623a8024838f071c7fa83972015071e00d83332381031631680c51b66385c6ba842d074d06ae716875f1aad035606a865480eb1184947836080070044001807501661ce4163809f02da059c0b08025061215d41f585090806056e15b83b4807b435cc5f803d1fe101d6008800302b61fac03a415b802204ae0d1824a80eb00941118061049605d40fd807b00e6003c0e3816f0b861ce410580750495000e012801100c21a1c16380f90b8605b40b581650446077c0ea8003001a0c341d7864b02461584024812b06c21174418811302be056a001c1df0006092a0afcac30c0a182c11a415b8e7206c2095c35d14b20b843c640f9a74e0092030c02502b658e4095806102be094c7328661035600449d383e32be217440b681650f2620c412f80f90fa237a4195953b04e106ae0eb815b82b6057c012868902ca487c25b84e082c73da46b7412b85d20092063c42111c101860af8c5d004a058ca48400789020c043c384a31eca238c4729211118e3edc95388292aa607dc14787010c6a018413382a708b622b445787ab10da04ac00380c7070206ac191827f0ea224c20afc15b02be1e1c01281650b864d54129879302da0cea1b7c3bf06410cee7e28365223e548419991308657112416d42059bfa06bc102431f8d5a13bc2b1412d8b62305c3af86568127003c71e812d1aba1d740498e6485e7120c31842f186b63ef210cc2191f810b5e88b801b1f950b568148397205d0b26012818a842b0044905882113422dd45f38bcb16be1cd410a86630fea6222154c57f0bc509be1c38ae2830f1aa40c38848848f10e410a41d183a217f42fc90c2825308f40948cfb083233c2094d391025108fe1978f94845f40441cb8ffa8443403c1cb8ff884330e5c7dd420b8e72) (q (ReplayFast.packedGroup 6 0xca417a84b5060e042ca9f977b0bca044409886912f322aa4024412bac22046a075c55301d5049e22a82cb057a42d208dc3632416046a091c3cf01f1034e07c868701a5046e964801110620c6a081c00b299d03e60c682c881ef4f3413440f59f4e082409840f384265ef2078c6210139036604082110261021e04380d90006172a043c1e10d0e021c01a81e72b41021e00180d90b8e03c400182cf010e065a078c00301b257c42e540e98666006c8e140d981b202ae34e80aa81b3078406c861301d2008400e40ef86ee0d141738fee81d320dc0f083b081b3078406c81e7006b110401a40d983c2036428c883681b329ec0f087e50c0e18049688015001600840a080cd043a03642c893f7150220da06cc4f5063e178a010c73900424a6a066c0cd1eee0ccc75240cd86ee0cbc754408781aa20c406c80030d0e19a434b85c714f607840ff85d10ef256843e387cd010e1f94ab782890e6228242ae85e5019a4ba206cc0d503c60aba06ad5f10157000c1c94093896603c2046d0c70bfa476a039c1692d3d01be4c18d4880c33a346b380e3189d00f6036803c80ab1a04253920f2bb5014e06a82b0809f0c14094403d8cca02ec55d89a2805b1ce4398802185c64a3c3718021005a435c17c86e10dbe1cbc35586c90576014c28583d12a4200f4027805500de0184832906b1f12411a037c01b1fb9018607a801b200d01568bd91bb01ea41a2027c8ad25c60a1c02788ad25c60a1c02a801b1fcd01561cd912880a70084370872f05f60092027d1bd231100e60e2801b06ca4422016c72f05f21b8436f87b9005a2004889801b1f8d00b67dc801b21ed00960128ff106ca46ba012c01b067e3ff2011d3f52b11008601084cd0dc21b7c39786ab0046229c28340238dc2008c39782fb1f760d2c88440238e5e0b9a010c0030e5e04ec1c38b430e5e0e1c0c58021101a168c37086dd1592199c34d40218e5e0e1c0cc872f02760e1c53d85a30dc21b7436f8003166600845648a832076166c329855f169a4a0c43f808c80431b7436f8b450cd20c845929519274a0272003c42d2ca24214471862d2d45000e001804f007239d2001c00f00c2013c01c8093000e0094039802d199a013c01c800718b2000c0278039000e024c00782f3094e12f4471921124461e0485587d5242a59f40da97f7023e070401288e911724b3c70880211cc2222c1b38023053a1022016c4a700a600b462c40538156300a012c00f000e305c0308003012603dc01240078006024c007803902c6024c02994850072013c6f280070126113c472895f00aa00e4027806100de0dec66b406f800e015404984a50072013c73b8acd0125001ea428039009e379401c80610126013c2538025290a199400181fd001e01bc003823b18e501be1148093089e239446888e3242248540078025290a01549cd866500061a14139967d244609ac0db81b90df201bc06c92590e7a1d8c07488db06fa1e2a074c45906060c641d181870741036601c804f1d0501be3428273089e238c90892230df24854b3e81b9036e08a4bfb88e5254e04bc093878906fa099433a80d9048a06043f981cc80ab52140498039009e000c0fe8061001e48ecb0880d901e6014c151805500de35e466a8de909021a1413997f701de388441e87d70fb234940db83671b6e063c093878904c901beb08923b01e60a8ca42809300a63b4c01c804f00060184007806f190a34fc23f8685038209cc11b8e21107a352c3ea8d31036a1e044f8406f80de521401c804f1bc901beb08923b01e60a8ca42809300a6060406c8039009e000c0fe8061001e03bc037800718e501be0498039009e129c0298f6511ca234447188d52422000c0fe80e900de0d9c010406f858e113468082ad00dd03be15d8277089a203a003c00f0072013c0308c8502960aec1b38cd5000e324a055c0ab19ad024e01c809281c34adc52b40c59182178c059c6ab063e005496840b18fee467201cc039017e000a039c003087601ca04fc0b1013e0e141bf8fe8816346247f3839d232d027e7f28331231501ce001843900e6024e0278e3680eb109c21c8dfc80e70094343807302da1dfa039c07306ce000c21c84130f2609c416d40738542000a029c4390005013e0018f69009d00ae21c802a809f018465997a5000500b66b780ef1ced00869128dac80070094010802d00050086030802116ea00845e58021004a014c5af40218006008401285c10d3a0c2419388308097556410e402d8b820e2c34e4021804a000c2e080210aea0c2434e8667079a4e12010c0250b82199c9d28f55004200b4c66817300960d9c17c8793044606d4027836b03a9013e01282710b82574433c8061001e05bc08f804f068e093a027cc8d10ae31f2025c739005b00942e0869d005a02c40b08167013e0b1c4d682b7075220c2016c0250cce17049d28f550042007444e9559294e088c01682c70136111a016c01d2ab2088ca49958906ce110413882051c75000e00780250022000c01680730392048c02585c302da059416380b30042013c03a8093113a026a049c0eb290604aa03ac2c7004a024c03a850d01d613d4375810280eb12d404d80eb09ea01d4089409bab12524caac888a809f12d4005850901d64e0c44a804f04960fdc04d812b018a038204dc6e701360c3a070c36d1ab1) (ReplayFast.packedGroup 6 0x239490882af034f20c40d342af92be39947338c4f2cee1e644168681055b067c06d423b84960ab42d6823a855b092c2d181d518ba0ab470a816919a22d2c77f824a855b2d2c2d181d518ba283c93b88e50fbe39f20eac1d502a503ce68b80f31a410a9e2fd911884df09bc5f242a394423f42150c175009a009a14dc00301390a6671d8e3d0eba355a14ac5ff2149097612d825d09725ed2147c0cd1f810a2e7d783971f610a1e0a0813700350a160848ecc8503000c0a241d7ae9223e43d0403b86ea0f64163402d807600b2062d8f100461c4cac480c525a2002c0eb4023813e15fc011427f865e0ddc807427789063882134c44d0822112a133c8312996113212fc25f20060d14804425f86ee0d948e6422f95460a2210cc35b1e010826384802c81d303a411740ff8206050c0b581cd01fd04ae0958129069a5102081c0030b8d03be07785f90bf64302077c8d7217d006e10c833300364432066c33305e102ce059810325b902ce3958a7b0ba205240a180cd0caa02cc27a88c10016082203bc14902862aea012c0ef004900ee12f8707000600ec3ed809d106201da01dc25f000603d401d816f024900ee00185c70e720bec17c82250072162c2bf80f5100e179440e803b0252118c2f1425f8e0e0002051c0bd0146097c16c80b704cb000c0aac16301aa17442e3857f02a9097e12f80bd04ca02dc17b956f0361099612f80bd016e100a12fc2fb017903ce2d68b0c817b097c0a480030286058c2e88aa91556081407980bc84bf052400183fd02c5095602280710a7e02f2061c0c31061094e3a383108413050c10480cd001a270a127c2f32f3d092e7168b330b5a38ea122c149005a00845ee403380663b8a120c5d1040908f610685f7033508ee25386c1169908d6016802113c10886001837481f3021c223407380e603e201ec03d01f1019603280f8841b635c07c420b9ec203e2104c3b301f108164be80f882ff05fc07c41ff885203e20fdc41d01f107ce0f980f883ef0b9407c4037806e03e20f3c3b101f1079695880f883c716ec07c41df8d7603e203bc07701f1040608080f8816b02d407c41d7852a03e20eac25501f1074eaf380f8839b0c2407c41c98aea03e20e3d57301f10716abb80f8837f123407c41b9862603e20dbc59d01f106ae4f680f882ab055407c41a78da603e20cfc79101f1066e3bc80f88333276c07c4197950203e20cac8bf01f1063ec3480f8831b500c07c40df81be03e20c5d80101f1061e94680f88307229c07c4173a43a03e20b7d3a501f105b6ac880f882d74e1407c4169ab1e03e20b3d35501f10596a4880f882c74e9c07c4161a73e03e20afd38b01f105769ae80f882b71dfc07c414ba56603e20a4c68701f1050e33280f882771a2407c41378b7a03e2099c69901f104be34b80f8825b1a5407c412b8d2603e2094c69101f1044e33580f881eb19a407c409f8cce03e203ed119065e446a03cc34506b6449202ac7db00a9015e5cc8bcb16ea2edc9318be6801f124c0078a51064101267a485f91eb5007e7b885f91f09005696f9406802703e43358499098a03e4009804909320c1c00a84b511523b6a00ac01306c6012424c801504564fa435b954b25b1004e07c83632592004c24c822b08e611b400f404f8216265a024c0f92b524b241b18015055a013c222807d0092004c04f404981f2126433584c501f20054024807d00f2635a024c0f903363b6a00fc44d060e007c23d883100920ca47af4015a592005416640499062085200ac0f92592012422480570026005407a95f103e9005600a883081eb28dc10882091f65036606c80f482230444bb28fb282230834103907480af03e402495a92592126402b811106c65d840388112809f013c11e411381f256a49648049088a027400a920b00221ed43ea8113023742542fd90f8822704a421a842b2c1e33e2088c0f90092015cad492c90cd61a1c08880410ba2183c50a93a4822303e424c95b080af03e49648499002619acb83975c802b012400a80f90026015c1b180f9145256a4964974f017201c4c6b405781f228a4ad492c9089207940098363017201c404f401581f2015cad492c9009211240f280c90026005404fc09d03ea1fac09f401581f21a1c40392c90cd608aca0198d707c2005496a405781f256a49648049089203240088013062a19ac04f811127be13ac29d8363292a3f349d2844903ca02740fa87eb0306015c14086f722ed044607c809f2b524b24024844903ca03240088013062a044437886ab0e121c4c2818363013a07d402bc20f13fa0a0402b87db0d9e42ec7f59177037e5862088c0f9013e4b24024844903ca032400880130222141407c8687100e19ac11589c10ba20644b1e8655051215841514111a59207d4098409f81f256a4964804908920794064811102262ba404f411381f20444ad492c908920794384809f8b8e027a088c0f90932458c089404986c6046cb0884b5060e046c0248111062e0e641b0411181f20124ad488b32592046c17a849922c60f9cbbd807b0bca03aa024c11b2c8603e408d95a92592113420688b501920044194849904560c1c25a89ff07a6004c18a89c10532012420386f10e1a2af41b0809d2f323f3463881bd216642e47d690a90d9e5862024c0f9023656a4964812b089a103445a80c90022)))) (q (q (ReplayFast.packedGroup 6 0xd6c7e685fb179a035a002c0050136139c03d81370052016402840298576001403d80850136042438b8028815b20c40ef409b800a01ec09b81c90295026604f816e810b1c2429e927102bd00a60148a5680f7014403d8005026e0cf4564816080f70aec0848029000a14f404f8137021e03f4273858701c201c60a497d30a0a106c50b4059813e0a243b698ec80a30aec1104029800a0aec0148137013e1c2429e86e3051215748fd86ff03c900a60018005057600a4038853f00865ad405e92bb0d56002c14b4029800a04dc15d814109ce13a4a4095fb032d002e19b833502bd001600182bb000a40740144005800a082400582bb000600a405180c080530014104801a80470aec163400b913a525cac49559000602740b280ad0bfa0e5c1998ff8800b0aec9f380030576042444e80050e1e524c08a800b00463bc40a484ef0132174420d93f680471bbca408098801751b4005949302920aec084889d004604347459531010a05ca011c58d322e51b403d82bb021222747788fcd00460dd4ae5849315a6111a002c2bb02122274014800500a25624aac809d015a0ccc0e182c107963f52028c89d05760424778858d0b1615fc1ba95cb08ca05fa002c0290afe0aec00286ef00a2525414b875905121c4c02c814902fe136c9fd4059aab2529c15d8109113a0b1c01d809b08d612e402c812901fe10bc10a40598afe178c10e81470de60002014c2bb00520164377805da902065a02cc89d0576042452b40298576042444e8e9d00b21d3401493f9065e0ddc755817101e6529cac4805d029e2d1a079c37702120cbc75581710b0a027c9fa83750eea03ca0b8c2632ab103ce0a780f2822b1b9c1af410980060952012c551004902ee10b8034816f084c01a40ad81ae17f48079181057e45aa01ac003006a029405b80ad02f204540518137013a02ec08481b1288a1ed2084d2bd02124fac4018170822b000c01a80b706ea028c0018035016e02b403c81cd02f2087c39d95390362034413e811503cf20c498e88192b9504563d785df0bca07fc08a80cf10621f9c40380f50e261954094854e839b1534a2281cd2136082c153809c80f3000c0334035806a028ca4b403584fa29ec00180790252171c051809d03ce05c43da840304320aa410f80350fd5079e00180a3013a00843da407983ce0a1c0108078850f000c0f387b5013909fe09d8eb884fb000c13e80a30156150c136c26d013909f60518003013a525c136d1230bf6429203cd49700f1092e35796e8835331743c38c2081ff000c07f8143038a296c41840ff813a23cc02581a9114a10fc4188065248d012e025824b01fe532c193858b0399012e418804a834b03347e083652235012e13681a90286071413f81a5009609f213fc143038a09b4923949704fb44dc1ad912284db092c0d4826d08861ce2136d24705f601f2125c1a902860814321813304da17b2123c831026503fe00185c7000605b407f94cb02d508fe0018ae283e7000c5a6413182622f845538e371cee33341238c588263058c0988b7517ce069c5af416397965e94659413188725e94919848519a5046e00181308177425408d85fd283a3a2405d4131826202fc0b185430236083404e416382c603c205dc8730001005e09d98e90176096c00b81f28477000c58240b3828202cc00e42298ba20914143422581ea2df41ba41d5996659d46fe41d38c5a23fa0dcc003261e5a220d3c66309221a0c11487db09663db4ae9954d12de25d493b8edf113609f41284069894a01a20c2c4a707290596145833301ad016e02d82a2829f0ddc13f832f0bfa3ec202ec059029e017203ec003044a0114b8f407980f201f20a8cac9025d053e0a78151047d04660018fde8227000c08c40c7813a0a5400040a980aa0272049c6630cc2399a033c093002202a412580671ed239d2033c0a900ce031c62e824b0b4605946688073109637a2063c0a9012600445a58e650cc20394b2c824a8153031c08980a90b5a024c00880670b46045cbd28b46822f03d40b740c7815216b4049801100ce168c1258117164e031c21c96e50cc22d1c4b187d1030205ca08bc4a7118a031e0b28af48153024c0088067030a330c12585a30872129c7b4809d02ca02a424185d1034e382c063862d022e258c6ed81810fa2078a0d3c22d01ea04ec40385d10caa120c253978b14160fe43ea874304e6532c31681171bb5061604985a300225e940b1809c8127168c033824b01ea05740ea80930152044cab081f711c5044e58285ad198502a657a85ad189d024e2d18067049603d40ae81d51cca2d2c6688eff18b9019e0dc806704760042033c067037202a408985ad169a2c140498af4822706e473e80a918ba12445a58f2f111248540338cd10b46092cc5980f382c6036a054c06701e633442d1811302de02a2079c067037216b45a68b050496549468a896880cf168c0d380671696092c0dc8c5d141e49dc4728e7d03a6004447b89572c7636c46b9836301e5019e12581d3002206e42d68b4d15ea1d6c1e38f431e762c5447281850b1258ec5938b2f00ce03ca0e9c23b0373092c5a18e670b4612141568113037200441578cc3094a61e447192151e7e036c41881d2855b2d0c7338485189e0abc661987911ca49dc79c814f0b4a0ab2157c24b1cce168c253989311c6) (q (ReplayFast.packedGroup 6 0x2ec49b40a981ea4fc204dc00303fd026609b82dc812312cc00184a715fd01960b9818309da14ec9c6820c806b14ec106401d8006007401a8483029202a201ac13b006a32ca00ec003003a04ec01a814902a6300201ac003003a00d40328cff244625dc4768b330292054cab08af480cb000c01a8793027605140328795000600d40a4801d02a60274ae98d932f72308201ac003029200740a9809d0c8e12cc04c8b332d6e026c4718999006a305c579808306c62bc44d38aec806b000c04d88e301322ccc00e84b30cf25fd42098091215625d444d803504a1026e00181492baa027204cc0030292027404c8185000602640a4809d2d6e00740a98c3704f2000c0a481530c8e61e4127847f010630aa04cc003029200740a98c3f013a07f404c81a71c7902660018149003a054c61f809d2d6e37f44528dcb091207dc444856f1c5a0db409b89dc80cb38ec0018149003a054c04e83c118b900d60da8035044500a61b18b14803b000c0a489e9000601940a4809d2f4a026c055809101320194259801d0cf242ac5e5897512ee226c476825105a206d401482ab171102ae00180650292027409d97a510d5026e03280912dea000c03284b302925a9404e4029829200a204cc0030292047c03284b3013a064c0f44065827632cc0018149013a04ecaee8a1112ed00fe3108010804b1c2493892ff0641007601f801d0156009417b8266804b000c32186390c8a00fc055802502d60f34033801d0292027409d931d0bce078c29f94c12ae100fe012801d0c72190c094854900ca179c17b8658804b007417b8024803b007401f409180060524092403f800605240c4401d813202440a4803f003a0504ac484e500060044033909b040e3efa01fc1490c72190c01f95890e2614ec9e885e6807f05240948099012204ec01f8137085e004204cc091029218e43218099014a026ca5e8707273a179a052c5410411026e00181290292031a04cc149050a000c0488149013a026c008809903a2048c13740998c72190c10493df0132179a04dc003029203c204cc64503324c7406f4091800604ec0a481f507f60622047c1bd2041016600181b50faa0162046c00306e102166fe84a72e36382a03ed2d31e2d01ee25c813b045a0d841eb846108ee014a038d2d70ca9017e001948a80b7000c0a185d116dd014600185c7016501260e982768083012489b804100a200d402d405d82760972020c0ab00a207f452381fd009202ac001805d00a2017c0208a15020d017e85291070402422202ec00300a209f4028865102da027c099814904d9016e0d78be480a3014412f805b00ba47741bb901080bb0ccc197900880b70654c664051809201440e5805b01d229ec062405b9d760ccc7c340518092000c852805100b317f40cd809c80a3406c19991ee8093012400190a50bf608d404e40498006082411a8021011a0272021c14903bd00fe001809d080605b42c5858d06e62f9410a803f16be2b8cb408b98807f5214af480568077175410240238f7605ca00fc01f000a1abc15d80a109d2092c00e800310121af435b809f058e0884183816b09364a0c410878d0f92079c2c380fd00e24adca248ef11f9a555c223401f800a1abc15d80a109d21af435b94952bf6520408295c30159002e04f81490505001601182bb0e72002c00280cd003e023c002800b003a03ac2bf80031d563aa40bf81d8803f007c0018ae3000629ec002800b003a03ac2bf80911d1e05fc1b9809c8047002c00281228017008c15d801f0086027c0b7800b003e0aec021809f02b900a6206937512f603da005c01f0576000c0608043001600fc014859b03ca08843ba8645015900a6001809f27020542005c0050016007c15d80032fb60ee402180c10a9e06b4a2384e7013a00a4796805c80170aec11082bb003e010c04f815d0576007c01d800b0086026201dc0032ffe24d2005c01f0576000cbed83b9000a002c1ae94ad267209a2005c0030086027418a80c10aca1d64024803f0016112c22681cf096a0e3c0eb803b28d603ba024c043000603042a781ad09ce511c144803b0e3212d43f54043800604dc060403f8a96009600180c0803f001400f803f026e010c2a7802500164fb2021c03f026e007c15d80431d3a065a021c01f0576639a01fc01f057600fc07f9494807f001400f800305761ce40758043017602dcb8f401f8092007c15d803f00a2152c39c40518442014419e81c903c9014604f8150809300140919507003d00fe15d81370e71007e002801f007e00742c680ea807f007c001809f057600fc05d80b7006a01b40dd813701a205840ae86472f8a0b1c11083390f6605ec96c8a9c805311540288048803f001401480bb003e2a72028c2cb058a159c8a740498092049c15e85fb22f901268b385fb2159007e0288005026e153c273802901a202940d680030146027405d82bb058e08841a8835506ae1ecc02c81cf0e2a007c165813f0092016a00fc003014602740ee801f00b705ec02f819680a3001401480b701760aec03e84028053000c00e813700522d2c047828e80530aec00e80eb0b16088400195cb08c6117c014801d026e0e9415d82c706aa44dc00182bb04420b1c18380c28053007409b80eb0b16000c15d805b0442572c249849b0052000c15d801d026e3f3407c80da8053) (ReplayFast.packedGroup 6 0x2e40638e8e80ef028c03b40db804208241b6818d0535010641081311c7a120cab0805511c6036c90a861b008104c6410809f0262069c0e2829a826308cc12681fd037e04c20a2cc3f00f6355a042c0f5008d016e163800d044100260428008803b007402d4003800608920a0c01d03710176001805c80ef000c03b4073800601ca030c0610011025604a80088113000c044413f803a0a3209dc00313dd04ce00181f6825f05340044053803a014a096c387001104a600e830a824f00740e3412584360022091c01d0b9d048600e8aa8822b007426d410f89c60022086c8770011042600181f0820f000cc1a40db8006036a082c8990011040630a800881ff564c00440fd8006572a07dc56f001103e6b8d800881ef000cc4240f3b0be0022078cddd001103be507800881d7000cc5740e980065ad2073cf9700110396827800881c7055c00440e1afd6002206ad179001103467f18008818f3b8400440bb803a4f7205cc0031d8502d600e87468163000c43540ad803a47da052c01d02b5027600192ee81230484004408b800602e203dc0e3001101c6073800880cf0394004405f82b20022028c08b0011013e00e8654808f00740994045803a04ba01cc01d025900de001801d246a01c201ac29f00110036115800c8067002473e89571ae5005e001801d013e04bc0b0822d034a100c2bf80450caa63a400b860504b500a60018009028a1e4c27190548037007401b40198072029400d400980060024599400da4be004a004c003001a2d1c0048033007d003600e80190ba2002401980290c1a1f9400640298006140c384807700a1006606a8831000617440048033003201dc12280508033007400688070ba2050c0048033002210e406a8117003219541188ef9006a4c740148292806b02d40c18433006900a600e8003028600245a18b4b1e16099c4a9875f00521e4a00cc01d0006050c019804f022e002406a800d100e1744008843916962d0c32980192996019440c82930e92094c02f81ef08661ba402382a1068202ec58a405f803a4edc9bb811a809f000c00e80d5001a201c2e88143001208ac24e865500324a7414982532c864d94b69804f0866273200cc5d10e8602b498e822e801b000c59783d30032017c03380d1001a1fa44909230801b007400183d30122027402f8009006600442e880bf01a2037c07a80b110ba201c11686550d6a158c006807b0482060c3e8938c80f7007400183d30122027402f80b1001200cc00885d1017e03d4403822d0caa1ad41fc80d10a06183494591f700f633fc383815b0a92030c89887d1018d037e00e85d1276e5c3c30740d1803a000c048809d00be019c0588009006600442e880bf093608b407a830b0d7a1adc08087c702e62174403825703665b2c25c8cff252206440ad939d019b44c4063c7fd228102c60018009006600440e08b0480cf00740018b15169600242508033002210e47b288e910a2239493b8091013a174402f880701ea00641e980c70456212c32a844900ce1e9438d80b10e8602b43bd40b1893a02c494e913d2332506435a819d2475031e0018009082d017e25080cd03e500660018009006600445a18b4b0eb60064330805f15ee031c0e08b08818f20c40c3405f800600245a180190cc218b45a5875f162a1d34048809d09420f4c019801109364a743dd94cb017e037c068885d00be031c57840df801200cc0e0801081a3000c25080090066004457e87dd018f576c23f858e80331d3400c94cb0077007441881c68033000c0048033002207045a18b4b0eb6128400c8b2d10622c24462818715ed0066001800916862d2c3af8b150e9a126c94e80030f760f4c0198449001200440e08091013a0064009803b15d605f457e403b8f8e018c1c697e302ee00ec11e820e8033000c048809d0066002400880bf018e217400c8003001200cc0088b4b15e22c644c985888033000c25080090066004421c8b4308fe23141bc88c900322bba063c009006600440e08439018d0246004803301220042066c003001200cc008843916960d3c5a140918872608c3408451123d00ce0018b4b006603342418091084206dc12480031fae2c72048c003006605a45974033800603342418227012200245a189d90986238c472927713f608ec0019211242a2d2c1358032819b000c0ff8af4818f000c5a58afb246e48ba05dc3c715e9026600180c6806f529caac825a8057139409b88072f7e28fc39f817e8013007404f82470006002401b8ae30056482c0684037800605a413083de8057000c0668af5006e2c544cc88e524ee120c015809d013202fa01bc003019a120c3a08b272d3e5464472809d24ee026413080bf15c5002600180cd006e2c1400481f700e6238c5938999017500260018b4b160a2bd45a681bf168e5adc00440bb8e82038201bc003019a02eca4280df09022c1401b8b2681bf000c074801319fe037c2158b2681d3000c1218af9006e2c3a05dc23f0006054c0d180ba81c3000c58a40df80062d2c11d8685046e20f423f8b1881af007404f824681a306ac1b840cd80062cca020c043008100f600e8003007a055411440c780ee08a2062c01d02c100ce9128032818707f419540c189660c7204cc099008502f609b85928177028c07d407580ea3baa059c0bb28cd02b60a196488157))) (q (ReplayFast.packedGroup 6 0x8cc0fe802503f205d401682ef07ce177c026802a805b126c94e83c50f921a8439680fc804b0be40078ace803f002c00681fd005a205c03e802f003e2b3c17c87711d9a00940c6401f83fa3c541fd844b06c628e400f80cc805f1cec2a38182805b021400640298a9a150c0368009001a03d40fe804700520bdc05982210116112c24b8383001e205c4e54029800a003407a804703fa01b40148009001608cc39d81b11032205c30287af015a00ac0468221015e04f4092902b204e2564812402b82520d02014c2ed01d10026005800d100e03d411980f7004e00242a6968d015608c406781b10c0a013a004c00d001608cc089833d004e0ce494e811901ee07f400481090fa2022412081f90dd25a541f983ed14790026006800b0466044c19e8339253a07b400484270fa208cc0fe844901126132013c1170019007e13880f90061001e09b8006801b02fc418801f0906009c021800c804f20c400f8439089e239493b80ef12be399c331974b0f7649dcbb581810286067c2f680390a8e1524076811128a62a4a00fce3d003a038471680bd017d007600e8e3b0872031473284a701e5007671d801d1cca19840339658803b29ec71d8483003208b404f800c80330014668400d931e0a6a003c4e500561e8c00e80a08007000c39940058032001c0068005101a0a64a428dcb0f824c84099895c8033003404d8007000a203412680190052521402b4019801a026c1158007000a20346b98be500663714732829b03f6099404c400d800e0014406801918ba305c61f875d152a12941f888e910a2031404a40078032001c0068b5f187e3174002848530f2239c42784a5101a0fc4062804b035e30ac09a842d0f820164402400d8032001c016400b83f602fa003c09b000a09340058bcb00221214b778013176e02c4003400b800a2034126802900160a043c98831021e09c4837400b8052093400681d4800b002c00c8c5f01362f9c0028d751cfa59d406a8e171b66003653d800c8017001401f802f0032009c020800b003d0106bd2829a807f00bc00c802705361a0c1268c5d1c760404024800a805f00fc00c802705365e94b5b800b186e30fc5af802f078500fe00c80270536305cbd2800a804f201c013803f008201446ab8439089e070434284df11c6352408f9215242259f4aed9223036a1f543c0980700b5014642580128083009c1268685008238ec08080498872137a020c0d50052364a01fc027003200b661f80298872014422740278032002c61f8b5f094a1a140139239186d009e00c8c170936009c3428307068631744e48807005e0d8c0f084b518563034216864d08fe1c94bfb8273107a238c47480910faa1f643eb87830176605445c86130c9e0a74a8782d3018209ec42240278032317400fc0d51841002e126809b00222e6406480970162562a002c029003e001404d8027179500160058005003230fc62e812d0059007e0058005017d002e126829b001607f46e28162801700640058415187d002e04d84151795001600c824d004e30fc115809b179600fc2d1807903aa01046848005003e28a40054041803230fc115802a807f07ec0138019187e026c5e5849d045638ec40380f5049a38b4038875f0d0a12cc0ea9503020a25ac6c9811f0f0212d42e880bb00a621c423780ff17ea342201ad643013a48ea016c01918ba2a54474885111c6484490a84810d0a247c05d967d03d20344aed9223186e175c0da811f18421f543c09807181a569c002875f189d00a671e802780a22a5200cc01902660a9200cc0290466006401380c51c5a355c71d811d0ebe4d7c93b80731b25009e00c8029046600b4013813714f601840088ebf006a0a6c0a185d1009e156401f8e2d023a19840918888807f129421c81390406012201ac019004e04dc01f4027805a00a4119802700c201e48164027803200b401481fb006a039c046822105ee029c4d680af01ca009c03a83891f1900d614d8683005a00a4119824d023e04ec12c8145011e2f2a016c019005208cc0628112803300a411980a5020600d4075858d005a287c00c402d8206163400c80a3292e00b42014035814a040c53d803500820db403b829b0412028c81583651f250106014823300f60514241804100aa0a6a020c029010e01ba01ac0bf014a040c01a857f005229ec5cc807b1d7e0db40bf8be0806b02940148019017e2e6403d87b905a900a60208035002200a4252848308721304028c13311c500a6126805104e200a2028c041006a004403c8e2d00ce0d8c684805100be04cc4384035808201a47168e3b0106038471e80a90e9a00d46c9807324ee03ec48d8dca80e738ec03c896f112e252c855967d2b4e1f543ee81b51a120f746fe4069894a03e4252804100d201cc05c406980823994ab088e910a2020c03c806901521d34ad38d1706c6031a034c483094a024c73384f900d21eec0c78e60810702dc2528f37008201cc05c80c7010603e44c18e0a818f120c25280f91cca2f1c6d240b981f2376a05bcf37008238b471d80d51b2602dc6fe80831b9603ec0998888816f38ec0208e2d01c238f403386610fba5adc855829b12de49dc13a8a5b1b95010606280411e6e036c03b409f813e011409f817f04ca16040658019016e026203bc09f008a0db414d8077003206942c6857f02fe) (q (ReplayFast.packedGroup 5 0x19dc00081690009000600080030021000600280d700020984002800102d219da000c00905361f6c0008005014a04dc004801b14f6008400b4009800a001c00180a5026e2f94b1c8bcb178606dc5d3803d04fd001e1168005800a32cc25380092e7a00140058006801300140528009026e001c04d88e524ee00340778c00801b00146614009800a001c00487dd0fb60a6c0438ca880130014659800500062dd4002800901ba129c002809b001a0b44bcf824f090626c2006c0050136300400288e32422577414d882b0c5a239c42788e524ee006407c84830472330c0028181014a04dc04381af195210840118804801300240018005094e2a842618483001a00445b5920b16a5003600284a70986120c005c09b18010026253972f11c5001e001800516e9000e05f80070006061c418885d0011000e01d800300160a6c7b48c3e8017049c006800700f2000c61f84390016020400780e3023e5e2c22788e311aa48442538c5d186e1f74917882918421e041ea8062801f01e422788e910ea018402f400b8006003461f80790016018421c8007021a047c0c5808c8017001c21c80a52c7208b42e8800d000607f4005844b0892532c3e8807d0256151c1b181a90199002e0039639100e08b40a185d1009e046c01281eb0a8e00540c89754800f00146598003001e050c02280050076201c11581430016174402780bf03fa1274003884b087200d491d93650026042c97880dd02420454880832d07f6030a007c0051801003606280be80173da414d400380060026310829a800702fc006800900162b2c00182fb05f20362005c009001a03d400580450a860832005c00f0012002c006880701ea07f40a38141065a00742f2806b0bbe1f1c06f9639006d00760028233005203d402380450e7601941dd83ab064200b4033802b00620d8c031835714ae31ba007c0090016003440380f5046607f4013800f028e007c014801d06ba0d641a9807f01e200bc39d83b700c900be14893450bbe02d2014c113067a532c044401d800a003407a8047003a00a40168067198500a6196812f0f2e3f04103909c803f00143c980dd0659003e0b38009801a045c004800b0052003c110802b003e0be47c98211204d007e005802b001a03d400f8047005b205c0d0402b80ce01ec6b3401f803e0096016873a803f00340fe801f0642419c78a401f801a03d402388190fa200ba007c0290012002c00680f503fa126c00f929d004a00b4a2a802f001e0ef41b186a100561e4c15986030c0a1c62017c00b001a201c07a81fd0892419c1f983ed26361744029402d836207e415c8290804b003424d929d01ea) (ReplayFast.packedGroup 1 0x40048a7b0016000c00380d30016017400240018012041c00180011fae0012005c0030002076c002400980060004b1880048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36952 : (runProg 6 (evenMask 217) (s36952,get4 s36952 0) p36952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h60 h63 h64 h80 h88 h96 h103 h106 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 (R u44 Z3068 44) 60),Z6852,(R u1 Z3 1)⟩,⟨Z568,Z4258,Z568,Z568⟩,⟨Z1403,(R (R Z5065 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2229,(R Z5658 u96 96),Z2229,Z2229⟩⟩,⟨⟨Z141,Z3422,(R (R Z7196 u16 16) u80 80),Z141⟩,⟨Z904,(R Z4546 u96 96),Z904,Z904⟩,⟨(R u29 Z1502 29),Z5213,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5855,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z285,Z3645,(R (R Z7440 u16 16) u80 80),Z285⟩,⟨(R u29 Z1044 29),Z4774,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5357,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,(R (R Z4019 u39 39) u103 103),Z7621,Z459⟩,⟨Z1278,Z4940,Z1278,Z1278⟩,⟨Z1953,Z5511,Z1953,Z1953⟩,⟨Z2787,Z6660,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3208,(R (R Z6917 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z615 u108 108),Z4346,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u60 Z1420 60),(R (R Z5107 u39 39) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5700,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z174,Z3489,(R (R Z7303 u16 16) u80 80),Z174⟩,⟨Z957,Z4604,Z957,Z957⟩,⟨(R u29 Z1554 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z5994,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z302,Z3756,(R (R Z7459 u16 16) u80 80),Z302⟩,⟨Z1114,(R Z4827 u96 96),Z1114,Z1114⟩,⟨(R u44 Z1826 44),(R (R (R Z5393 u39 39) u103 103) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u60 Z2642 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z497,(R (R Z4089 u39 39) u103 103),Z7721,Z497⟩,⟨Z1328,Z4967,Z1328,Z1328⟩,⟨Z1976,Z5545,Z1976,Z1976⟩,⟨(R (R Z2864 u24 24) u64 64),Z6748,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z7023,(R u65 Z63 65)⟩,⟨Z715,Z4414,Z715,Z715⟩,⟨Z1447,(R Z5142 u96 96),Z1447,Z1447⟩,⟨(R u109 Z2317 109),(R (R Z5739 u96 96) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z192,Z3528,Z7360,Z192⟩,⟨Z993,(R Z4677 u120 120),Z993,Z993⟩,⟨(R (R Z1629 u16 16) u64 64),Z5275,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3813,(R (R Z7483 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1146,Z4866,Z1146,Z1146⟩,⟨Z1850,Z5438,Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z6442,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z524,(R Z4146 u96 96),Z7754,Z524⟩,⟨Z1351,Z4993,Z1351,Z1351⟩,⟨Z2071,(R Z5587 u96 96),Z2071,Z2071⟩,⟨(R u60 Z2959 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z7089,(R u1 Z100 1)⟩,⟨Z776,Z4478,Z776,Z776⟩,⟨(R u93 Z1486 93),Z5178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R (R Z5790 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z260,Z3613,(R (R Z7409 u16 16) u80 80),Z260⟩,⟨(R u88 Z1021 88),Z4742,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1736 u42 42),Z5318,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2551 113),Z6210,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3875,Z7522,(R u88 Z385 88)⟩,⟨Z1200,Z4915,Z1200,Z1200⟩,⟨(R u109 Z1917 109),(R (R Z5465 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2751,Z6534,Z2751,Z2751⟩⟩,⟨⟨Z548,Z4202,(R Z7814 u64 64),Z548⟩,⟨Z1375,(R (R Z5030 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u106 Z2179 106),(R Z5621 u120 120),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3018 63),Z6816,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3150 93) 109),(R Z6862 u64 64),(R u1 Z18 1)⟩,⟨(R u44 Z575 44),(R (R Z4282 u39 39) u103 103),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1408,Z5071,Z1408,Z1408⟩,⟨Z2233,Z5666,Z2233,Z2233⟩⟩,⟨⟨Z152,Z3451,(R (R (R Z7201 u16 16) u64 64) u80 80),Z152⟩,⟨Z908,(R (R Z4559 u39 39) u103 103),Z908,Z908⟩,⟨(R u29 Z1506 29),(R Z5218 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z5956,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z289,Z3665,(R (R Z7444 u16 16) u80 80),Z289⟩,⟨(R u93 Z1076 93),Z4782,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R (R (R Z5365 u39 39) u96 96) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z476,(R Z4034 u120 120),Z7689,Z476⟩,⟨(R u93 Z1292 93),(R (R Z4944 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,(R Z5521 u96 96),Z1960,Z1960⟩,⟨(R u63 Z2802 63),(R Z6672 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨Z35,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6936 u16 16) u80 80),Z35⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4354 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1424,Z5118,Z1424,Z1424⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z5713 u96 96) u120 120),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z178,Z3496,Z7309,Z178⟩,⟨Z962,(R (R Z4626 u39 39) u103 103),Z962,Z962⟩,⟨(R u29 Z1564 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6006,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z317,Z3762,(R (R Z7465 u16 16) u80 80),Z317⟩,⟨(R Z1119 u24 24),Z4833,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1830,Z5410,Z1830,Z1830⟩,⟨(R u60 Z2648 60),Z6378,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4099,(R Z7729 u64 64),(R u106 Z501 106)⟩,⟨Z1335,Z4973,Z1335,Z1335⟩,⟨Z2044,Z5554,Z2044,Z2044⟩,⟨(R u49 Z2902 49),Z6765,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,(R (R Z7068 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z721 u80 80),Z4430,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1462 u96 96) u124 124),Z5151,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z5748 u96 96) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3538,Z7375,(R u1 Z200 1)⟩,⟨Z1003,Z4687,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5281 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6080,Z2522,Z2522⟩⟩,⟨⟨(R Z352 u103 103),Z3826,(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z352 u103 103)⟩,⟨Z1166,(R (R Z4878 u39 39) u103 103),Z1166,Z1166⟩,⟨Z1857,(R (R Z5446 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u113 Z2726 113),Z6500,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z533,(R (R Z4157 u39 39) u103 103),Z7770,Z533⟩,⟨Z1355,(R Z5003 u96 96),Z1355,Z1355⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5599 u96 96),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2979,(R (R Z6791 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,Z7129,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4493,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),Z5185,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z5802,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z264,Z3617,(R (R Z7415 u16 16) u80 80),Z264⟩,⟨Z1025,Z4749,Z1025,Z1025⟩,⟨Z1751,Z5330,Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z6242,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z392,Z3879,Z7553,Z392⟩,⟨(R u88 Z1239 88),Z4921,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1935,Z5475,Z1935,Z1935⟩,⟨Z2768,Z6546,Z2768,Z2768⟩⟩,⟨⟨Z555,Z4216,(R Z7839 u64 64),Z555⟩,⟨Z1383,Z5042,Z1383,Z1383⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R (R Z5628 u39 39) u103 103) u120 120),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6833,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3181 u61 61) u64 64),(R Z6873 u64 64),(R u65 Z22 65)⟩,⟨(R u44 Z585 44),(R Z4298 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1412,Z5089,Z1412,Z1412⟩,⟨(R Z2238 u108 108),(R (R Z5681 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z161,Z3456,(R (R Z7293 u16 16) u80 80),Z161⟩,⟨Z926,Z4582,Z926,Z926⟩,⟨(R u29 Z1510 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,(R (R Z5972 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z293,Z3689,(R (R Z7449 u16 16) u80 80),Z293⟩,⟨(R u93 Z1088 93),(R Z4802 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,Z5376,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z485 u42 42),Z4056,Z7702,(R Z485 u42 42)⟩,⟨Z1309,Z4954,Z1309,Z1309⟩,⟨Z1967,(R Z5532 u96 96),Z1967,Z1967⟩,⟨(R (R Z2836 u103 103) u120 120),Z6696,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R Z6941 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4378 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1428 60),(R Z5123 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2301 45),(R Z5720 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z184,Z3505,Z7318,Z184⟩,⟨Z983,(R (R Z4631 u39 39) u103 103),Z983,Z983⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5259 u96 96),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2509 113),Z6016,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z328,Z3767,(R (R Z7475 u16 16) u80 80),Z328⟩,⟨(R u88 Z1125 88),(R Z4849 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1834,Z5425,Z1834,Z1834⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6398 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4115,Z7735,(R u106 Z505 106)⟩,⟨Z1342,Z4979,Z1342,Z1342⟩,⟨Z2048,(R (R (R Z5562 u39 39) u103 103) u120 120),Z2048,Z2048⟩,⟨(R u113 Z2927 113),Z6773,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,(R (R Z7076 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z747 u16 16),Z4446,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1469 29),Z5159,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,(R (R Z7400 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1010 u24 24),(R Z4696 u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6126,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z360,Z3847,Z7495,Z360⟩,⟨(R u88 Z1175 88),Z4896,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1866 u108 108),Z5452,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2738,Z6512,Z2738,Z2738⟩⟩,⟨⟨Z539,Z4165,Z7783,Z539⟩,⟨Z1359,(R Z5010 u96 96),Z1359,Z1359⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5604 u96 96) u120 120),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2991 106),Z6797,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3392,(R (R Z7173 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4514 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z5200 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5809,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z270,Z3632,(R (R Z7420 u16 16) u80 80),Z270⟩,⟨Z1029,Z4755,Z1029,Z1029⟩,⟨(R u106 Z1756 106),(R Z5341 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2575,Z6286,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3883,(R Z7563 u64 64),Z406⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),Z4927,(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z1940,(R (R Z5483 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2778,Z6580,Z2778,Z2778⟩⟩,⟨⟨Z559,(R (R Z4224 u39 39) u103 103),(R Z7845 u64 64),Z559⟩,⟨Z1391,Z5049,Z1391,Z1391⟩,⟨(R (R u106 Z2188 106) u108 108),Z5641,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u60 Z3054 60),Z6840,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3197,(R Z6880 u64 64),(R u65 Z26 65)⟩,⟨Z605,(R Z4326 u96 96),Z605,Z605⟩,⟨Z1416,Z5096,Z1416,Z1416⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5693,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨Z165,Z3464,(R (R Z7298 u16 16) u80 80),Z165⟩,⟨Z933,(R (R Z4591 u39 39) u103 103),Z933,Z933⟩,⟨(R u93 Z1534 93),Z5233,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5986,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z297,Z3729,(R (R Z7453 u16 16) u80 80),Z297⟩,⟨Z1102,Z4813,Z1102,Z1102⟩,⟨Z1822,Z5385,Z1822,Z1822⟩,⟨Z2626,(R (R Z6341 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z491,Z4072,Z7707,Z491⟩,⟨Z1321,(R (R Z4958 u39 39) u103 103),Z1321,Z1321⟩,⟨Z1972,(R (R Z5538 u96 96) u120 120),Z1972,Z1972⟩,⟨Z2843,Z6734,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z694 u16 16),Z4398,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1432 60),Z5132,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2313 109),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z188,Z3512,Z7347,Z188⟩,⟨Z988,(R (R (R Z4636 u39 39) u103 103) u120 120),Z988,Z988⟩,⟨(R u93 Z1593 93),Z5268,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6024,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z334,Z3793,(R (R Z7479 u16 16) u80 80),Z334⟩,⟨(R u88 Z1135 88),(R Z4857 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z1838 44),Z5433,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6426,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z517,Z4130,Z7742,Z517⟩,⟨Z1346,Z4986,Z1346,Z1346⟩,⟨(R Z2053 u39 39),Z5575,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2942,(R (R Z6782 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,(R (R Z7080 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z771 u80 80),Z4462,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5166 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z5777,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z247,Z3575,(R (R Z7405 u16 16) u80 80),Z247⟩,⟨Z1017,Z4738,Z1017,Z1017⟩,⟨Z1712,(R Z5303 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6148,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3866,Z7516,(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1181 88),Z4907,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1871,(R Z5458 u96 96),Z1871,Z1871⟩,⟨Z2747,Z6524,Z2747,Z2747⟩⟩,⟨⟨Z544,(R Z4174 u120 120),(R Z7793 u64 64),Z544⟩,⟨Z1368,(R (R Z5021 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z5615,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6807,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R (R Z7189 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z896,(R (R (R Z4523 u39 39) u96 96) u103 103),Z896,Z896⟩,⟨(R u93 Z1498 93),Z5208,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,(R (R (R Z5828 u39 39) u103 103) u120 120),Z2382,Z2382⟩⟩,⟨⟨Z281,Z3639,(R (R Z7435 u16 16) u80 80),Z281⟩,⟨(R u88 Z1033 88),Z4769,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1786 u39 39),Z5350,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3923,(R Z7587 u64 64),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z4932,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,(R Z5495 u120 120),Z1947,Z1947⟩,⟨(R Z2782 u120 120),Z6608,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z563,(R Z4238 u120 120),Z563,Z563⟩,⟨Z1395,Z5061,Z1395,Z1395⟩,⟨(R u44 Z2197 44),(R Z5653 u96 96),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z3061 60),Z6846,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 (R u44 Z3072 44) 60),(R Z6855 u64 64),(R u1 Z5 1)⟩,⟨(R u44 Z569 44),(R Z4270 u96 96),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1404,Z5067,Z1404,Z1404⟩,⟨Z2230,(R (R Z5659 u96 96) u120 120),Z2230,Z2230⟩⟩,⟨⟨Z146,Z3424,(R (R Z7198 u16 16) u80 80),Z146⟩,⟨Z905,(R Z4547 u96 96),Z905,Z905⟩,⟨(R u29 Z1503 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),(R Z5858 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z286,Z3647,(R (R Z7441 u16 16) u80 80),Z286⟩,⟨(R u29 Z1050 29),Z4775,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1799,Z5358,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,(R (R Z4020 u39 39) u103 103),(R Z7622 u64 64),Z465⟩,⟨(R u93 Z1281 93),(R Z4941 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1954,(R (R Z5513 u39 39) u103 103),Z1954,Z1954⟩,⟨(R u63 Z2789 63),Z6664,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3209,(R (R Z6932 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z616 u80 80) u108 108),Z4349,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1421,Z5109,Z1421,Z1421⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z5708 u96 96),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨Z175,Z3491,(R (R Z7305 u16 16) u80 80),Z175⟩,⟨Z958,(R Z4606 u120 120),Z958,Z958⟩,⟨(R u29 Z1555 29),Z5241,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),Z5996,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z305,Z3758,(R (R (R Z7460 u16 16) u64 64) u80 80),Z305⟩,⟨(R Z1116 u24 24),Z4828,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1827 44),Z5403,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u60 Z2645 60),Z6350,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4090 u39 39) u103 103),(R Z7722 u64 64),(R u106 Z498 106)⟩,⟨Z1329,(R Z4968 u96 96),Z1329,Z1329⟩,⟨Z2030,Z5549,Z2030,Z2030⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6749 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,(R Z7030 u64 64),(R u65 Z64 65)⟩,⟨(R Z718 u80 80),Z4422,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1453,(R Z5143 u96 96),Z1453,Z1453⟩,⟨(R u109 Z2318 109),(R Z5741 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z193,Z3530,Z7362,Z193⟩,⟨Z997,(R Z4678 u120 120),Z997,Z997⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5277 u39 39) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z6058,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3816,(R (R Z7484 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1148,(R (R Z4868 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1851,(R Z5439 u120 120),Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z6444,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z525,Z4152,(R Z7758 u64 64),Z525⟩,⟨Z1352,(R (R Z4994 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2074,Z5592,Z2074,Z2074⟩,⟨Z2964,(R (R Z6788 u16 16) u80 80),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,Z7101,(R u1 Z101 1)⟩,⟨Z830,(R (R Z4482 u39 39) u103 103),Z830,Z830⟩,⟨(R u93 Z1487 93),(R Z5179 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R (R Z5791 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z261,Z3614,(R (R (R Z7410 u16 16) u64 64) u80 80),Z261⟩,⟨(R u88 Z1022 88),(R (R Z4743 u39 39) u103 103),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1737 u42 42),Z5322,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2552 113),Z6212,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z386,Z3876,Z7525,Z386⟩,⟨(R u88 Z1228 88),Z4916,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1920 u103 103),Z5467,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2752,Z6536,Z2752,Z2752⟩⟩,⟨⟨Z550,Z4206,Z7833,Z550⟩,⟨Z1376,(R (R Z5031 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u106 Z2180 106),Z5623,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3041,(R Z6817 u64 64),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3151 93) 109),Z6869,(R u65 Z19 65)⟩,⟨Z579,Z4290,Z579,Z579⟩,⟨Z1409,Z5078,Z1409,Z1409⟩,⟨Z2235,(R (R Z5672 u39 39) u103 103),Z2235,Z2235⟩⟩,⟨⟨Z158,Z3452,Z7246,Z158⟩,⟨Z920,(R (R Z4560 u39 39) u103 103),Z920,Z920⟩,⟨(R u29 Z1507 29),Z5220,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z5958,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z290,Z3672,(R (R Z7445 u16 16) u80 80),Z290⟩,⟨(R u93 Z1077 93),Z4789,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R Z5368 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z480,Z4050,Z7691,Z480⟩,⟨(R u93 Z1293 93),Z4947,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,(R (R Z5524 u39 39) u103 103),Z1962,Z1962⟩,⟨(R Z2810 u39 39),(R Z6685 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6937 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4361,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,(R (R Z5119 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u44 (R Z2264 u42 42) 44),(R Z5715 u96 96),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩⟩,⟨⟨Z180,Z3498,Z7311,Z180⟩,⟨Z967,(R (R Z4627 u39 39) u103 103),Z967,Z967⟩,⟨(R u29 Z1565 29),Z5252,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z6008,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3763,(R (R Z7466 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R Z1121 u24 24),(R Z4834 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1831,(R Z5413 u120 120),Z1831,Z1831⟩,⟨Z2651,Z6386,Z2651,Z2651⟩⟩,⟨⟨Z502,Z4100,Z7730,Z502⟩,⟨Z1336,Z4974,Z1336,Z1336⟩,⟨Z2045,Z5557,Z2045,Z2045⟩,⟨(R u49 Z2908 49),Z6766,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R (R Z7071 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z722,Z4434,Z722,Z722⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5153 u120 120),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2322 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3540,Z7386,(R u65 Z221 65)⟩,⟨Z1004,Z4688,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5283,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6100 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z353,Z3827,(R (R (R Z7488 u16 16) u64 64) u80 80),Z353⟩,⟨Z1167,(R (R (R Z4879 u39 39) u103 103) u120 120),Z1167,Z1167⟩,⟨Z1860,Z5448,Z1860,Z1860⟩,⟨Z2731,Z6502,Z2731,Z2731⟩⟩,⟨⟨Z534,(R (R Z4158 u39 39) u103 103),Z7774,Z534⟩,⟨Z1356,(R (R (R Z5004 u39 39) u96 96) u103 103),Z1356,Z1356⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z5600 u39 39) u96 96) u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u106 Z2982 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,Z7148,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4495,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1491 93),(R Z5188 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R Z5803 u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z265,Z3618,(R (R Z7417 u16 16) u80 80),Z265⟩,⟨(R u88 Z1026 88),Z4751,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u106 Z1752 106),Z5335,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2556 113),Z6258,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3880,Z7555,(R u88 Z395 88)⟩,⟨(R (R u88 Z1248 88) u96 96),Z4922,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z1936,Z5476,Z1936,Z1936⟩,⟨Z2769,Z6548,Z2769,Z2769⟩⟩,⟨⟨Z556,Z4218,Z7840,Z556⟩,⟨Z1388,(R Z5043 u120 120),Z1388,Z1388⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5630 u39 39) u103 103),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6837,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3182 u61 61) u64 64),Z6874,(R u65 Z23 65)⟩,⟨Z593,Z4306,Z593,Z593⟩,⟨Z1413,(R Z5091 u96 96),Z1413,Z1413⟩,⟨(R Z2239 u108 108),(R (R Z5682 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z162,Z3458,(R (R Z7294 u16 16) u80 80),Z162⟩,⟨Z930,Z4583,Z930,Z930⟩,⟨(R u93 Z1531 93),Z5229,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2475,Z5974,Z2475,Z2475⟩⟩,⟨⟨Z294,Z3690,(R (R Z7450 u16 16) u80 80),Z294⟩,⟨Z1091,Z4803,Z1091,Z1091⟩,⟨Z1819,Z5377,Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z486,Z4062,Z7703,Z486⟩,⟨Z1315,(R Z4955 u96 96),Z1315,Z1315⟩,⟨Z1968,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1968,Z1968⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6716 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z6942 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z671,Z4386,Z671,Z671⟩,⟨(R u60 Z1429 60),Z5125,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2303 45),(R (R Z5721 u96 96) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z185,Z3506,Z7321,Z185⟩,⟨Z984,(R (R Z4632 u39 39) u103 103),Z984,Z984⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2510 113),Z6018,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z329,Z3769,(R (R Z7476 u16 16) u80 80),Z329⟩,⟨(R u88 Z1132 88),(R (R (R Z4851 u39 39) u96 96) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z1835 44),Z5426,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6406,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z506,Z4116,Z7737,Z506⟩,⟨Z1343,(R Z4980 u96 96),Z1343,Z1343⟩,⟨Z2049,(R (R Z5564 u39 39) u103 103),Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R Z6778 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z87,Z3337,(R (R Z7077 u16 16) u80 80),Z87⟩,⟨(R Z748 u16 16),Z4448,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1470 29),Z5160,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3566,(R (R Z7401 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R Z1011 u24 24),Z4734,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5290 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6134,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z366,Z3854,Z7499,Z366⟩,⟨(R u88 Z1178 88),Z4904,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1868 u108 108),(R Z5454 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2742,Z6516,Z2742,Z2742⟩⟩,⟨⟨Z541,Z4166,Z7785,Z541⟩,⟨Z1360,(R (R Z5013 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5606 u96 96),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z2994 u124 124),Z6800,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3393,Z7177,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4518 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1495 93),Z5202,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z275,Z3633,(R (R Z7421 u16 16) u80 80),Z275⟩,⟨Z1030,Z4756,Z1030,Z1030⟩,⟨(R u106 Z1758 106),Z5342,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2576 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,Z7579,(R u1 Z408 1)⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),Z4928,(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,⟨Z1943,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1943,Z1943⟩,⟨Z2779,Z6586,Z2779,Z2779⟩⟩,⟨⟨Z560,Z4230,(R Z7851 u64 64),Z560⟩,⟨Z1392,(R Z5052 u120 120),Z1392,Z1392⟩,⟨Z2189,(R Z5643 u120 120),Z2189,Z2189⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6842,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3198,(R Z6883 u64 64),(R u65 Z27 65)⟩,⟨(R Z612 u80 80),Z4334,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1417 60),Z5097,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2249 44),(R Z5694 u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨Z166,Z3465,(R (R Z7299 u16 16) u80 80),Z166⟩,⟨Z934,(R (R Z4592 u39 39) u103 103),Z934,Z934⟩,⟨(R u93 Z1535 93),(R Z5236 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2485 u80 80),Z5988,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z298,Z3733,(R (R Z7455 u16 16) u80 80),Z298⟩,⟨Z1105,Z4816,Z1105,Z1105⟩,⟨(R u44 Z1823 44),Z5388,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2628,(R (R Z6342 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u106 Z492 106),Z4074,(R Z7711 u64 64),(R u106 Z492 106)⟩,⟨Z1322,Z4960,Z1322,Z1322⟩,⟨Z1973,(R Z5540 u96 96),Z1973,Z1973⟩,⟨Z2846,Z6735,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,Z6948,(R u1 Z44 1)⟩,⟨(R Z695 u16 16),Z4401,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1433 60),Z5133,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2314 109),(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3521,Z7351,Z189⟩,⟨Z989,(R (R Z4642 u39 39) u103 103),Z989,Z989⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5269 u39 39) u103 103),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2514 113),(R Z6026 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z340,Z3794,(R (R Z7480 u16 16) u80 80),Z340⟩,⟨(R u88 Z1136 88),Z4859,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1845,Z5434,Z1845,Z1845⟩,⟨(R (R Z2680 u120 120) u124 124),Z6428,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z518,Z4134,Z7744,Z518⟩,⟨Z1347,(R Z4987 u120 120),Z1347,Z1347⟩,⟨(R Z2055 u39 39),(R Z5577 u120 120),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2946,(R (R Z6783 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z772 u80 80),Z4463,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5167 u39 39) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2332 45),(R Z5779 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z249,Z3589,(R (R Z7406 u16 16) u80 80),Z249⟩,⟨Z1018,Z4739,Z1018,Z1018⟩,⟨(R Z1733 u42 42),Z5305,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2532 49),Z6162,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z380,Z3868,Z7517,Z380⟩,⟨(R u88 Z1182 88),Z4911,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1894 u39 39),(R Z5459 u96 96),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2748,Z6528,Z2748,Z2748⟩⟩,⟨⟨Z545,Z4182,(R Z7796 u64 64),Z545⟩,⟨Z1369,Z5023,Z1369,Z1369⟩,⟨(R u106 Z2170 106),(R (R Z5617 u39 39) u103 103),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6809,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R (R Z7191 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z898,(R (R (R Z4524 u39 39) u96 96) u103 103),Z898,Z898⟩,⟨(R u93 Z1499 93),Z5209,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),(R (R Z5830 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z3641,(R (R Z7436 u16 16) u80 80),Z282⟩,⟨(R u88 Z1034 88),Z4770,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1787 u39 39),(R Z5352 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3959 u120 120),Z7589,(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),Z4937,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1948,Z5497,Z1948,Z1948⟩,⟨(R Z2783 u120 120),Z6620,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z564,Z4246,Z564,Z564⟩,⟨Z1396,(R Z5062 u96 96),Z1396,Z1396⟩,⟨(R u44 Z2198 44),(R Z5654 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6847 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R u60 Z3074 60) u64 64),Z6857,(R u1 Z11 1)⟩,⟨Z573,Z4273,Z573,Z573⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨Z2231,(R Z5661 u96 96),Z2231,Z2231⟩⟩,⟨⟨Z147,Z3427,(R (R Z7199 u16 16) u80 80),Z147⟩,⟨Z906,(R (R Z4557 u39 39) u103 103),Z906,Z906⟩,⟨(R u29 Z1504 29),Z5216,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5864 u120 120),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z287,Z3649,(R (R Z7442 u16 16) u80 80),Z287⟩,⟨Z1065,(R (R Z4776 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1800,(R Z5363 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z4030,(R Z7626 u64 64),Z471⟩,⟨(R u93 Z1286 93),Z4942,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,Z5515,Z1956,Z1956⟩,⟨(R u63 Z2792 63),Z6668,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3228 63),(R (R Z6933 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4350,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u60 Z1422 60),Z5110,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u44 Z2260 44),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨Z176,Z3493,(R (R (R Z7306 u16 16) u64 64) u80 80),Z176⟩,⟨Z959,Z4615,Z959,Z959⟩,⟨(R u29 Z1556 29),Z5242,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z5998,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z308,Z3759,(R (R Z7462 u16 16) u80 80),Z308⟩,⟨(R Z1117 u24 24),Z4829,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1828,(R Z5404 u120 120),Z1828,Z1828⟩,⟨(R u60 Z2646 60),Z6358,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z499,(R (R Z4091 u39 39) u103 103),(R Z7726 u64 64),Z499⟩,⟨Z1330,Z4970,Z1330,Z1330⟩,⟨Z2041,(R (R Z5551 u39 39) u103 103),Z2041,Z2041⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6763 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3323,(R (R Z7053 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z719 u80 80),(R Z4426 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1460 u96 96),(R Z5146 u96 96),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2319 109),(R (R Z5743 u96 96) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z194,Z3531,Z7364,Z194⟩,⟨Z998,Z4685,Z998,Z998⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5279,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6070,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3821,(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z350 u103 103)⟩,⟨Z1160,Z4874,Z1160,Z1160⟩,⟨Z1854,Z5441,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z6446 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z530,Z4154,Z7764,Z530⟩,⟨Z1353,Z4997,Z1353,Z1353⟩,⟨(R (R Z2077 u103 103) u120 120),Z5593,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2971 u42 42),(R (R Z6789 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,Z7120,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4483 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1488 93),Z5181,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z262,Z3615,(R (R Z7412 u16 16) u80 80),Z262⟩,⟨Z1023,Z4745,Z1023,Z1023⟩,⟨(R u106 Z1749 106),(R Z5323 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2553 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3877,Z7529,(R u88 Z389 88)⟩,⟨(R u88 Z1230 88),(R Z4917 u120 120),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨Z2754,Z6538,Z2754,Z2754⟩⟩,⟨⟨Z551,Z4208,(R Z7836 u64 64),Z551⟩,⟨Z1380,(R (R (R Z5032 u39 39) u103 103) u120 120),Z1380,Z1380⟩,⟨(R u106 Z2182 106),(R (R Z5626 u39 39) u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3045,Z6829,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,Z6870,(R u65 Z20 65)⟩,⟨(R u44 Z580 44),Z4293,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1410,(R (R Z5080 u39 39) u103 103),Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z5674,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z159,Z3454,(R Z7247 u64 64),Z159⟩,⟨Z921,Z4568,Z921,Z921⟩,⟨(R u29 Z1508 29),(R Z5224 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z5966,Z2435,Z2435⟩⟩,⟨⟨Z291,Z3675,(R (R Z7447 u16 16) u80 80),Z291⟩,⟨(R u93 Z1082 93),(R (R Z4791 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,(R (R Z5369 u96 96) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z482 u42 42),Z4052,(R Z7696 u64 64),(R Z482 u42 42)⟩,⟨Z1304,Z4952,Z1304,Z1304⟩,⟨Z1963,Z5526,Z1963,Z1963⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6690,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6938 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4362,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1426 60),Z5121,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z182,Z3500,Z7314,Z182⟩,⟨Z979,(R (R Z4628 u39 39) u103 103),Z979,Z979⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5253,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2507 113),Z6012,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3764,(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z323 u39 39)⟩,⟨(R u88 Z1122 88),Z4836,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u44 Z1832 44),Z5421,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2664,Z6390,Z2664,Z2664⟩⟩,⟨⟨(R u106 Z503 106),(R Z4106 u120 120),(R Z7732 u64 64),(R u106 Z503 106)⟩,⟨Z1337,(R Z4975 u120 120),Z1337,Z1337⟩,⟨Z2046,(R (R Z5560 u39 39) u103 103),Z2046,Z2046⟩,⟨(R u49 Z2913 49),Z6768,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3331,(R (R Z7073 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z724,(R (R Z4439 u39 39) u103 103),Z724,Z724⟩,⟨(R (R Z1465 u96 96) u124 124),Z5155,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2323 109),Z5755,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3555,(R Z7391 u64 64),(R u65 Z226 65)⟩,⟨Z1005,(R Z4693 u120 120),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5286 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6106,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,Z3829,Z7490,Z354⟩,⟨(R Z1170 u24 24),(R (R Z4881 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1863,Z5449,Z1863,Z1863⟩,⟨Z2734,Z6504,Z2734,Z2734⟩⟩,⟨⟨Z536,(R (R Z4159 u39 39) u103 103),(R Z7775 u64 64),Z536⟩,⟨Z1357,(R Z5007 u96 96),Z1357,Z1357⟩,⟨(R Z2082 u120 120),(R Z5602 u96 96),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u106 Z2989 106),Z6793,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,Z7159,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4496,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1492 93),Z5198,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5805,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z267,Z3619,(R (R Z7418 u16 16) u80 80),Z267⟩,⟨(R u88 Z1027 88),Z4752,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u106 Z1753 106),Z5338,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2557 113),Z6260,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3881,(R Z7556 u64 64),(R u88 Z398 88)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z4923,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z1937,Z5479,Z1937,Z1937⟩,⟨Z2770,Z6572,Z2770,Z2770⟩⟩,⟨⟨Z557,(R (R Z4222 u39 39) u103 103),(R Z7841 u64 64),Z557⟩,⟨Z1389,Z5045,Z1389,Z1389⟩,⟨(R (R u106 Z2186 106) u108 108),Z5638,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3049 u124 124),(R Z6838 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3183 u61 61),(R Z6877 u64 64),(R u65 Z24 65)⟩,⟨Z594,Z4314,Z594,Z594⟩,⟨Z1414,Z5093,Z1414,Z1414⟩,⟨(R Z2240 u108 108),(R (R (R Z5683 u39 39) u103 103) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z163,Z3460,(R (R Z7296 u16 16) u80 80),Z163⟩,⟨Z931,Z4584,Z931,Z931⟩,⟨(R u93 Z1532 93),Z5230,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u108 108),Z5978,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z295,Z3691,(R (R Z7451 u16 16) u80 80),Z295⟩,⟨Z1095,(R (R Z4805 u39 39) u103 103),Z1095,Z1095⟩,⟨(R u44 Z1820 44),(R Z5378 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2616 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,Z4066,(R Z7704 u64 64),Z488⟩,⟨Z1316,Z4956,Z1316,Z1316⟩,⟨Z1969,(R Z5536 u96 96),Z1969,Z1969⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6725,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R Z6943 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z692 u16 16),(R (R Z4390 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1430,(R Z5127 u96 96),Z1430,Z1430⟩,⟨(R u45 Z2305 45),(R Z5723 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z186,Z3508,Z7326,Z186⟩,⟨Z985,(R (R (R Z4634 u39 39) u103 103) u120 120),Z985,Z985⟩,⟨(R u93 Z1590 93),(R Z5262 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6020,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,Z3773,(R (R Z7477 u16 16) u80 80),Z331⟩,⟨(R u88 Z1133 88),(R Z4854 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z1836 44),Z5429,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2677 u120 120),Z6408,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z512,Z4122,Z7739,Z512⟩,⟨Z1344,Z4981,Z1344,Z1344⟩,⟨Z2050,Z5572,Z2050,Z2050⟩,⟨(R u113 Z2933 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z88,Z3339,(R (R Z7078 u16 16) u80 80),Z88⟩,⟨Z767,Z4450,Z767,Z767⟩,⟨(R u29 Z1473 29),(R Z5161 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,(R (R Z7402 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R Z1014 u24 24),Z4735,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5299 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6138,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3860,(R Z7500 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1179 88),Z4905,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1869 u108 108),(R Z5455 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2743,Z6518,Z2743,Z2743⟩⟩,⟨⟨Z542,Z4168,(R Z7786 u64 64),Z542⟩,⟨Z1362,Z5015,Z1362,Z1362⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5609 u39 39) u103 103),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2999,Z6804,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,(R Z7187 u64 64),(R u65 Z126 65)⟩,⟨Z883,(R (R (R Z4521 u39 39) u96 96) u103 103),Z883,Z883⟩,⟨(R u93 Z1496 93),Z5203,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z276,Z3635,(R (R (R Z7422 u16 16) u64 64) u80 80),Z276⟩,⟨Z1031,(R (R Z4760 u39 39) u103 103),Z1031,Z1031⟩,⟨Z1761,Z5347,Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,Z7582,(R u65 Z434 65)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R Z4929 u39 39) u103 103),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z1945,(R (R Z5486 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2780,Z6594,Z2780,Z2780⟩⟩,⟨⟨Z561,Z4232,(R Z7852 u64 64),Z561⟩,⟨Z1393,Z5057,Z1393,Z1393⟩,⟨(R u44 Z2191 44),Z5645,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u60 Z3056 60),Z6843,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3205,(R (R Z6886 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z4338 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1418,(R Z5098 u120 120),Z1418,Z1418⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5696,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨Z167,Z3467,(R (R Z7301 u16 16) u80 80),Z167⟩,⟨Z936,Z4598,Z936,Z936⟩,⟨(R u93 Z1536 93),Z5237,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z5990,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z299,Z3735,(R (R Z7456 u16 16) u80 80),Z299⟩,⟨Z1112,(R (R Z4818 u39 39) u103 103),Z1112,Z1112⟩,⟨Z1824,(R (R Z5391 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u60 Z2637 60),(R (R Z6344 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4080 u96 96),Z7718,(R u106 Z495 106)⟩,⟨Z1323,Z4961,Z1323,Z1323⟩,⟨Z1974,Z5542,Z1974,Z1974⟩,⟨Z2852,Z6739,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z6953,(R u1 Z45 1)⟩,⟨Z696,Z4402,Z696,Z696⟩,⟨Z1441,Z5136,Z1441,Z1441⟩,⟨(R u109 Z2315 109),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z190,Z3524,(R Z7352 u64 64),Z190⟩,⟨Z991,(R (R Z4643 u39 39) u103 103),Z991,Z991⟩,⟨(R (R Z1627 u16 16) u24 24),Z5271,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),Z6030,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z343,Z3800,(R (R Z7481 u16 16) u80 80),Z343⟩,⟨(R u88 Z1137 88),(R (R Z4860 u39 39) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1847,(R (R Z5435 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,Z4138,Z7745,Z519⟩,⟨Z1348,Z4989,Z1348,Z1348⟩,⟨Z2067,Z5579,Z2067,Z2067⟩,⟨(R u60 Z2947 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,Z7082,(R u1 Z92 1)⟩,⟨(R Z773 u80 80),(R Z4469 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z5781,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z255,Z3591,(R (R Z7407 u16 16) u80 80),Z255⟩,⟨Z1019,(R Z4740 u96 96),Z1019,Z1019⟩,⟨(R Z1734 u42 42),(R Z5308 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2549 113),Z6190,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3873,Z7520,(R u88 Z382 88)⟩,⟨(R u88 Z1183 88),Z4912,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z1905 109),(R (R Z5460 u96 96) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,(R Z6530 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z546,Z4194,(R Z7807 u64 64),Z546⟩,⟨Z1370,Z5024,Z1370,Z1370⟩,⟨(R u106 Z2171 106),Z5619,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6810,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R (R Z7192 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z900,(R Z4529 u96 96),Z900,Z900⟩,⟨Z1500,(R Z5211 u96 96),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z283,Z3642,(R (R Z7438 u16 16) u80 80),Z283⟩,⟨Z1039,Z4771,Z1039,Z1039⟩,⟨(R Z1788 u39 39),Z5353,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3974,Z7599,(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),Z4938,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1950,(R Z5499 u120 120),Z1950,Z1950⟩,⟨(R Z2784 u120 120),Z6624,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z565,Z4247,Z565,Z565⟩,⟨Z1400,Z5063,Z1400,Z1400⟩,⟨(R u44 Z2199 44),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6848,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3141 93) 109),Z6859,(R u1 Z12 1)⟩,⟨(R u44 Z574 44),Z4274,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1407,(R Z5069 u120 120),Z1407,Z1407⟩,⟨Z2232,(R (R Z5664 u39 39) u103 103),Z2232,Z2232⟩⟩,⟨⟨Z148,Z3428,(R (R Z7200 u16 16) u80 80),Z148⟩,⟨Z907,(R (R Z4558 u39 39) u103 103),Z907,Z907⟩,⟨(R u29 Z1505 29),Z5217,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z5954,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z288,Z3651,(R (R (R Z7443 u16 16) u64 64) u80 80),Z288⟩,⟨(R u93 Z1070 93),Z4779,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R Z5364 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z473,Z4032,Z7628,Z473⟩,⟨(R u93 Z1287 93),Z4943,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,Z5516,Z1957,Z1957⟩,⟨(R u63 Z2796 63),(R Z6670 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6935 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4353 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1423 60),(R Z5116 u96 96),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z5711 u96 96),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z177,Z3495,Z7307,Z177⟩,⟨Z960,(R (R Z4625 u39 39) u103 103),Z960,Z960⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5243 u120 120),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2497 49),Z6000,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z314,Z3761,(R (R Z7464 u16 16) u80 80),Z314⟩,⟨(R Z1118 u24 24),(R (R Z4830 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1829 44),(R Z5408 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2647,Z6362,Z2647,Z2647⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4092 u39 39) u103 103),Z7728,(R u106 Z500 106)⟩,⟨Z1333,(R (R Z4971 u39 39) u103 103),Z1333,Z1333⟩,⟨Z2042,Z5553,Z2042,Z2042⟩,⟨(R u49 Z2895 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z7060,(R u65 Z66 65)⟩,⟨(R Z720 u80 80),(R Z4428 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5149 u39 39) u103 103),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2320 109),(R Z5745 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,(R Z7369 u64 64),(R u1 Z195 1)⟩,⟨Z999,Z4686,Z999,Z999⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5280,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z6078,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3823,(R (R Z7486 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1161,(R (R Z4877 u39 39) u103 103),Z1161,Z1161⟩,⟨Z1856,(R Z5443 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z6494,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z4156,(R Z7765 u64 64),Z531⟩,⟨Z1354,(R Z5002 u96 96),Z1354,Z1354⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5598 u96 96),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u106 Z2978 106),(R (R Z6790 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,(R Z7127 u64 64),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4490,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5183 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z263,Z3616,(R (R Z7414 u16 16) u80 80),Z263⟩,⟨Z1024,(R Z4747 u120 120),Z1024,Z1024⟩,⟨Z1750,Z5325,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z6237,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3878,Z7533,(R u88 Z391 88)⟩,⟨(R u88 Z1233 88),Z4919,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1925,(R (R Z5473 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2757,Z6540,Z2757,Z2757⟩⟩,⟨⟨Z554,(R Z4210 u96 96),Z7838,Z554⟩,⟨Z1382,(R (R Z5034 u39 39) u103 103),Z1382,Z1382⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5627 u39 39) u103 103),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6831,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3180 u61 61) u64 64),Z6872,(R u65 Z21 65)⟩,⟨(R u44 Z581 44),Z4296,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1411,Z5083,Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z5675,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z160,Z3455,(R Z7286 u64 64),Z160⟩,⟨Z923,(R Z4574 u120 120),Z923,Z923⟩,⟨(R u29 Z1509 29),Z5225,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5970 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z292,Z3677,(R (R Z7448 u16 16) u80 80),Z292⟩,⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z5374 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z6333 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4054,Z7699,(R Z483 u42 42)⟩,⟨Z1307,Z4953,Z1307,Z1307⟩,⟨Z1966,Z5527,Z1966,Z1966⟩,⟨(R (R Z2835 u120 120) u127 127),Z6694,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6940 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4370,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1427,Z5122,Z1427,Z1427⟩,⟨(R u45 Z2299 45),(R Z5719 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z183,Z3501,Z7316,Z183⟩,⟨Z980,(R (R Z4630 u39 39) u103 103),Z980,Z980⟩,⟨(R u29 Z1567 29),Z5256,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6014,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3765,(R (R Z7474 u16 16) u80 80),(R Z326 u39 39)⟩,⟨(R u88 Z1124 88),(R (R Z4841 u39 39) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z1833 44),(R (R Z5423 u39 39) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2670,Z6394,Z2670,Z2670⟩⟩,⟨⟨(R u106 Z504 106),Z4114,Z7733,(R u106 Z504 106)⟩,⟨Z1341,Z4977,Z1341,Z1341⟩,⟨Z2047,(R (R Z5561 u39 39) u103 103),Z2047,Z2047⟩,⟨(R u113 Z2921 113),Z6769,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,(R (R Z7074 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z746 u16 16),Z4445,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3559,(R (R Z7398 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1009,(R Z4695 u120 120),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5287 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z3830,Z7492,Z357⟩,⟨(R Z1172 u24 24),(R Z4894 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1865 u108 108),(R Z5450 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2736,Z6510,Z2736,Z2736⟩⟩,⟨⟨Z537,(R (R Z4160 u39 39) u103 103),Z7782,Z537⟩,⟨Z1358,(R (R Z5008 u96 96) u120 120),Z1358,Z1358⟩,⟨Z2083,(R Z5603 u96 96),Z2083,Z2083⟩,⟨Z2990,Z6795,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3388,(R Z7169 u64 64),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4506,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),Z5199,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5807 u120 120),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z269,Z3620,(R (R Z7419 u16 16) u80 80),Z269⟩,⟨(R u88 Z1028 88),Z4754,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u106 Z1755 106),Z5340,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2558 113),Z6278,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3882,(R Z7560 u64 64),(R Z401 u80 80)⟩,⟨(R (R u88 Z1250 88) u120 120),Z4924,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z1938,(R (R Z5482 u39 39) u103 103),Z1938,Z1938⟩,⟨Z2777,Z6578,Z2777,Z2777⟩⟩,⟨⟨Z558,(R (R Z4223 u39 39) u103 103),(R Z7842 u64 64),Z558⟩,⟨Z1390,(R Z5047 u120 120),Z1390,Z1390⟩,⟨(R u106 Z2187 106),(R Z5639 u120 120),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6839,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3195,Z6879,(R u65 Z25 65)⟩,⟨Z599,Z4318,Z599,Z599⟩,⟨Z1415,(R (R Z5094 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u44 Z2247 44),(R (R Z5685 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z164,Z3462,(R (R Z7297 u16 16) u80 80),Z164⟩,⟨Z932,(R (R Z4589 u39 39) u103 103),Z932,Z932⟩,⟨(R u93 Z1533 93),(R Z5231 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5980,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z296,Z3726,(R (R (R Z7452 u16 16) u64 64) u80 80),Z296⟩,⟨Z1101,Z4808,Z1101,Z1101⟩,⟨Z1821,(R (R Z5382 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4070,Z7706,(R u106 Z489 106)⟩,⟨Z1317,Z4957,Z1317,Z1317⟩,⟨Z1971,(R Z5537 u96 96),Z1971,Z1971⟩,⟨Z2841,(R (R Z6733 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z6944 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z693 u16 16),(R (R Z4391 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1431 60),(R (R Z5130 u39 39) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z5726 u39 39) u96 96) u103 103),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z187,Z3510,Z7344,Z187⟩,⟨Z986,(R (R (R Z4635 u39 39) u103 103) u120 120),Z986,Z986⟩,⟨(R u93 Z1591 93),(R Z5263 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6022,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z332,Z3774,(R (R (R Z7478 u16 16) u64 64) u80 80),Z332⟩,⟨(R u88 Z1134 88),(R (R Z4855 u96 96) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1837,(R Z5432 u96 96),Z1837,Z1837⟩,⟨(R Z2678 u124 124),Z6416,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z513,Z4124,(R Z7740 u64 64),Z513⟩,⟨Z1345,(R (R Z4983 u39 39) u103 103),Z1345,Z1345⟩,⟨(R Z2052 u39 39),(R Z5573 u120 120),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2934 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3341,(R (R Z7079 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z768,(R Z4454 u120 120),Z768,Z768⟩,⟨(R u29 Z1474 29),Z5163,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z5775 u120 120),Z2329,Z2329⟩⟩,⟨⟨Z244,Z3574,(R (R Z7403 u16 16) u80 80),Z244⟩,⟨(R Z1015 u24 24),Z4737,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5301,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6146,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3861,Z7513,(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1180 88),Z4906,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1870 u108 108),(R (R (R Z5456 u39 39) u96 96) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2746,Z6520,Z2746,Z2746⟩⟩,⟨⟨Z543,Z4170,Z7792,Z543⟩,⟨Z1365,(R Z5017 u120 120),Z1365,Z1365⟩,⟨(R u109 Z2121 109),Z5611,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6805 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,(R (R Z7188 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z894,(R (R (R Z4522 u39 39) u96 96) u103 103),Z894,Z894⟩,⟨(R u93 Z1497 93),(R Z5204 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z277,Z3637,(R (R Z7434 u16 16) u80 80),Z277⟩,⟨(R u88 Z1032 88),Z4766,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1765,(R Z5348 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7586,(R u65 Z440 65)⟩,⟨Z1254,Z4931,Z1254,Z1254⟩,⟨Z1946,Z5494,Z1946,Z1946⟩,⟨(R Z2781 u120 120),Z6606,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z562,Z4234,Z562,Z562⟩,⟨Z1394,Z5058,Z1394,Z1394⟩,⟨(R u44 Z2194 44),(R Z5648 u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6844,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3207,(R (R Z6902 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4340 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1419,Z5100,Z1419,Z1419⟩,⟨(R u44 Z2251 44),(R Z5698 u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨Z172,Z3488,(R (R Z7302 u16 16) u80 80),Z172⟩,⟨Z941,Z4602,Z941,Z941⟩,⟨Z1553,Z5238,Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),Z5992,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3741,(R (R Z7457 u16 16) u80 80),Z300⟩,⟨Z1113,Z4824,Z1113,Z1113⟩,⟨Z1825,(R (R Z5392 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u60 Z2639 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z496,Z4086,Z7720,Z496⟩,⟨Z1327,Z4964,Z1327,Z1327⟩,⟨Z1975,(R (R Z5543 u39 39) u103 103),Z1975,Z1975⟩,⟨(R (R Z2862 u24 24) u64 64),Z6742,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R Z6991 u64 64),(R u65 Z62 65)⟩,⟨Z714,(R Z4406 u120 120),Z714,Z714⟩,⟨Z1442,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1442,Z1442⟩,⟨(R u109 Z2316 109),(R Z5738 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z191,Z3527,Z7353,Z191⟩,⟨Z992,(R (R Z4644 u39 39) u103 103),Z992,Z992⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5273 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z347,Z3810,(R (R (R Z7482 u16 16) u64 64) u80 80),Z347⟩,⟨Z1140,Z4863,Z1140,Z1140⟩,⟨Z1848,Z5437,Z1848,Z1848⟩,⟨(R u49 Z2688 49),Z6438,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z522,Z4142,(R Z7747 u64 64),Z522⟩,⟨Z1349,(R Z4991 u96 96),Z1349,Z1349⟩,⟨Z2069,(R Z5582 u120 120),Z2069,Z2069⟩,⟨Z2953,(R (R Z6785 u16 16) u80 80),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z7084,(R u1 Z99 1)⟩,⟨(R Z774 u80 80),(R Z4470 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z5784 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z259,Z3596,(R (R Z7408 u16 16) u80 80),Z259⟩,⟨(R u88 Z1020 88),Z4741,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1735,Z5317,Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6192,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z383,Z3874,(R Z7521 u64 64),Z383⟩,⟨(R u88 Z1184 88),(R (R Z4913 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1906 109),(R Z5462 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,(R Z6532 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z547,Z4198,(R Z7811 u64 64),Z547⟩,⟨Z1374,Z5027,Z1374,Z1374⟩,⟨(R u106 Z2172 106),Z5620,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3009 60),Z6812,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z139,Z3417,(R (R Z7193 u16 16) u80 80),Z139⟩,⟨Z901,(R (R Z4538 u96 96) u120 120),Z901,Z901⟩,⟨(R u29 Z1501 29),Z5212,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z5853 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z284,Z3644,(R (R Z7439 u16 16) u80 80),Z284⟩,⟨Z1042,(R Z4773 u96 96),Z1042,Z1042⟩,⟨Z1789,(R (R Z5355 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z455,(R (R Z4018 u39 39) u103 103),Z7606,Z455⟩,⟨(R u29 Z1273 29),Z4939,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨(R Z2786 u120 120),Z6658,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z567,Z4254,Z567,Z567⟩,⟨Z1401,Z5064,Z1401,Z1401⟩,⟨Z2209,(R Z5657 u96 96),Z2209,Z2209⟩,⟨(R u60 Z3067 60),Z6850,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36952 ok36952)
