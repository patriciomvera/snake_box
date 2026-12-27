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
private def s25374 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955561054232) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 9371954888128416448552) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821732469624815622) (lf 1130531063778312272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 9076861034940148318264) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 900812294652477572) (lf 954862087988478004) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 8781505959233624260750) (lf 9371864819434403758126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 792724803814735892) (lf 1712209) (lf 1712209)) (lf 17114783975)) (node (node (lf 83418980840614172431630340) (lf 6715398552731947221016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 112163608428616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549285556453179416) (lf 1107986671322202144) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3162391)) (node (node (lf 120958896808076) (lf 95667980976156) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564735) (lf 11812167712) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 140749300875302) (lf 942187) (lf 942187)) (lf 3391821))) (node (node (node (lf 1597579) (lf 10201096216) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 100067101294636) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 1130538762775740532) (lf 7047028805) (lf 7047028805)) (node (lf 1067481769849749676) (lf 9076861041537218084932) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049483) (lf 918844288233209928) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 9371810779537410097204) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 8707754996888236507156) (lf 5839167571) (lf 5839167571)) (lf 16443580601)) (node (node (lf 6641530511650192507012) (lf 9371756720948718764056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 123159530176596) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1044949469739221024) (lf 2056415) (lf 2056415)) (lf 3227943)) (node (node (lf 1351843) (lf 7896071240443822080028) (lf 1351843) (lf 1351843)) (node (lf 2089151) (lf 140754334023716) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 1098979475960266808) (lf 1876069) (lf 1876069)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059428) (lf 9371900847131911159852) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1053954476615417994) (lf 1044931879969292300) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976937) (lf 1153051260938453072) (lf 7449976937) (lf 7449976937))) (node (node (lf 11745222795) (lf 14228414548) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460757) (lf 8265006136212335362102) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364932) (lf 1153022669743390742) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 115457101795695841518534718)) (node (node (lf 14429659287) (lf 7896125281440327368728) (lf 14429659287) (lf 14429659287)) (node (lf 516147) (lf 1130493675953225742) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 828759099465728036) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 8412526040113757855906) (lf 6641602578033813061672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 138002669371472) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 1107994371796418630) (lf 15906676933) (lf 15906676933)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 810742501865848876) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 100067235512366) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 882802293517877262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13724904574675183108148)) (node (node (lf 114361021612172) (lf 7084252369413516525592) (lf 114361021612172) (lf 114361021612172)) (node (lf 93696104703966975552176150) (lf 7896107289032050409536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917328870719638) (lf 1071947978161569824) (lf 999917328870719638) (lf 999917328870719638)) (lf 3285391)) (node (node (lf 3825475609) (lf 9371702679952213475356) (lf 3825475609) (lf 3825475609)) (node (lf 2056363) (lf 1130531059751780372) (lf 2056363) (lf 2056363)) (node (lf 6510338081) (lf 1153030367264423972) (lf 6510338081) (lf 6510338081)) (lf 3506497)) (node (node (lf 100616656707719) (lf 7896026211044618059816) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 140754334187576) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1108016362028974190) (lf 15638257863) (lf 15638257863)) (lf 3342711)))) (node (node (node (node (lf 155659) (lf 878307490654584856) (lf 155659) (lf 155659)) (node (lf 128104984289447) (lf 7895990184446622285868) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035937878814244998) (lf 1130537660848177232) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 7674737355146901635140) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 13087703092) (lf 11476787339) (lf 11476787339)) (node (lf 106114751783081) (lf 117659421818926) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510223433) (lf 891809493175287828) (lf 6510223433) (lf 6510223433)) (lf 16577781943)) (node (node (lf 99516339626131) (lf 7822203197156533583896) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 117661166649416) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 1044942872669356064) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 14899724438) (lf 7822230220953321111580) (lf 14899724438) (lf 14899724438)) (node (lf 4228309039) (lf 138005219033120) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1153029267886997542) (lf 1990885) (lf 1990885)) (lf 3408207))) (node (node (node (lf 1409392645) (lf 1144021517937393688) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 7896071249239915102252) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 96766418747404) (lf 128107132035271) (lf 128107132035271)) (node (lf 1040495) (lf 8707800060372300988486) (lf 1040495) (lf 1040495))) (node (node (lf 11611119757) (lf 13423108168) (lf 11611119757) (lf 11611119757)) (node (lf 16308953267) (lf 7822338320538517733428) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 8707908119275567382548) (lf 1744981) (lf 1744981)) (lf 135256306679992)) (node (node (lf 7822230220957683957892) (lf 8264961083723387158552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 139653010145376) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967398977738) (lf 1071984262045827104) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3424553)) (node (node (lf 29140078370853) (lf 109961632350236) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568160) (lf 1130512369261789222) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 936856486444400708) (lf 7047258149) (lf 7047258149)) (lf 3408225))) (node (node (node (lf 1105927) (lf 864783498371137576) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 123156845821996) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 7674674273965792755724) (lf 59928820162573) (lf 59928820162573)) (node (lf 202317522370664) (lf 9076861061328427384936) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 11745222795) (lf 14362001475) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 7896107283534492270646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 1153030366324899862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445881521099734106334)) (node (node (lf 12282159239) (lf 8265105198911463276568) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 1130512367651176462) (lf 417835) (lf 417835)) (node (lf 794719) (lf 1044931881579905060) (lf 794719) (lf 794719)) (lf 3178809)) (node (node (lf 1368103) (lf 7822194198753371848744) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 130853695873134) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369543845) (lf 1071971072335528016) (lf 15369543845) (lf 15369543845)) (lf 3375473))) (node (node (node (lf 13356032135) (lf 1008900885470511148) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842320922066958) (lf 7822284274044454305838) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898083468) (lf 1153022669206519822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547829)) (node (node (lf 5570224147) (lf 85772107743256) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 7896125303430559924288) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510272597) (lf 107763951239200) (lf 6510272597) (lf 6510272597)) (lf 3482023)) (node (node (lf 12416393367) (lf 7527046286976412385308) (lf 12416393367) (lf 12416393367)) (node (lf 4362575917) (lf 140747421474836) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600452128) (lf 9002947946860493013028) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3195205)) (node (node (lf 6715398561535624495238) (lf 7896071247040891846696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 1130533261996294212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 7305793459875714990136) (lf 16040911015) (lf 16040911015)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 918817891968114712) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 7822230229749414133804) (lf 11879653541) (lf 11879653541)) (node (lf 44535120453701) (lf 1130534363923857512) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 1153030369411907652) (lf 7315742765) (lf 7315742765))) (node (node (lf 42333143932939) (lf 13087719478) (lf 42333143932939) (lf 42333143932939)) (node (lf 12953460909) (lf 139649654702126) (lf 12953460909) (lf 12953460909)) (node (lf 6510223437) (lf 1071953478270435348) (lf 6510223437) (lf 6510223437)) (lf 17249001717)) (node (node (lf 99516339658901) (lf 9371729699350954491928) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542185) (lf 7896161338824648720460) (lf 35737953542185) (lf 35737953542185)) (node (lf 614427) (lf 1107993268392067104) (lf 614427) (lf 614427)) (lf 3277089)) (node (node (lf 53328528777241) (lf 7379517370382741323804) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 1130512369127571492) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 9076861025044543668262) (lf 1990887) (lf 1990887)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 864780749122306076) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 7822320301741961707564) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 1062926485121400844) (lf 14027399365) (lf 14027399365)) (node (lf 140203773485231) (lf 9076861042636729712710) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479093893) (lf 963882476215304259) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704818709) (lf 891795194289324054) (lf 5704818709) (lf 5704818709)) (lf 1007723)) (node (node (lf 10256777027746147745798) (lf 7822284261949826400280) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 1130512367516958732) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 140753326932000) (lf 6510321693) (lf 6510321693)) (lf 3457325)) (node (node (lf 88255274378863047984037892) (lf 112160655638556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669792) (lf 1130537658029604902) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564549) (lf 1098986073030033476) (lf 7852564549) (lf 7852564549)) (lf 3539297))) (node (node (node (lf 2617434119) (lf 918841537642201128) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 7896017207143898185774) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 8781713105571002810380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986896947) (lf 1153055660864077932) (lf 7986896947) (lf 7986896947))) (node (node (lf 14026924173) (lf 15033172035) (lf 14026924173) (lf 14026924173)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 7986667591) (lf 9076861016248450646038) (lf 7986667591) (lf 7986667591)) (lf 17249067233)) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1130534357884059662) (lf 1548467) (lf 1548467)) (node (lf 1040479) (lf 1107982276363206692) (lf 1040479) (lf 1040479)) (lf 3391803)) (node (node (lf 30239724199943) (lf 8264925063722461151272) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 17181925552) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1062977067220303976) (lf 7047274535) (lf 7047274535)) (lf 3195253))) (node (node (node (lf 1384581) (lf 819750800632234030) (lf 1384581) (lf 1384581)) (node (lf 131403519221927) (lf 9371810776238875213870) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449698375) (lf 1153051256509267982) (lf 7449698375) (lf 7449698375)) (lf 69826975260727)) (node (node (lf 945853788350218387) (lf 92369177608216) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272537) (lf 129754184122400) (lf 6510272537) (lf 6510272537)) (lf 3260685)) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094009373) (lf 1130504671606538262) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 1153051257985663012) (lf 123709958095056) (lf 123709958095056)) (lf 3342661)) (node (node (lf 8486322024707295297670) (lf 7822320299542938452008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 1130517868967493702) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 8781541992974418231352) (lf 1908841) (lf 1908841)) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 963853888912908312) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 7084369473998944649260) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874311) (lf 1130537662727225452) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307833233612) (lf 1153035866970128452) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9887797121270128132100) (lf 12885450816) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 7822284277342989189172) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 1153022669609173012) (lf 15101206733) (lf 15101206733)) (lf 17249001657)) (node (node (lf 99516339626117) (lf 7822230218754297856024) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511025036863824265240) (lf 123158993305676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 1071965570347876384) (lf 1810635) (lf 1810635)) (lf 3309861)) (node (node (lf 303139) (lf 9371765730346996776988) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 1130533259848810532) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 936849889374634040) (lf 1925315) (lf 1925315)) (lf 3342681))) (node (node (node (lf 1351813) (lf 1008895937198424092) (lf 1351813) (lf 1351813)) (node (lf 59926403964965) (lf 7896125292435443646508) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 7674593209172499939340) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 1153049061915164752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154239499) (lf 1144026463994478659) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740197) (lf 139650057355316) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 1044931880640380950) (lf 117112149942421) (lf 117112149942421)) (lf 2089087)) (node (node (lf 100615582834835) (lf 9371810764144247308312) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084382990303170461848) (lf 1130534357749841932) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101305045) (lf 1108019656671526944) (lf 15101305045) (lf 15101305045)) (lf 3440943)) (node (node (lf 95119098552453) (lf 117658213859356) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744817) (lf 101166881923128) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443580645) (lf 1044943977013116998) (lf 16443580645) (lf 16443580645)) (lf 3178857))) (node (node (node (lf 1237127) (lf 11275624488) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 7527091332868290822190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 936826793187606542) (lf 114912724033677) (lf 114912724033677)) (lf 16577880243)) (node (node (lf 1450125) (lf 17047249022) (lf 1450125) (lf 1450125)) (node (lf 65424633258023) (lf 123157516910646) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 1071946878649925664) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 3825410071) (lf 6641584557038233780252) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 1130504671472320532) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1153022670682914852) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 88859811120685952352403462) (lf 7896017203845363302440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 1130533261190987832) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1071986465498316908) (lf 7986798631) (lf 7986798631)) (lf 3162487))) (node (node (node (lf 1384601) (lf 11677491246) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 9371846805035894243374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182422974478) (lf 1098959680723746836) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 13798732086116386258998)) (node (node (lf 29139004497941) (lf 7895981166252251250712) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 9371909865326282195008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704851481) (lf 17181311008) (lf 5704851481) (lf 5704851481)) (lf 3260687)) (node (node (lf 103914386137229) (lf 7379481341585722294300) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 1130537656955863062) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1044931881714122790) (lf 843877) (lf 843877)) (lf 3260743)) (node (node (lf 57728185999399) (lf 7896161319033439420456) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 1130537660177088582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257833) (lf 8781587028970692018232) (lf 15638257833) (lf 15638257833)) (lf 734172511369134104))))) (node (node (node (node (node (lf 155653) (lf 810737553325326360) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 139649252048936) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 1130533262801600592) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 1153051259327840312) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 963869287243235380) (lf 1006739467) (lf 1006739467)) (node (lf 97318524526761) (lf 7896161322331974303790) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436448841) (lf 7231871355800711905300) (lf 5436448841) (lf 5436448841)) (lf 17114783959)) (node (node (lf 86321931657363) (lf 7084333434206809341976) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 7896161336625625464904) (lf 1515577) (lf 1515577)) (node (lf 1549291054145536024) (lf 140749836845088) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3277079)) (node (node (lf 990895282651824268) (lf 9371729701549977747484) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592311) (lf 16845766688) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 8781478932684030279718) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357))) (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 9371765739143089799212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 140754334679156) (lf 7047094345) (lf 7047094345)) (node (lf 130307430383788) (lf 1153051260133146692) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10537246853) (lf 954873077803057219) (lf 10537246853) (lf 10537246853)) (node (lf 12148170899) (lf 7896107282434980642868) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 8781541973183208931348) (lf 14430150867) (lf 14430150867)) (lf 17248886969)) (node (node (lf 7822122132367603810436) (lf 7084369463003828371480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 139652204838996) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 1062963868517138464) (lf 1728715) (lf 1728715)) (lf 3260711)) (node (node (lf 1368227) (lf 105563585773596) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 96768164323366) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1107986675215024184) (lf 7315726437) (lf 7315726437)) (lf 3539291))) (node (node (node (lf 11074183301) (lf 1144021518205829148) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059404) (lf 8265105209906579554348) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 1098975075497836556) (lf 1679437) (lf 1679437)) (node (lf 7449976913) (lf 9076870055333542608976) (lf 7449976913) (lf 7449976913))) (node (node (lf 1171591) (lf 14227767363) (lf 1171591) (lf 1171591)) (node (lf 134702322458773) (lf 105565330604086) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 8781532967083465801750) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304358887615)) (node (node (lf 118209782161559) (lf 112160387203096) (lf 118209782161559) (lf 118209782161559)) (node (lf 516139) (lf 138000521609230) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 882802294994272292) (lf 14832738461) (lf 14832738461)) (lf 3408183)) (node (node (lf 8412490009117514285188) (lf 6715389554328785485864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194305118384) (lf 138004279984232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676901) (lf 140750777352262) (lf 15906676901) (lf 15906676901)) (lf 3391851))) (node (node (node (lf 13355835527) (lf 819749701120606252) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 9371765740242601426990) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 891809492772634638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1675403389523623988)) (node (node (lf 1204243) (lf 7379400274593406222360) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 109964048269376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 1107976775717404704) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293443)) (node (node (lf 10330428900450345598996) (lf 6641602571436743295004) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004373065187498) (lf 1130533258775068692) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321745) (lf 8560226089090658467876) (lf 6510321745) (lf 6510321745)) (lf 3522881)) (node (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943860034904130) (lf 1130512371275055172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257831) (lf 140753461706862) (lf 15638257831) (lf 15638257831)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900809545872900120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 8264925065921484406828) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 1130538760359821392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 8560181070686570725444) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 864791194952532022) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 9371909855430677545006) (lf 11879702697) (lf 11879702697)) (node (lf 663625) (lf 936845489449074708) (lf 663625) (lf 663625)) (lf 16577650871)) (node (node (lf 117108525670547) (lf 7895990173451506008088) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 9371909869724328706120) (lf 35737953558569) (lf 35737953558569)) (node (lf 778315) (lf 1062957271447273504) (lf 778315) (lf 778315)) (lf 3391773)) (node (node (lf 14899724430) (lf 7896017197248293535772) (lf 14899724430) (lf 14899724430)) (node (lf 8523341879) (lf 138000521789476) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 8781541983078813581350) (lf 1876163) (lf 1876163)) (lf 3457359))) (node (node (node (lf 2483134469) (lf 756694358065217564) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 105564659515436) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 828739301008474124) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 1153035867104346182) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758603405) (lf 13422362691) (lf 13758603405) (lf 13758603405)) (node (lf 8929043885775664726162) (lf 112162266251316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933445) (lf 8781695095570539806740) (lf 5704933445) (lf 5704933445)) (lf 140753999036600)) (node (node (lf 7822230220957885309060) (lf 100065759117336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703145) (lf 1130484879725854732) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 1108013059601661984) (lf 1810525) (lf 1810525)) (lf 3457321)) (node (node (lf 24741763391493) (lf 9371846795140289593372) (lf 24741763391493) (lf 24741763391493)) (node (lf 1441187619047702584) (lf 1130517866820010022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1044942877501489220) (lf 7852630117) (lf 7852630117)) (lf 3473761))) (node (node (node (lf 1543626759) (lf 900812295390167080) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 9371954890327439704108) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 8781478918390379118604) (lf 59928551661581) (lf 59928551661581)) (node (lf 202317522370640) (lf 1153052362060709992) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11745222791) (lf 14362894422) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 8781587010278994346006) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445881521099733975230)) (node (node (lf 14429642887) (lf 117657945423896) (lf 14429642887) (lf 14429642887)) (node (lf 1007659) (lf 1130517865209397262) (lf 1007659) (lf 1007659)) (node (lf 8523620447) (lf 1062946280089419812) (lf 8523620447) (lf 8523620447)) (lf 3211577)) (node (node (lf 30239724216359) (lf 7895981175048344272936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231119024) (lf 138004682637422) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 1098992670099800144) (lf 1892455) (lf 1892455)) (lf 3408241))) (node (node (node (lf 1253511) (lf 11544059948) (lf 1253511) (lf 1253511)) (node (lf 11142328850567594852366) (lf 7896071250339426730030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449747527) (lf 8707800029585975410702) (lf 7449747527) (lf 7449747527)) (lf 16443416757)) (node (node (lf 10134659219) (lf 6641584554839210524696) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 112163071557696) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167561) (lf 108863462883360) (lf 5839167561) (lf 5839167561)) (lf 3547567)) (node (node (lf 12416393365) (lf 7822194192156302082076) (lf 12416393365) (lf 12416393365)) (node (lf 4362575901) (lf 140754333892628) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 9076734923155465437220) (lf 141302345490641) (lf 141302345490641)) (lf 3227973)) (node (node (lf 8486322024707362447522) (lf 8265006128515753967656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747322053) (lf 1130534361507938372) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 7674728341350577111096) (lf 16577781959) (lf 16577781959)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 954852741401444376) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 7896017206044386557996) (lf 128104984289445) (lf 128104984289445)) (node (lf 4899528773) (lf 1130537662458789992) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 8560226106682844512324) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957888517) (lf 1008911880586788928) (lf 24740957888517) (lf 24740957888517)) (node (lf 12953460905) (lf 7379517383576880857140) (lf 12953460905) (lf 12953460905)) (node (lf 6510223433) (lf 1107982275289464852) (lf 6510223433) (lf 6510223433)) (lf 16577896681)) (node (node (lf 117108525703317) (lf 6715425574329711493144) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953542169) (lf 8265096220299510841420) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608356753915930) (lf 140750642249760) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195173)) (node (node (lf 53330676293661) (lf 7822239228152575868956) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581247) (lf 936838887815544859) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1153052357631524902) (lf 1892547) (lf 1892547)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 878307490923020316) (lf 4630814725) (lf 4630814725)) (node (lf 15771984011) (lf 7896107278036934131756) (lf 15771984011) (lf 15771984011)) (node (lf 15638012101) (lf 1071933684510359564) (lf 15638012101) (lf 15638012101)) (node (lf 140203773452463) (lf 1153052359779008582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552966797) (lf 13691543628) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 9371909858729212428340) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852433429) (lf 1107967979624333334) (lf 7852433429) (lf 7852433429)) (lf 2089211)) (node (node (lf 84023517546404981246148614) (lf 7896071238244798824472) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 1130517865075179532) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1099009158747635744) (lf 6241820749) (lf 6241820749)) (lf 3522861)) (node (node (lf 88255274414891845003001860) (lf 116558702215196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187618913452064) (lf 1130538757541249062) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7852564517) (lf 1107993272284790852) (lf 7852564517) (lf 7852564517)) (lf 3162467))) (node (node (node (lf 4764917767) (lf 954855490918711336) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 8264952088618760306734) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 9076861010750892507148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691)) (node (node (lf 1450127) (lf 15033983072) (lf 1450127) (lf 1450127)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 96768029392928) (lf 5839052823) (lf 5839052823)) (lf 17249067201)) (node (node (lf 1677910037) (lf 139648178307096) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 140754333843470) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 140749300858916) (lf 15101321431) (lf 15101321431)) (lf 3473723)) (node (node (lf 88859811120685952419553314) (lf 6715425583125804515368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 614467) (lf 1130511270958104632) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1071984266475061352) (lf 7449927751) (lf 7449927751)) (lf 3277173))) (node (node (node (lf 1646725) (lf 864786796906020910) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 7822320302841473335342) (lf 131403519221903) (lf 131403519221903)) (node (lf 5033746447) (lf 96766955618324) (lf 5033746447) (lf 5033746447)) (lf 65428660084791)) (node (node (lf 1220629) (lf 6641602569237720039448) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 9371900858127027437632) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839069209) (lf 130853695766560) (lf 5839069209) (lf 5839069209)) (lf 3162383)) (node (node (lf 85837127663781805736280084) (lf 9371720694350722990108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559221) (lf 1130511268676403222) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 828759099599945766) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 1384489) (lf 7896107275837910876200) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 1130531063107223622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047028777) (lf 1153030368606601272) (lf 7047028777) (lf 7047028777)) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 1008895936929988632) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 7822239236948668891180) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 140754334613612) (lf 7047028807) (lf 7047028807)) (node (lf 130307833233580) (lf 8707908145663846449220) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10537246859) (lf 13087801408) (lf 10537246859) (lf 10537246859)) (node (lf 3557187603) (lf 7896071253637961613364) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 7674728321559367811092) (lf 15101206729) (lf 15101206729)) (lf 16577798329)) (node (node (lf 117108525670533) (lf 7896017195049270280216) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511056563710617518104) (lf 139651667968076) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2056413) (lf 1098987168514752544) (lf 2056413) (lf 2056413)) (lf 3326245)) (node (node (lf 319523) (lf 7379562406379015110684) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 1130534359360454692) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1044936280431722552) (lf 1925283) (lf 1925283)) (lf 3359067))) (node (node (node (lf 1613957) (lf 1008913529384468508) (lf 1613957) (lf 1613957)) (node (lf 59926403964941) (lf 112161729380396) (lf 59926403964941) (lf 59926403964941)) (node (lf 630859) (lf 828759097855115276) (lf 630859) (lf 630859)) (node (lf 139654017663150) (lf 8781713142954398154832) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3154239495) (lf 1144026468625399884) (lf 3154239495) (lf 3154239495)) (node (lf 101716973625493) (lf 7527136373262611120182) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1071953478404653078) (lf 134705007206597) (lf 134705007206597)) (lf 14093884496544902529086)) (node (node (lf 118207768879251) (lf 7822320290746845429784) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 1130537656284774412) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 140753998102560) (lf 15101305037) (lf 15101305037)) (lf 3457327)) (node (node (lf 99517413499013) (lf 9371909845535072895004) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 138001058758712) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241477) (lf 1062958375522631750) (lf 15638241477) (lf 15638241477)) (lf 3211625))) (node (node (node (lf 1368199) (lf 13087604776) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 7822239238048180518958) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 1071934784021987342) (lf 130306960629957) (lf 130306960629957)) (lf 2007157)) (node (node (lf 1712269) (lf 6420169582758764707864) (lf 1712269) (lf 1712269)) (node (lf 65424633159703) (lf 139650191573046) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1107975676205760544) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 31338296188949) (lf 6715371533333206204444) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056383) (lf 1130511268542185492) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 7674728330355460833316) (lf 1827031) (lf 1827031)) (lf 3408193)) (node (node (lf 100617059377319) (lf 8264952085320225423400) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 1130534360702631992) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1108015262517346412) (lf 6912794663) (lf 6912794663)) (lf 3252619))) (node (node (node (lf 1646745) (lf 13087653934) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 7822338317239982850094) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879407054862) (lf 1107966880112705556) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 13798700558169410289718)) (node (node (lf 46731190542357) (lf 8264916047727113371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510157849) (lf 882806686598234144) (lf 6510157849) (lf 6510157849)) (lf 3195157)) (node (node (lf 103364630315148) (lf 7527055294175667142684) (lf 103364630315148) (lf 103364630315148)) (node (lf 12685058205) (lf 1130538756467507222) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 1062946280223637542) (lf 942181) (lf 942181)) (lf 3293511)) (node (node (lf 57728185999397) (lf 116559507521576) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 1130538759688732742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 1153035866164822072) (lf 15638241481) (lf 15638241481)) (lf 878287699444989976))))) (node (node (node (node (node (lf 155655) (lf 819744752580083736) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 7084333445201925619756) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 1071971067906097179) (lf 118210990497927) (lf 118210990497927)) (node (lf 109412288176133265261412394) (lf 9076870042139403075640) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9597722763) (lf 1008905283517022260) (lf 9597722763) (lf 9597722763)) (node (lf 106114751783085) (lf 116559910174766) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 9002758786880050085908) (lf 6510223437) (lf 6510223437)) (lf 17114783927)) (node (node (lf 99516071190675) (lf 7379481339386699038744) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054011318296) (lf 891820483057057824) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3326231)) (node (node (lf 12751913102) (lf 6715425576528734748700) (lf 12751913102) (lf 12751913102)) (node (lf 4362592303) (lf 138004279394336) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1153022670817132582) (lf 1892581) (lf 1892581)) (lf 3539277))) (node (node (node (lf 1597587) (lf 1144003925751349272) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 140754334695542) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 1153055658179723332) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 954873085252239432) (lf 11610988677) (lf 11610988677)) (node (lf 16308936883) (lf 109963242962996) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 8560226080294565445652) (lf 14295916691) (lf 14295916691)) (lf 140753999134952)) (node (node (lf 7822230220957885309074) (lf 7379517368183718068248) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 123159664394326) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 1071971067906097184) (lf 2056403) (lf 2056403)) (lf 3309863)) (node (node (lf 1400995) (lf 9371810766343270563868) (lf 1400995) (lf 1400995)) (node (lf 35738356228129) (lf 138000521805862) (lf 35738356228129) (lf 35738356228129)) (node (lf 7852597349) (lf 140749837828152) (lf 7852597349) (lf 7852597349)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 810740302842593320) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 117659287601196) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 1107982274752593932) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944145) (lf 1153052360450097232) (lf 7449944145) (lf 7449944145))) (node (node (lf 11745222791) (lf 14228676692) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 9371810780636921724982) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 1153029266813255702) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204310388959)) (node (node (lf 12282159251) (lf 9371864807339775852568) (lf 12282159251) (lf 12282159251)) (node (lf 516123) (lf 1130504671069667342) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 891809494249029668) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 7084324435803647606824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545776) (lf 138004548419692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443547845) (lf 1044949474571255888) (lf 16443547845) (lf 16443547845)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 900827139401121836) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 7379562416274619760686) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132620) (lf 1044931880103510030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662549)) (node (node (lf 1543675923) (lf 7526974227183351070744) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 9371846814931498893376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108003719927611542) (lf 140748628738080) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3318163)) (node (node (lf 10268893333) (lf 6715389547731715719196) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 1130537656821645332) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 8707800041680603316260) (lf 6510321697) (lf 6510321697)) (lf 3547567)) (node (node (lf 100617059360903) (lf 7379562412976084877352) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1130517868833275972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 140753864360052) (lf 16577847527) (lf 16577847527)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 900803493190197272) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 95669054717996) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 140754334384208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 8707755023276515573828) (lf 16040943787) (lf 16040943787))) (node (node (lf 909820592747806859) (lf 12215148598) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953460911) (lf 123156980039726) (lf 12953460911) (lf 12953460911)) (node (lf 794705) (lf 1044931880506163220) (lf 794705) (lf 794705)) (lf 140204310192311)) (node (node (lf 117110136283283) (lf 8264925054926368129048) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558553) (lf 123158724870216) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 1071964470836232224) (lf 778267) (lf 778267)) (lf 3473693)) (node (node (lf 122058542596238) (lf 98966515908636) (lf 122058542596238) (lf 122058542596238)) (node (lf 8523341871) (lf 1130504672546062372) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 8707800042780114944038) (lf 1876131) (lf 1876131)) (lf 3490127))) (node (node (node (lf 4630618117) (lf 774708756574732316) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 9371810775139363586092) (lf 15772000427) (lf 15772000427)) (node (lf 15638012103) (lf 882782497342226444) (lf 15638012103) (lf 15638012103)) (node (lf 909359) (lf 8707908146763358076998) (lf 909359) (lf 909359))) (node (node (lf 13758734477) (lf 13423370312) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 7896161325630509187124) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 9076861015148939018260) (lf 5704933397) (lf 5704933397)) (lf 140753864818872)) (node (node (lf 1237015) (lf 7379562404179991855128) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 138000521592844) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 140753058463776) (lf 6510321749) (lf 6510321749)) (lf 3375405)) (node (node (lf 29139809902597) (lf 7822338307344378200092) (lf 29139809902597) (lf 29139809902597)) (node (lf 11806208975238779568160) (lf 1130531060959739942) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1062957276011003972) (lf 7315693637) (lf 7315693637)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 900812289283219496) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511117) (lf 139649520484396) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 1153022669072302092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 202317522337872) (lf 9076870070726705397868) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1171597) (lf 15033172003) (lf 1171597) (lf 1171597)) (node (lf 9002857884217955877012) (lf 9371846809433940754486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 8707908120375079010326) (lf 1761367) (lf 1761367)) (lf 9445881521099197104318)) (node (node (lf 14429905047) (lf 9371909843336049639448) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558540946620442) (lf 1130531059349127182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778327) (lf 1071953479344177188) (lf 778327) (lf 778327)) (lf 3277113)) (node (node (lf 56628003282983) (lf 8264916056523206393896) (lf 56628003282983) (lf 56628003282983)) (node (lf 1153027620096901296) (lf 138005085290612) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986815079) (lf 1107999869354557520) (lf 7986815079) (lf 7986815079)) (lf 3457393))) (node (node (node (lf 1646727) (lf 11543273516) (lf 1646727) (lf 1646727)) (node (lf 11142328850567594819598) (lf 8265006131814288850990) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436399631) (lf 1153049057485979662) (lf 5436399631) (lf 5436399631)) (lf 1103514964915290292)) (node (node (lf 12013723795) (lf 7527028270378879615000) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 7896161332227578953792) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 114361021104160) (lf 5839167513) (lf 5839167513)) (lf 3195149)) (node (node (lf 237595) (lf 7895981168451274506268) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 1130493676490096662) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 1153035864822644772) (lf 141302345474257) (lf 141302345474257)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 105564391079976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 1130538759554515012) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 1153029269094957112) (lf 16577781927) (lf 16577781927)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 954846689523949592) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 8264952087519248678956) (lf 12416524453) (lf 12416524453)) (node (lf 57729259987013) (lf 140754334580840) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 8707800059272789360708) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 1008913531800387648) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912544936) (lf 7896026217641687826484) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709085556937) (lf 140749300727828) (lf 123709085556937) (lf 123709085556937)) (lf 16577896633)) (node (node (lf 117108257235077) (lf 7084360455804573614104) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638497305) (lf 116561923440716) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 936857579513495584) (lf 1827037) (lf 1827037)) (lf 3227941)) (node (node (lf 53330676293657) (lf 7896026204447548293148) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 936838890701586468) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 882806693846089784) (lf 1892515) (lf 1892515)) (lf 3277145))) (node (node (node (lf 1155205) (lf 918820090991370268) (lf 1155205) (lf 1155205)) (node (lf 8633859947400709554314) (lf 109962706092076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077641) (lf 1107962482066194444) (lf 15638077641) (lf 15638077641)) (node (lf 139654017663206) (lf 1153055658313941062) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7527046286980775231620) (lf 13690830915) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 123157382692916) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 792723704437309462) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 10256777044238889312262) (lf 8265006119719660945432) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12953526441) (lf 1130531059214909452) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 1108016358136594464) (lf 6241820701) (lf 6241820701)) (lf 3359023)) (node (node (lf 88255274414894044026257412) (lf 9371900838335818137628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691389105) (lf 140754334040102) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 140750643134532) (lf 6778560549) (lf 6778560549)) (lf 3260771))) (node (node (node (lf 4765048839) (lf 963862690173468712) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 98967723868206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 1153052355886694412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443662547)) (node (node (lf 1712271) (lf 17046986878) (lf 1712271) (lf 1712271)) (node (lf 65424767508519) (lf 9371900852629469298742) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 891802890870751264) (lf 7986667543) (lf 7986667543)) (lf 17248821441)) (node (node (lf 31338296188951) (lf 6346436651858344083484) (lf 31338296188951) (lf 31338296188951)) (node (lf 2056381) (lf 1130493676355878932) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 7674674287159932289060) (lf 17114603743) (lf 17114603743)) (lf 3522875)) (node (node (lf 88859811084653856798556166) (lf 7379508369780556333096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 1130512370469748792) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1099005864239333480) (lf 7449927719) (lf 7449927719)) (lf 3309941))) (node (node (node (lf 11342651525) (lf 11677319203) (lf 11342651525) (lf 11342651525)) (node (lf 131403384971407) (lf 7896107279136445759534) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449665551) (lf 882786895388737556) (lf 7449665551) (lf 7449665551)) (lf 69826975031351)) (node (node (lf 15944596496403) (lf 7084324427007554584600) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 8265105220901695832128) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510256201) (lf 134152230699040) (lf 6510256201) (lf 6510256201)) (lf 3211535)) (node (node (lf 85837127663781805736280076) (lf 6715398554930970476572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559213) (lf 1130517865746268182) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 882802295128490022) (lf 140752589668560) (lf 140752589668560)) (lf 3211591)) (node (node (lf 31338833174565) (lf 109962437656616) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 1130533262130511942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 8560226100085774745656) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 1008913529116033048) (lf 1204363) (lf 1204363)) (node (lf 128105521225897) (lf 7896026213243641315372) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436416069) (lf 140753461166107) (lf 5436416069) (lf 5436416069)) (node (lf 1067481769849749676) (lf 8781695121958818873412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11610988683) (lf 1144019866924638272) (lf 11610988683) (lf 11610988683)) (node (lf 7717953587) (lf 8265006135112823734324) (lf 7717953587) (lf 7717953587)) (node (lf 123159329734856) (lf 8707745989688981749780) (lf 123159329734856) (lf 123159329734856)) (lf 17248985321)) (node (node (lf 117110136348821) (lf 8264952076524132401176) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 117661971955796) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1107994367903711264) (lf 1827027) (lf 1827027)) (lf 3162407)) (node (node (lf 352291) (lf 7527136358968959959068) (lf 352291) (lf 352291)) (node (lf 1564847) (lf 1130537657895387172) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1062950678941237304) (lf 1990819) (lf 1990819)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 7896161321232462676012) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 882802293383659532) (lf 15772262603) (lf 15772262603)) (node (lf 139654017630382) (lf 9003074071839315427408) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1215997189164187654) (lf 963886874261880899) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702591025317) (lf 7822284278442500816950) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 140749300744214) (lf 121510330671253) (lf 121510330671253)) (lf 14093884496544902398014)) (node (node (lf 10268893319) (lf 109961363914776) (lf 10268893319) (lf 10268893319)) (node (lf 499763) (lf 140746884603916) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 792724804888477732) (lf 15101304989) (lf 15101304989)) (lf 3522863)) (node (node (lf 125906229502117) (lf 123155772080156) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 138001864065092) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 1071965574777389126) (lf 15638241445) (lf 15638241445)) (lf 3260777))) (node (node (node (lf 1630343) (lf 1144006675268616232) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 7896026214343152943150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1107963581577822222) (lf 130305886822541) (lf 130305886822541)) (lf 1675403390463279188)) (node (node (lf 14027202701) (lf 6641530511643681980440) (lf 14027202701) (lf 14027202701)) (node (lf 93694038668630720082395158) (lf 7527172407557188288576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 96768163627040) (lf 135804116066455) (lf 135804116066455)) (lf 3219847)) (node (node (lf 2214797333) (lf 7379454319987958022172) (lf 2214797333) (lf 2214797333)) (node (lf 1466539) (lf 1130512368053829652) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 1153029267752779812) (lf 2089183) (lf 2089183)) (lf 3440961)) (node (node (lf 96218610196615) (lf 98967321215016) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 1130537659237564472) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 140753327489132) (lf 16040927463) (lf 16040927463)) (lf 3277175))) (node (node (node (lf 1646761) (lf 819754099167117364) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 7896125293534955274286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879407022094) (lf 792723704303091732) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 13798732086115580952630)) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 9371954901322555981888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054145634376) (lf 891813885987192864) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3277077)) (node (node (lf 120956816359564) (lf 7822203199355556839452) (lf 120956816359564) (lf 120956816359564)) (node (lf 12684992669) (lf 140754333909014) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 1071953479478394918) (lf 827427) (lf 827427)) (lf 3342663)) (node (node (lf 1333096278779019300) (lf 117659019165736) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1630279) (lf 140750776918086) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 8707908139066776682552) (lf 15638241449) (lf 15638241449)) (lf 756694357796782104))))) (node (node (node (node (node (lf 548871) (lf 864780748853870616) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 7822203208151649861676) (lf 11879653543) (lf 11879653543)) (node (lf 963880284776317062) (lf 1130534362313244752) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 1153055657374416952) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 12080930868) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 9371900848231422787630) (lf 11879702701) (lf 11879702701)) (node (lf 663629) (lf 828759098391986196) (lf 663629) (lf 663629)) (lf 16577781975)) (node (node (lf 117108257235091) (lf 7527055291976643887128) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813353) (lf 9371900862525073948744) (lf 31339772813353) (lf 31339772813353)) (node (lf 778333) (lf 936856480001851424) (lf 778333) (lf 778333)) (lf 3424537)) (node (node (lf 14899396750) (lf 7379508363183486566428) (lf 14899396750) (lf 14899396750)) (node (lf 8523358271) (lf 130849265942555) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 7674728331454972461094) (lf 1925349) (lf 1925349)) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 1143997876692082712) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 7822284272944942678060) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 792714907673067532) (lf 13490512069) (lf 13490512069)) (node (lf 909419) (lf 8560226107782356140102) (lf 909419) (lf 909419))) (node (node (lf 13758472325) (lf 963880284506996808) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 9371846808334429126708) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 8781587009179482718228) (lf 14430134419) (lf 14430134419)) (lf 140753999134904)) (node (node (lf 7822230218758660702340) (lf 7896026202248525037592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639145) (lf 139652339056726) (lf 12416639145) (lf 12416639145)) (node (lf 2056395) (lf 1107999865461932064) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 1466531) (lf 7896107269240841109532) (lf 1466531) (lf 1466531)) (node (lf 35738222010401) (lf 1130511269750145062) (lf 35738222010401) (lf 35738222010401)) (node (lf 7047258181) (lf 891820490170613828) (lf 7047258181) (lf 7047258181)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 819747502097350696) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 9371909854331165917228) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 140749300662284) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315726417) (lf 1153055658985029712) (lf 7315726417) (lf 7315726417))) (node (node (lf 1433743) (lf 14362632278) (lf 1433743) (lf 1433743)) (node (lf 9002857885867424759972) (lf 7822320307239519846454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 8781541974282720559126) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310388927)) (node (node (lf 14429642899) (lf 116558433779736) (lf 14429642899) (lf 14429642899)) (node (lf 1007679) (lf 1130511268139532302) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 936845490522816548) (lf 6510338135) (lf 6510338135)) (lf 3473719)) (node (node (lf 8412526040113556504708) (lf 7379472340983537303592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 130853695766555) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1062963873080770640) (lf 16443547813) (lf 16443547813)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 963864889196724268) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 7527136368864564609070) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 140749300678670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547861)) (node (node (lf 3422724115) (lf 7895909108658213191704) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 7822338327135587500096) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 101166881374240) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3350935)) (node (node (lf 101715094462613) (lf 7084324429206577840156) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575925) (lf 1130538756333289492) (lf 4362575925) (lf 4362575925)) (node (lf 6510223393) (lf 8781587017975575740452) (lf 6510223393) (lf 6510223393)) (lf 3178821)) (node (node (lf 127005875364007) (lf 7822284270745919422504) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 1130531062973005892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 140753998577782) (lf 16040911047) (lf 16040911047)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 918823944382414872) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 6715425585324827770924) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 1130533264412213352) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 8781541999571487998020) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 12214362166) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9371954891426951331886) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 1062946279015677972) (lf 5436448841) (lf 5436448841)) (lf 9372058511608756486326)) (node (node (lf 86321931657349) (lf 95667712540696) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772715033) (lf 139651399532616) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007691) (lf 1098986069003108384) (lf 1007691) (lf 1007691)) (lf 3522845)) (node (node (lf 35736342732825) (lf 9371756723147742019612) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575607) (lf 1130511269615927332) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 8781587019075087368230) (lf 1925351) (lf 1925351)) (lf 3539279))) (node (node (node (lf 2483200005) (lf 810737553593761820) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 7527172396562072010796) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 936825693675978764) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 1153049061244076102) (lf 8523735087) (lf 8523735087))) (node (node (lf 95118293049477) (lf 954875276826345539) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 116560312827956) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433477) (lf 1153052356423565332) (lf 7852433477) (lf 7852433477)) (lf 1040507)) (node (node (lf 47832447000599) (lf 7527136356769936703512) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 1130504670935449612) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 1108015258624950304) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 88255274414894044227608610) (lf 7896125283639350624284) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702560) (lf 1130533259983028262) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7315693605) (lf 1071964475265761348) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 900827139132686376) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 6715425586424339398702) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1153035863212032012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986913395) (lf 1153052362329145452) (lf 7986913395) (lf 7986913395))) (node (node (lf 11879440525) (lf 15033720928) (lf 11879440525) (lf 11879440525)) (node (lf 9002857885867424645268) (lf 112162400469046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151175) (lf 8781695096670051434518) (lf 5839151175) (lf 5839151175)) (lf 9408965512754617893054)) (node (node (lf 7896026202252887867526) (lf 123155503644696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 1130533258372415502) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1098975077108449316) (lf 8523604055) (lf 8523604055)) (lf 3359035)) (node (node (lf 30239321546759) (lf 9371720700947792756776) (lf 30239321546759) (lf 30239321546759)) (node (lf 565315) (lf 138005219508342) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 140751448440912) (lf 7047274567) (lf 7047274567)) (lf 3482023))) (node (node (node (lf 1253509) (lf 13087637548) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 105564793733166) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747471) (lf 9076861011850404134926) (lf 7449747471) (lf 7449747471)) (lf 2023543)) (node (node (lf 14161207443) (lf 7895963151853741735960) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 8265096213702441074752) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272585) (lf 127555160834080) (lf 6510272585) (lf 6510272585)) (lf 3244301)) (node (node (lf 221195) (lf 8264916049926136627228) (lf 221195) (lf 221195)) (node (lf 4094074909) (lf 138000521674774) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 9076861023945032040484) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293509)) (node (node (lf 8486322021408760414342) (lf 7527172394363048755240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 140754334285892) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 7674737348549831868472) (lf 15503777959) (lf 15503777959)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 963859940656201752) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 98967589650476) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416071) (lf 1130534364192292972) (lf 5436416071) (lf 5436416071)) (node (lf 13429720636300764741676) (lf 8781587035567761784900) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9887797112474035109892) (lf 12886237248) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 8781478922788425629716) (lf 14027432137) (lf 14027432137)) (lf 17249001705)) (node (node (lf 117110136316053) (lf 7527082313574408159256) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953443865) (lf 117661435084876) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 1044943972181000224) (lf 1810643) (lf 1810643)) (lf 3260709)) (node (node (lf 1297089471455658008) (lf 100066027552796) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819292335) (lf 1130517866685792292) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 891813893100847160) (lf 1990891) (lf 1990891)) (lf 3293529))) (node (node (node (lf 1220741) (lf 954852741669879836) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 9371846803936382615596) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 7674584201973245181964) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1144045712696983726) (lf 8707908152260916215888) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 9371954894725486215220) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 7674584207470803320854) (lf 134704470319301) (lf 134704470319301)) (lf 2056427)) (node (node (lf 10268893331) (lf 105563317338136) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 1130533258238197772) (lf 12953526425) (lf 12953526425)) (node (lf 6241755165) (lf 140753461166112) (lf 6241755165) (lf 6241755165)) (lf 3408175)) (node (node (lf 99517413531813) (lf 8265105201110486532124) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 101166881374235) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 936857585956028486) (lf 15906709733) (lf 15906709733)) (lf 3309923))) (node (node (node (lf 1171591) (lf 1008898686447255592) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 7084369475098456277038) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 96766552965134) (lf 130306155323589) (lf 130306155323589)) (lf 16577880275)) (node (node (lf 14027202703) (lf 17046683715) (lf 14027202703) (lf 14027202703)) (node (lf 65424767508503) (lf 117659958689846) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 936838887815544864) (lf 65426780905495) (lf 65426780905495)) (lf 141304291655872)) (node (node (lf 2214797335) (lf 6420223628153316507676) (lf 2214797335) (lf 2214797335)) (node (lf 1564851) (lf 138000521658388) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 8707691955289546227748) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 88859811120682653817520134) (lf 7822230227550390878248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 1130517868027969592) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 140753059053672) (lf 7986798663) (lf 7986798663)) (lf 3342709))) (node (node (node (lf 13490266245) (lf 11678277678) (lf 13490266245) (lf 13490266245)) (node (lf 7010555477762724118670) (lf 109962840309806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054918) (lf 1071938082556870676) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 13798732086116386390102)) (node (node (lf 15944596496389) (lf 7527046284777389129752) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510256153) (lf 135251742343200) (lf 6510256153) (lf 6510256153)) (lf 3244303)) (node (node (lf 85837127663780156267462668) (lf 7084333436405832597532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 1130533258909286422) (lf 12953559197) (lf 12953559197)) (node (lf 140752589652176) (lf 891809494383247398) (lf 140752589652176) (lf 140752589652176)) (lf 3227975)) (node (node (lf 57727112241189) (lf 9371846801737359360040) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 1130534361642156102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 8707800052675719594040) (lf 15638257865) (lf 15638257865)) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 10939990040) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 8264961094718503436332) (lf 15637815465) (lf 15637815465)) (node (lf 57729796874309) (lf 140754334629998) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833036972) (lf 1153049061109858372) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 13758472331) (lf 918844280247222339) (lf 13758472331) (lf 13758472331)) (node (lf 92487031301390908245950482) (lf 105565196386356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 8781532965983954173972) (lf 1728595) (lf 1728595)) (lf 17248985273)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974297) (lf 9371909876321398472788) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 140750776483872) (lf 1827019) (lf 1827019)) (lf 3211559)) (node (node (lf 417827) (lf 7822284264148849655836) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 1130538757407031332) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 1071957878195994680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473755))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 116559775957036) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980235) (lf 891809492638416908) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 9076861048134287851600) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171595) (lf 963886881576763476) (lf 1171595) (lf 1171595)) (node (lf 134702591025301) (lf 7896071254737473241142) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 8781478923887937257494) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544365527102)) (node (node (lf 12282175639) (lf 9371846792941266337816) (lf 12282175639) (lf 12282175639)) (node (lf 499755) (lf 140754333827084) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 7674593222366639472676) (lf 14832804045) (lf 14832804045)) (lf 3277107)) (node (node (lf 6641602578041397330052) (lf 139648446742556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728433) (lf 138001998282822) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443613413) (lf 1098987172541661254) (lf 16443613413) (lf 16443613413)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 783720904101576748) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 8264961095818015064110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 7674584203072756809742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1675403390463148084)) (node (node (lf 1712305) (lf 6715317487938654404632) (lf 1712305) (lf 1712305)) (node (lf 93696104730989123407855638) (lf 7822320312737077985344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 882796790993436704) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260675)) (node (node (lf 3825410069) (lf 92369446043676) (lf 3825410069) (lf 3825410069)) (node (lf 2056371) (lf 1130517865612050452) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 7674737337554715590692) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 127005338443943) (lf 7379517376979811090472) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 1130538758749208632) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1099009162774216814) (lf 16577798375) (lf 16577798375)) (lf 3309943))) (node (node (node (lf 13490266265) (lf 864790095440904244) (lf 13490266265) (lf 13490266265)) (node (lf 8781505959783715618958) (lf 112161863598126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879004368910) (lf 7674584206371291693076) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577880247)) (node (node (lf 46732801187861) (lf 9371720692151699734552) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 139650862661696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634328) (lf 1071957873766367264) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3326229)) (node (node (lf 120958896808084) (lf 7895990175650529263644) (lf 120958896808084) (lf 120958896808084)) (node (lf 864795044384964764) (lf 11811422235) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 942183) (lf 1098975077242667046) (lf 942183) (lf 942183)) (lf 3375437)) (node (node (lf 1333122668064743462) (lf 123156577386536) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 5839069255) (lf 140754334302278) (lf 5839069255) (lf 5839069255)) (node (lf 15638012073) (lf 8781695115361749106744) (lf 15638012073) (lf 15638012073)) (lf 774708756306296856))))))
set_option maxRecDepth 524288 in
private def p25374 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c022bcc57d0af23e8e16981d69f3f0f5c0208f9e9f433e2c7be8f2183363c827c9c2d505a63e4c6b547b38ed212c43f387930a09180e30187b28dc309bc37042e785ce0d8a7becf7d0ef53e7e22e83f69f3b13342064f9b834607ba372c6e50edd3e66345840c8007000c0994f979ad21a746b64f218bb23c82176c2ed03dd3e5630386389dbf059c76f4f9389ba32da33ec6a31ad919e633e857f0cf13e1e7c3826f1f23359c23a8c5e9f1f066c2ed81d68e9b178c3a64f8d81d631fa7c4cf891ad53e2e1e885d709a210027c4c6971ad93e1e13886e09f0b351c13881ec9f070e847c0c55d0311093616d86991ad50916126824506c53dfe15f81269efb1e943924f7b8a3e117a7bcc5a30be93dde2f2868f0b2e18fa7bacf090f713dce23a8d669ee30bbc6b54f6f833617442c14f0d879e16c425783e689cf0f642138f0c89cb139428e84e69edb01a475f4f6b8946138a329c6530b8a167a7b3c4b107cd3d767b38f5d026539be1eb8e6e9ed30b6c7b1413187a210040988f5d9eba1de27b3c5d709ae100217fc5eb00ba102a17ec2fd06ae0bfa7b2c04b02613bfe0cc8efe9ec7066c7b04721817a1c843ed86f69ec3174402881d69ebf1c8c7aec7c70e050b3e031840885970b3c1a882ca9eb714e47acc5530ae13a960348ea49eaf05042ad84e29eab2a7c7a9c36706d2285a7a8c1a1007e06fa7a7c0eb0241188e29c85708c3f188c2c3861e8e631f3c39847338eca1cca7a6c5cf0be93d2e6b686911ad13d263488d6c9e8f089c1354f458b92071a25cc4b90a513d0e1a78f418aae062a79fc53b1e5107c61cc839d03e13cf629e8f289e770e5c17b4f398b8211743114e6d84d61abc73641b1833200ac11e81b09e6f03ac0934f35831603ac04280269b8b371c6e486411b893a0674085289e57042c7954f338bda07c2798c6d50ae911561c884548aef0f5c29c853b07f515d62bb85150ae91d563fb834d0eca1d52797c2df1e5b1fc43a2c7e30e893cae2a0817e9e53155c2b84f278eea3c963f387d09e47069411580269e430b540eb4f1f87220f0a78ec2610c713c6e00c859e9e330f4402a84008e2f1c5c3e9c7c70fa53c5e02281229e2b068c2f4859e9e2718f43dc4f11845209da787cbdd05622d92786c03b07f1195e2cf86b50cae14a20dac1990e3206d2785c38507550f961e783e49e131f943b94f0799a633bc0fb8cdc9e0b06640d846558d6a1952781c3cf0b4e107c1f24f018c7208a41b146558caa14a277fc2b10b5200bc0d94efd8b4e10842fa4efb86321c743f287489df303ac0914ef7887614bc2274ef58ab60632779c55d07421b32738c3991ce13bc629f83eb08c13bbe2b483af1ddb1eb43d7876088ab08a4142827c88a3114428484548dbb14540c5412b891a18a47224125824a003c09543cd834200e42e382bd042a07121e5c3cd069e0f2a36dc00b0dba1b6a3ecc0670fb13b262b486bf1cc61e9a747c2851d1d1c1e3f18706800f001c0008ec88fb30f6426e85eb08190e7e1cf86ce8e9b068c175820d03dd12ee2d481b0896f12dc25d85288dc3068c2f1820903d91b663a4874d0db21b843ec87bd1dd719ec2bd85f49d97001c0008eca9dd319ac3544ee785420be2772c045024d3b8e389874a9dc31f943dc46fb8dc21e542804005800a000437d83189dbf03ac0a74edd86d2397a367c6b30d9d3b6e125861c884b10947614ed9894614a237dc1010df61d2a76bc4a90a01116e2e0845b07f53b5676885f49d3f00140008e9e8df71f9c37d46e58dca1f52769cb510a513b4638987ba9d9f172402383f69d9b1e943b74e9f82023a7c28047138fce1c4a214c4290e37178476146e78dce1c6a37fc6e70dfd3b2e2d385f51d3a0f9a764c5011d420f9a763c52906aa060a762c3d9080d3b0e1ec84089d7f0f6475f4e6b8a961abc314847d0d7e1e2e735878a9d831acc0f885e90bda1b3a75fc5ef08113af62f681ee9d7719046de4eb9892a15c275bc53d1cb13ad608d810b004d04560838115004d0ec62a083b09d6714fc2614eb187b21032757c3d90bde1032756c1a30bde07c2755c6d10da62bea754c76b0ddf1f6c37747878fda1e1a37ec7c70df91f163ed87c49d3f3a7c37d4ea78fce1da2752c5ef03dd1ba6374878a8e5f1fa43974ea38a860ddc0c047198ede1e9438c4ea18ed23a7e3f387928167150c05947b38b061ecc3b34e9d8ed21f9c3dd4e9b8c0e186a74cc7eb0c953a5e2f286349d2b16442cb86349d2716142c386349d2319343f5c7eb0fda1f223e6c6e90f993a3e1ba83c29d1b0cb47304e8b834a069c1b14e898452096a743c0b70315397e35786291cbd39ce1c18e729d0b1d6c385c7e90e153a0e1b48a349d0303bc0c44e7f854239ea73ec36b135139ee114837906c539e61bd811102fd39de0c0817d06f6049a73ac26b06920b7a739c29905bd39c609f81889cdf17141fc463d8fca1c7231dc63b0b1e18f23b1c7f707561bae37587628e7b1bac39e4e6d9cd21afa735c7cf0fe539a63f9873b8f9e1cea39ac7ed0e69399e07580269ccb128c2624e638fda1faa195c32b1cc30dcc1e147b38fca1eca72fc3870aa21afc72ec3af1cb71fac3f68758816702cc72cc37d03010ece24685490ad10ec6089817e86770ecc19d83b09caf05b4298836b032605ca72ac43d08bd394e18683830761) (q (ReplayFast.packedGroup 6 0x7b41388d671d4a0b4465b8d5502b21bdc6b584d51fa51bde0d180090bde01741038ea507b23e62376cf9d0a011b160188f6688e7017422ec5e71d8500260048fb10dda32dc024800902a200dc07584730b4216942d185a71ad235946ad84bf07ae048c1fd845b08ba39da239c6ed196e03ac02c8d470092357c20d8473001205442e783d101d207e46aa80d901a61b1461b8c5f0802020c3bd87770f4a1f6c3ef86f7017a35b40e581ef0d3219e46b540e98b9e03a47708f4c8ddb1b1c00445618b823e7a281c3971cfd11ce69f805b0dda357a176c5e90c690b5e1568126849f016c10582ec849b1d5c39341ef84c21ae431781318c76359a004c1310092357c2e783d1083600240b581651aaa32dc26984010ef61e9439281ef1a7e07f60fc8fa283df351c02d81a30092357c2e783d1083604c40048165196e134c20087790f8e1c0c10381fd0bda3f3c0f741fd8092357c20d81310012059465b84d30b9e0f4420087790f8e1c0c0b58d551ad60b5c09a4009801201246af841b0b9e0f440fe824f196e134c20087790f8e1c0c09a824d1ad9093e0fe80491abe106c09880370b9e0f4402c80eb0d8a10043b987e50f2214042548ef9024e0c8476f855b1a8e03646b68e770d32145c26f41fd801201246af841b0b9e0f446aa81f903fa32dc2698fab1f4507f66aa8d5f0092106c00481f9026200dc2e7805901d6351c07487e50f723bf47e08f791ab635a46b283d7049e12fc22d8e771df103a60cd83d10e3a1dcc0eb840105a213340a740099a7e016c0248d5f083604c401b85f1172a2e4c004830304160bb40408d6b086e13447c583d70ee61de43f287c70f221c0c28085030a5a3d2465b84e511de351c0fe80d30e56317c66b87cf0ac23d943cf80e908e6144a7a4c1a305d603ac76f81e9004e156c05f8ebd873a062a004c05b034601246af841b0262173c1e88ebd196e134c20087790f8e1c0c6a3820701a6317c00482611fa13af602d8037009217c40758d47040e020475e84370d5203641eb85c5097e3be41fd85431ced1bb66a3820701a63e421fcc171012d04c66af813118fe0fe46b586778d3235b21fcc049083613447c587730fca1e4428084b31f9104c66af83f91a7e1bb40248d5503f2106c63f81310cee35a416582b500f6275233bc049083607e47c48f491ad50fe66af86ed0092355420d8c7f0b9e0f440d1805b0cee32dc07284d31eba10046b587730ef217b43f287c70f221c0c2808133095212cc25882d11ad2356c0f785c507ae00ec03f83f88cef016c6af86ed0092106c63f867703e63af46b584d11f161dcc3f287910a0212a425984b11ad2356c2e283d7007601ec1fc467780b6068c024841b0b9e3f5475e8d6b09a23e2c3bd87730f4a1f943df87df0f2217d47bc85030af616846b2855f1ada19dc33d86b905a21b5c0f781e90722163c747861a8ddb012420d8d550dda34fc0fc8f891ad604c47a48d5518fe35a416582b511d504c6024841b1aaa1bb469f81f91f1235ac2f8822302621f943dc8fc11e9504c60cd80490b9e0f4438e877303ae075420082d104c213340988fdb81a6317a098c0b708ea359c0988f768ddb012420d8c7f0b9e0f440d1805b0dda35ac2f68fdb196e134c20087790f8e1c0c09982d11faa07ba7edcc7f0dda35ac02d8fd51d793f660188efd1d3a3d9a376c049083613447c587750ee61f9c3f286ed0f22140425484b3096235a46ad85c507ae00ec1fd844319ae351c06c80d3186e317c01481710106025a764c54b1d913f5e0fc8f211e273c4c2fa4f919f22317a75ec1a305ea3af27c8c1a31f2211d40f685e91acd3d761e88f5c9fab081c6a34fd3826a1c143ab86290fc219e27e8c1e91f9f0b4409a42ed83460bb27b3c3cf0b4e3d9a7e3c6d71ad93ce674283a89d5f0f447e34005972e12a400282b5096e35a2127c24f1e7112f60348eae897312f425c4fcd879e0f9a7e5c19b03ad3e8e0cd85d11f453cce03281a305ea3cca7c8c26f04e23e42775c5d10336075c39387570f821f847754fc583463f127e4cd690d3e35b27e3c4d308013f161758ea49f87021c2944fc18b4a3d32176c5ed05d93efe30485289f7b181c30c4fbb8b761802099c0e502a604ca33ec16b0cf913761ec806709ba102a6b1c53f09891d3e2f08fb880931d3c6b185e10092103c7dcc3d900ba10227dac5dd0c013dce10f86008e9f357c024840f1ac6104c6ad85bb1a8e087c0698c5f0c0217747b946f38fca1bca33ec0370101132e3f6874f06990126265805d1ac6132c33e8d5f07a201246aa805900b632dc69f82d30bb605647da45978b2e18e27aec4d705ae3d727dbc3930309132e6b184cb1f430f642f0842d08113e5e0d18ea49f0f059404044cb9ac619f47c344c7898e145c2654797896200c428087930f2e1f9c3d287690fbe0f9c2bd867a9f0f3e1c6af4f8980aa3e827c3cd551f0e34fc7c485db00aa134416a8f971f153e1e0d1820f0bc607b47c38d469f2f1dec3d287df0cf6193c7cb4fb589a610043bc87c70e0604d27d9c68b09c93ec663f8f7182ba335a363c15719ad1b1626684d11ee2053a098c6c70d8a062a004c04f07a2134c20081310eee00243ed86f701793ebe1eb83f89f5b058466b4fab9efa10027d4c54102f93e9e2c386389f4b148c28f84de8e030ddc0bd457d8fca) (ReplayFast.packedGroup 6 0x1f72366c7c70e2118163e186048b071edc2c146cb8f6a160a289c7a30a251b263cf85128d8f1e6c28946798f42144a339c79d0a250d363a9834c8ce31d441a6429f8e7e0a7a005c6df0015189e371800a8b5f01547c742ff87b20bfa167c3d9059d13fe0d08f44836316bc0d844dd83f63bfa26cc3930db9116e1c88e8e88830f5c22d4235834a08d2206c6b30d91102e35986ca88131acc36641ed834607b20f5c1a303d50f6e1ed8440838f06840e341c5834207120e0c1a10381070e0d081c283d3068c0f443f587ae0fd21fdc3d707f5101e1ec840a8557069c15541bf834206fa1fbc3d707ed0fce1eb83f287cf17ac26e43b580ca1d321cfc0610dc10c6e3598ef283e301a475641ef87ae3b3a0ebc45907ed00261ae835905f100160028d5f0012013c0eb4135804e164c0f64131807610da03bc4a309bd012609b8026800b001409a80490ce23eb46aa40499a8e3f6c69f804903de351c0fc8d5500ee109c6ad840f000a05440268f7118fe04c406c81cb186e020c01683e7017a1bcc3b341ef809201dc2138d5b081e34fc2e8800502a23f6477e8c7f0f761f9c3b481ef1aaa0f9c0168c3701b2351a0f7cfad000901de69f800507b204d402c84070812136426d85950b0a179c6b38fad1aaa01dc0f9867d1f6101de02485d1000a05441ec813500b207bc62f80771ab6108477e8fd90f7631fc3f3803701d61da4477802680ef00141ec813500b22e5c01d83f709ce14fc2948cd7087e05747c68026800b01dc09a80591d7e01dc1ec813500b234fc20485e71ace00146aa839f03de075a0ecc0eb03b107be09a8169009217440cd8059009a098c0ea87270eae1f0477e8d5b0076020410d8d46800b04d403b8059009234fc2e885f1060607e418d804d18be07c418d8d3f00ee0f6409a8059080e3e4c02481f903de04d40b28c7f00ee0f6402c8407027610242c2859509b600ec27383f7004e10fc002431b9a7e01dc1ec813500b2101c7c9804903f210242c284cd0fb235ac7908eeb0e4e1c7421087570fca356c3cc87e10e92139c33c831b09521ae41d184ff1ada157c36b439f826a05a402c804903e6020433e803b006a31fc6ad8c370962335c210817112763ea447141f183e200ec01b8d5b18fe09be2108fd883e30204069822283df356c21081ee80ef04d40f88d3f0ce235541da816501d600dc2f780770092109c6ad85a7081e0f6402c87d9081a35ac26685cd04de17d436c87bd06321f1c15687951dae049a137c1f11a7e17bc1da813500b20f6401b81a301d6009c3ec840d09b609bc0f9862703da351c117839f01b20a3404685190ae23f1a338c20b1f89189e0d1813500b207cc7c243b583e234fc2f78049084e356c20783d9026a016463f84b10d8a1da43f387930dd907c602485d100ee109c6ad85a7081e04d40f787d91ad607c401b80eb0262013462f83b5099a001c25484af024e35a415682bf1aaa07e436c8318876b04d4075803707b20164206859503b302fc0134131826a1f646b581ef009217440cd85a71fae35546a380d301b2317c61b8083005a0ed426683e70ede1e9439287df03b219e413082630d7204c21f3c13501d600dc02485a7079e0f9a1dac0490ba2066c1ec813500b210342f38d6704c61c840ec41f1809217440cd8077084e356c2078c7f0d8a1dbc3d2872503e2076402681d683e30f6409a805900ee109c6ad840f079e1f646b580490ba231fc3cb84cd081a179c6b3826303af1b1c62f41cf8ba2066c78981d680ef01242138d5b081e0f6409a805905a2073c69f81a30bde3e5c75681f300ee1f642068d6b09b617347ec8c7f01d6009c0f880c90315073e2138d5b081e04d402485d10fb235ac16a8d5503de0ed40e78ecb1fb212a42578c7f1ad200dc0758f7e876b103c2138d5b009204d43ec8d6b03de0b546aa85d105a2169c02c86c70c4e31fc01b80eb1dbe133426d83b50bea1ef43e387950a0212a425787da876b0b4462f82d51aaa01242d381f30396351c06c818b186e0ed41ce83a101060ce448880bd055a0afc33886f51ad21f9c25787d10cc1189e09a87d91ad6103c2138d5b0092169c1e783d900b212c4362876f0ed21e943f387b70f2614042668673081a3dbc2f386271acd1b1e0698d4683df01242e8813502ca05a463f8d5503f23f6209ac1ef196e04d40258c5f00a6357c2f7826f9a8e097e02d81a3040e09bc0f64135826a1bdc0f7425984b20d4c12f4135996e04d40258c5f03de082c0d1805b00a6357c2f7870503d904d665b86c7196e07bc1278d6b09aa082c0d180091d4a0b4402d85ef03da09843958c5f1a8e036461b8083026a02f438187c70df11cae0f7870584de351a33bc4271d8507be65b86c70e5632dc69f8051009217440cd86771ad6135409a87030e0a1f1c3ab87230fc207640f786788e5732dc69f82db1ad619de33b872a8a0b3c34750850491df00dc02485a7079e00740428c37005a0f9e1f38f0d09521f6e7bf8d688eef0174758413380a2066c0998f5f1ec11dce2f58ec28e5732dc69f8051001201246aa877303f20b4c2078f630e461f1c3818159026a0f643954773996e00241ec80491aaa056437b8d3f033617440fc82d31ec21c9c3ab87990f823bf42fa8d5b0b42109c27384a90a021cae26684d505fe35aa37bcd47034600242f7805d040e))) (q (ReplayFast.packedGroup 6 0x3e320f2c1e51e753f1e1c386bc9f8b0c447854f8d8aa23e3239fc3370e7d3dc61be80a902f6040c0878e6f0a3201ac03c80271e463dc4069808c9f830ff426f4fb5893214ec2b84fab814a3eaa7d8c31107553eb60db82c49f57027401341e183c20bda7d1c6291d313e7e08b84c49f3b17a40f54f8586fa3e127ccc4990ae13e4e2aa85709f2312940784f8f818a09da7c6c6290d7d3e1629e8e6e9eff0cdc1e14f71815205ec12d8255021e170c0e24f6f836e0b1a7b3c4a309c13d96054817a9ec710ec23d4f61822e0b227afc62b1d313d7619b83ca9d333a6435f47d18bca1f421c7c38f064a0f0a7a5c5571ce10d3614c81cb069a1cec1334ed58d5e19d414c8ed49e930e3c19283c69d5f0e747574f458f1611da78ec5511e2710ec77b4f038c5e1afa77fc0f902e53bde35f878b08f53bce1ae82569dd7128c2604ee386b2095a770c11d02fd3b5e33c87f49dab1d543604ed18cea1af2767c6d51d593b062a985729d7f0db4299809502ef03fc0bb4eaf818e3d02756c5390ae53aa614983ca9d4b114c73f81769d43031c13e4e8f9d263ed239ec73d0f1d39fe371870c9ce717ac7dc4e6f81520602735c255045a1862730c38f063a3982733c043037d39360ed82769c9316f40e04e3f8a7a0602718c5bd1c4300e40e14725885a1c92668ccd705663342700c03319ae1c647864ddb80be399a6c8c5db03a935be2ad81889adb19c439b826a9ad7018c22e47ad896a1eb26b4c5d10be9359e2e88efc8b2f3c740ea45918b22165a6a3c5c91a8d085e021821685af16d416b4d658ab6062a6afc06505d63e6a6adc0430b8e0b0c0e2404180820fd226dc4db1d6135562e4804707f535263ad83ac846b183411a4d47808e3eba217c5bb085e075a25fc045097d075e02081d6842f085c2de8d3f8576071266bc2b319ad34be033871a99af16cc0d947698b6a1da2668cee3063117562ea81d4996f0bf416989de995b17843004c7f80b60202637c05105a63f2a3f6c033082a1fb40d94c5f85420e5c17d4c538b0a3b0a61bc0ad08c504ee09d80f092bb01640b480808e87086401c805b0e8523be2de81c28fdb1c4c3dd8f4c8ee300cc2da879705621dc437381b2812f025c6ed479789623f323a1c5e30b7a3e6c0f681c50a06070a378c5c903891b361ba83c30d8b0d6412d43f98b92070a04bc0df01a631bc71f87ed0f2e32b40698c6f01be036471f8d2f18a605740b8856708da38c436280970de21b340cb40978f2e32b406c8c530052034c63780831a5e05c406f8e3f0e8623bc1fc80971c42110c01d81ef0f4a0fd46b78e491f5207dc4ae4b978492070a0a9c1530ef31f9426986fb8df61de23a1c8ef0f2e32b40f9821f043608447248e011ade174426e8ed10e852e5601c81be9727174449dc4dd0b523b52477c8ef081e108c20b8e490e9e38c23cbc0d318de00dc3cb8cd102ca24ec71880df08da38fa49dc05901a631bc69780df01b238fc62986c5010207cc10f8207043608441498e491b2238046b78423009a17440b085a900561d0c49681cf0f760c14492c71303651b1671f80d318de103c213842d1c921b143f647979a5e1e5c477c0df1c7d1e5e3cb8e4901a631bc2368e310fd301747d0479781a631bc0ab84230f2e11b471847978fd212040698c6f0f2e1fb66c8879908de39323cbc05d0f2e109c3624797839204b401b867d01021e5c70047e9825a081c10d807900fa364417e8e0105a624923f3c39906c51e5e17e87968e8708446b785a90be91b1671f8e210d8a376c2d385d10bea1eec753875301b2314a16bc0331f9a06cc25482d68d8b07cc0fb81f91bb635bc70080391a5e1b1465682bb01b2034c0df8c5318de08dc0168083088e1d4c754809888d31d0c16f446388c6146423447e580a63aba3f1c2310b3d1be636686f88fc3163c30c47df87260f223eec66b09811f6e2ee8f9487f300c4041844707f11f4674a868e8f9f0d4c0c047b38aee3ca20fec05103f91b162b3815d0f661b123e3c5e71d611f0e1d087c18aba062a3decea107c51ede75387bb1df91ed608680f08f5f16942fa4753805a1d4a3d6c5b11f991e9601d85bb07ed1e8e0c28399073a07a23d0c37702fd1e7e15180f08f3b1a8426247278e4e35023cdc51f0ae11e66103805b0df91e5e16981f900f2277a3cac3f707ea1714262478d8aae061a25fc4bf1cdd1e0e02e8ec48e4b017439247818aba06323bdc43f01191dbe5c885288ed3111c1f247658b6e18023abc0591d891d4e2238f0285830b0426047518b820fda3a6c09b004d1d061cc8f408e7f1b541e5472b8da215d2394c53d02f91c9e6a481f91a791bf613885e903d9002e37e800a880f17bc20347258bc2101a390c48d1cd51c760d18ec083af0f5c0eb47118bba3dca2bcc0510af1194e1eb86528977066425d470f890a3bda0b9c16d02e506be0cc81ae836706640d9417582da05d20bbc16d02ed0f8e1e783e287d30f3c1f44705860a39ca200c3d1080107560cd81d483a7066c0e946bb8d5e1aea360c6af0d811af635786bc8d7f1abc35f46c588421b12381c7650e1d19e63d786788def1ebc3d646f38f5e1e32313c7a50c4d1bb63d2877a8dc71f3c3c146e18fc61ca2302c7e90c0919ce3f486728ce31fa433846df8fd21e02363c7ed0d8d1b763f68740853f1f1c14f46d98f8e) (q (ReplayFast.packedGroup 6 0x350411e8c3aa1c70b1487181c28d8319d436050ef894614fc1f584c0a1db163c30d50eb8292051401350419db2019413b4f9b8d6a410276cc27d04ee17a47cd42358a7e3b62044c089046943a60e58c80a1cf396c872c369075d42be1cc90aea1c70b142e382c8a1c30e6417c41e1873207823f3c2a10fcd1cc601b812284871cc4121505f871a1cd482f50df844e08fa86ec6d320e9436e36b8cf89fe70e347f950d98726062a86bc53f08bd43562ad814d0319434e0fd8d7880c3018417d479786621e5a868c2290506095a771c5351dc53bde2a88ef6a19f14d41b58ee381f605ca1e2cee3078943362c985990c69432e1c983c6a19317a431b4ce58396339215cc2b90c69431e34c907aa18b18a469b42b98d6e181c15c50c385420bda860c12f196542fe0c4805f031542f61bc8119015e05ea66ec03702f5315e66e8c5704c633ca85dcbe1182a07ec5d040618bda01840f650b985421a1417c50b78c56427636b909ca16b01640a750b380b63e6a0f0c14903c142c62578deca15f1a2c0a682faa15b0ebc855c7591cc63c0a0f3c2a1037a140c35a81e6a1530e0c18683aca14f0dac72f50a5a01e2522851c26506920b72850c7170cc11c762ae83a10e39425684a8ad89ceb157418d905b0312062c312866f025a02dc73a468d8d1a1b3a4b7c36b06d225ba84fc54f20b9427631d8d3683cf0a8428183970d6e079a84dc66b022e0b2a84cc5e50d1d425e1ac825ca12b27fc0e58a8c9e0715447815079a0f21fda845c1a7210919a635b908a837b0de40de8669058d417e82f8266809304f40245077874241da849c1371f21032e1518e7a8193032c0645091839635f2398c7310e191bce3798760a11f1574738508d8212046401347c19d0a0eba38ec71d00c21f027d3c5851f4d422e11683628fc70d741a987e2a1130d741a982c6819303240135087820a009a740c1891d02053a842c2a3004d1f8e74587e306c523be01f88ee94bf0e141c18a5ea0830a941b142b986f20ae26c6d0411b19420e00e814e8eef1ddc21b508180b607a283fd05b1fbe0c6a83ec1bb04b10ae612b82b906c541ee2ae83a10d9d18ce319859ea0cb150483250798dd60eb283bc0b70f8141d6342905a9dc31bac1d74281873a0a025cbc03f172d1a261bd8ee08cff045c26341e78b3e19fc0f382f88cff19fc344859ea0e70dec0bf4f5f871a3d7a7b8d0611ee13b263578ec8820300bc0804f7d8bb63df273fc3711cfd1fb62da87eca0bb0e34781411d8a820472824c39320b9406e2d990489edf064480d4eff86de3bfa6b3c1f91acd1e5e1bc8f6e8ed300ac3b446b180621e5a302c6b10c090a7e0cf829ea0230dc48084ed187163b4281cc2092071364602a8d9083bb0a2c0ee47ad80621eb226dc5e709b539be1be8e6e9dc31504770507187263d02837c37707610fe602383f89c63086471847a588661e92203c069080d13fe02384fea0db0e4c804506b8a5e41a62488568a02314dc80850678a6e0eb474290109f47152c2468fa2a0cb05fc0c080851d693b462a78ed0a0c715541cd840a823b047433584c4a0c302a47f0505f9cc61afc35d850d00530b64265400b810600a4005505d85220f22726c3971c99416e2ae83a10815144e21d85330a253e7e3358f9ea0b304fc1cc82f6a0af0d741a881b704ad3bce1bc8ef3058d41562a181808f030e843c042e38c5e29d2125c0390422092a170c2e306820b82080c4b3056e040216bcea70e260b5a829c43100760202828c4330e9d413e01985b51f99413602c80eb02ca053a7bec7e51efa31ba825c5e70c69412615b81b28e3316d438c4f1b815a186238cc0330e31165e2ed80550c7a165a102c20504a53c1600d8f1a8e330f9438c8f04a08f09840ea50458b4e0f92129c03f04a5410e023824a84a7170c12981c2995b16dc6564fdf8bca18e2125c24b1fbd084e2de82130c0141060fb8004a07f1cc43af400b8016040281ec68309bd40a62e0803b086240a281dc58b0b32187281cc5e30ec940de03d8600a06b109c6b550339dda0eca818c5dd0c6940be0228f4ea05b181c78a502b8b9a17d2814c45707ed409e2c78620a04b0b544e950238bc607b237dc4d10df63e2a810c11d02260ce2808c09502e939fe242852f012a05d473f9010a03f17042df84c0a03b0e0c16e83ad0e8a1d72045c5410116021429483550301406e2988efea033051c0a58026a02f152c357816d0a6219ca80ac4a30985404e117827ca02314bc229500f8732156c0a68188a01b0e6409f8184a017156c0a08186a013156c0a08188a00f0e343178e6ca00b0e640a48184a00718241ed4f8f82220b2a0eec353069e07747c7427f8d061564205427b84fe0d6413d500182263ea27f0c37b1fc13ffe0ed82fc9ffb10ec76b4ffb8c2a3f227fcc6151fef121c7e44ff58a7a39e27f9c62f04d53fc61d58e5b0d793fbe055817c83d717b40f54fed894e03c27f5c373065a0f1a7f4c06103d13f9e1138615012a090a7f2c2270396099a7f1c391051a0f0a7f0c11102f53a662488e989fbf170c0e14fdd84d61cf423d4f2d9e5a1b027edc32f078d3aa619a8ea89fb3170c0e04ec18a723b027ebc38b1f193a8e0558ea29fab14bc30a849108a53f4e11382429fa315547e7c6d10ae5114e21d84529f930e1c31485511d313cee1d587591cc6) (ReplayFast.packedGroup 6 0x17ec2de85bb0bfa06f418881ad035216ec2db85bd0b421a6c34986971c0e37b47018da51f9a1dac3b687c50fa619742c08617089611148de80dd189906f62d08aa51f1e27d418581bd15953e3e7038ded1ab242c4019857b0dca3f320dec66f0d161a141508b091f1e2c3c0de854f062e0e1c7418ff09f1f0b2c150893d161e03cc0de8f8f070e458c4d487c11e962c328e5ceaf0c711f0672b81930f81472615081bca38f1c2c8e2c7a90765470629d8fd0a36716ec2db86971ef546a629d8572a16342c470343c788263ee46f943c58d2e1a4c34d85fb0b7a16dc2dd91b3238246e42ba8b0d079646e41e28a3501b2118c1e38b01154a12448d451c38926123c58c51c1a37215d41e283cb078e036423191c30926001472091c1237a285a8e1ca49156a2c640d4848f0009470630a81a915563dec86b8ab509ea2aba8a7c377229d39462918519098115be29c84c10a3a15ba71ece3d095e3852711ce231ca11ef63de8500a1af14fc260852321ae037423351bf8a7e13027bdc4991ef50f1614883c4836b001470c8e47237a00cc25781b507d146f60028e47056637ea8ddc1611a4546e606f83caa36f101c8dac68b1f2d14162578504878b0dd41e24e23895e388a1e3c373231a0f1a8d9c6930d2e17f42dd85fb13ea46cc8da88f1203e27ec275906d13f946d627c84f313f627f429c8eeaa03f14e480f51b393ea27fc27784fb13fa41b447851b18e2e15ea7bdc53b1ef615ba80fc4c10a3a15ca6b0cd61082635727dfd01f0c321adc7df412f853204ba7b0c2a1063e3d828d7c48d0c520ecc32587cd0f5546b61c38f3aa3570c141d551a9835200128d3c5f7086d1d5635782270eaa41728d2c36f02e542e619090b8914b0dac4525093820e424a781c38d1e05406e017901aa0930dd48244f6f86de3dba26dc06709b503a602a80e8869b0e241a641d980be07624f4c38b14ad27964f284ef13d145ce33583ef22e613128d1c387070a0e0c53151a195c613ec49b519f897e0b1284dc53110813ece1b881748287050c7d948a795ca13bc57c48a586e228aa09dc13b114e13a445248bf8666426a09dc4ef09ea22fa09ac1a302690416082813aa33b1ea42b4519b89d22b828ccc5ef0b3d465e542919589d22a224fccaf109d22bda4f8c9f913e213a44f949f989ea13bc4fc519386d63bba8c8c37102e5463e2258ce8a31b0d5c1a782c69ddb3bb419d4c2f889630ba8c2c1a12309462e1c38ec89e3f0dcc78f42a3894a0a8a8c4d08d02fd461e1b58174a30b069412b46218b86188209dc4a70275460e27b8a86a303460449884f115d9460627b84e9126545fe8bf894709e22c728bfc4f709d2252a8bec4f7164545ee298852f0a5a26b2833c37120cd45e61bd908b05920b1c0d0908c8f6b029c01342a385461ed28bbc58d0b36188209dc2a30275409e2c29026a2eb14c429789b0a2e704340135171a0f60e848b7c3e7031145b6298852d13651b3e1a786cea10f00f4843516b8e1640428b4c5c107e5459e01b9087010145962258a2ea2c70dac1b48970a2c30504270515f86d221aa8aec52f15d542161bd8e8b210a0d8a82ac0ab20a9456e51a84fb11f94566297852d1629455e28b80f0a107005484146658a8239ba32fc6650cbd45568088e8521c93f6611382669ea30fe47ec8f5108c51f7e0d48d52848b09143ef5153853244e28a8cf511cce05ea8a7c5410301453619381db00123932865c4ff038e170c22f42f385e60d8a83ac541098519661d0907504fe053a179c2f30cb1091682d837721960e842ae818905de42fc3e1831b0d6619641b18089048a05ec13f8ede8cb303b432c82aaa29718b46f1417786de14d40bb514986d23cea8a3c0b7201942ae85583aaa28b16fc33640b18a86043c05851438ec63b42789c38b0aa218a478951419cd209a289fc66b1ec13b561138ed48d830e2c36040b1816205f289ec7592277398c88146578bd6195a89cc22706da19c23efc3770fbd44de58c8615149144d621e8fdea2672e04265513182ce0622897c5c30c3144b66788cf30c8233ba895c6831ed544a634286cea0f30c2416f450d84d63f7439b850d0ce13cb61c3907885cb0e2c79682e4a03b0a6480e51278986131433383f6a1e70e742ca859b0c6a43ca80ec305203944962ca859b0c69448e1b583ae8d83153c360512186ce397a88fc3131e723bfa88ec1a10346088a88dc31315f54466546862b055f18ec6f1429786920a5c1574f7f87263dfa88bc6290c5a2a3a097c12f1e5d445619382f88d1b0e6c34651138bc2167a888c62d08f543561cc90d4a21f397c547510d87361a14205c6d308150996113838504ca19c40e4829720b109d61b1808984ea022276ac3890c56153c76a42af85f20724133423f86920abc11f4f2f871619d47978ed080c3403409f806120b109b612a85c300720712134c26d068609a2885c5bd04b1442687c85231de118c633386650c61441e1b7853501fe05ca882c03702411bc62ef868e8cc7011c378465f8cce167a2bdc6630af6197a881c3871f1918ce1b482408c6318c4319510187e2047c75950ff8a7e119c29184c8a1c7438c01c82c4a1fb0e0c1d445b98b7a16e416550fb894643e61f58eb283cb10e423341498292079287bc5bf0c3543d6032827aa0f341e435f50f3834a068c13c50f19b3a)))) (q (q (ReplayFast.packedGroup 6 0xf648cc47178d6618d238acaf90c5e29aa176c6b70d660bb2372c64517950bd635a86b30bda0bd434746939d3a35a2345c6b70d6a0f64889427384e618ea33dc62914f1185e35990cc87cb112c1f245818d6e0b4e359904a842b19d45ef8bb305a62dea108c41b17a9074e210842317c9071e1f181c703a6160410881d788422ef20e3c3610422185c0e9840f00721724273821507ce160410c835508462f0481481d704b63ba40e346178422074c30b85808cbb1a1c26f45ab8a420d6c2d5461788362efa2d7c41b08422f8a2d5c0d50315160610c82111785074e10c821103a62f0a2bdc42b059d0f8e290835b0311074e0f98203042208540e9858085872eac02a8bf083a718f41ad835f174a2eec2e881fd16de15ec3dd8ea707c60be45e782d51e4216bc0e9804d177e2d0c35982c3177a109c81a8acd0c5e2f2a161c001007209bc7658f0d16ae12a45e682c302ca3cda1f1c63d177615ec3dd8ea703fa2dbc78486b70a4e148428d81a10b562efc1ec85eb07ce195c2bc842b0b86171c5de8bc1178a0f8c5e645ab8d6636442d783c704c20b442668f77179611d42358b4301aa2f022bdc1a10af5160610a8211040608640f981a10f722f0c5d28bbb0af715ec5e785d10f5e2f3435b8d67177a3de43298bc50bca40a42becbcb0c8a2f022bdc5d10bea3de42d38bc5177a15e48148bc11f1219145df85e7179515e635b86b503420f5c2e4859e87c716ac257844507c510be25785b10cc110a626885d70cf5102e19f826a87d318ac76441ad835a16021f0c39508150c662ab8393031107b60fa8f7c83570de473d86690c71014602c80371f0d000e34b81ab0006087c1078d8080071a5c0d583e10006087c6da40038d2e06ac1f0840f00060f9c10f857e800706ac001821900a1000e34b8693040a06ac1f0869b0006104c71a84291c8d014634b820503560f8420981f3095e01446b08cc905660c62028c40f0bbe3ee2001c1f3081e12040f68219041e1c941f384cd085e10747128d5d07d233143a482d300a205642be800319a110be20e8d8887c310bc0d58697043e0f846e7431982b20c621f0c6970356087c20b857a86330b4c18c874907c218f42bc43e18e961d24792863d07c110be21781ab0d2e087c62381ab0432087c34b86170056354a30bc7a5088640a40d5821f0d2e1a4c10281f30c2e379466b87150dde377411e80d50132020c63346178356086410f86971aa517ee77d85ae8357103c0d585818bbe18020f6c1ed1c561074708457f9b86104c6da41ed87fa105c0f6457ba0a2370a2b7c1f51b010816102869b0d2e06ac2ef856f086618022b7c21f1b490f1612483f8840b0f1434b86930d3642c46f68e070356177c6d282051bf613f621a8f72840b081426687251be611b40698c68840b16c42bd8df3040a15bc27e42058b621e4c3c88ea71e120f8c78683c7088a111c0198d851c0631341028d588af7087c21683e7195a330470184450f7a055c681456f8ace340a1e3c5db1e310f1634d86971bda177c20783c683570f140d581ad0b761a5c2b780df03d915be20e84171c2107b670c84131c5506ae1e281ab035a16ec2de869b0d261a5c6b08db5082637cc0f68e3487d337b47128d5d198a36240ac82d305660c621f0c6610afe31ba1e2c5df0bf63ee20f6c033095e0acc8d88cd6836b1c5c0d941ab836a16ec2db81ab03da036423141ed81be06d20d5c1ab036a0f1457580df035a123c0d581b507c20f142fe85bb0b6e16f42fd85df0d2e00140fa83e9050e03642ba8afb2342390403581ed1872112c6c343e99456185472043e1835a0f142dd85b70d36037c06c83e108c62baa1f0c48f1bee37ac22580d9189106d634d86971b4a06ac0d683c50b7616dc2de869b0d261a5c0da8a2b1de62a7c1838ac30d162bdc27584ef15e2407c57d41b58b7a16ec0d683c5035606d454f81a9060e350c56184130d161c946a241b58d361a4c2de918d21120b2c0d581ad078a17f42dd85b70bf600dc0da8081117e2bc41f084f515d646cc57d43e18c2a0f846d641b580ae017402c805b04ee430c5378ac3039635dc2098d74835706b42de869b0d2e06ac0da83e91b4a0c441858317142e288447e88bf0d1628fc2758a4487d306d40d685bb0b6e16f434b825901b636d420e8dce836b037c34b86930d3617ec2de85b70b7606b40d5856f0b4230dc06c83e90aea15ec188830b036a2ad48e48ad8836b124c6278e19089606d22bdc57b1632123c6f5844b189115ee2498dfa8adf037c2b78a3f09ea15d4524456f8ade292424991bd22b622fc50b41ab835a16ec2db85bd0d261a5c2c0861703560fa430a823d0cba15ec24980df01b2313a32ecf7b203e2c522bdcb2121ae2c621f4c0df01b215d423191c31c8106ae0d685fd0b7616dc2d0869b0d261a5c0d58dad1b3a104c0fa8dbb1af646d439241ab835606a430a823d0cba0fa420e8db487d3372c6d483e90dca15ea32ec65d01b630f232ec3e90eda1f4c2bd80db1885185e30b8d528853017421446179aba107406f80048b0306b42dd85b70d261a5c71185811bca12bc6da4581846e037c06c857508c613d489b41bd9b4212bc6ca41ad878a17ec57185fd0bf627d434b86930d3617ec2de85bb0bfa06f418890b10d2e1a4c34d85fb0b7a16ec2fe81bd0622356434b86930d36) (q (ReplayFast.packedGroup 6 0x198c156800b04e6117a2d5c03f0b92139c2408d550eda038c00584b3179a09ce1e68bbf17762e941398bce88bf2f342d28bbf174a2f3c129c0550273193c7c58f270cc1038e01f80e30866071c1e28c0f20862f0a071c45f090200fc0e38663008e351c09c8253177e16ac08b808100ae2d1c07145ab86aa0d7c33582c884a700fc6a381ef038e172429283cd04a5117e01f83df084e1e421e2c1c7007e0fe4307836106aa0f1412d845f019a2d1a22fc1c7007e0fe4307836106aa0f1412d845f019a038a22fc1c7007e0fe4307836106aa0f1412d845f0b562fda22fc1c7007e0fe4213845e8b570f1430781c7007e0fe41b0835504b600fc2d5842708de03345a445ab838e00fc1fc845f815a07ba071c46d01c50f1601f84810eda35540e383c50272198c1eb83610a4e146c29281a101a601b4046917285a7071c774866284e707e47c442538f5e358a124c7af098901a63208bf6807f00fc129868b177e094c01f868b00d2120422f86b70d662cc45fa86430491094e034803f04a62fcc2d6864717e9094e12982730b5616b435b82d3182d16b6034848108be21422d5c64500d109ce12980690902117c6078b311785094e1ec80690902117c35b86b50a3614940d0825304e62f9c60884450bce167c2e38c13098212bc24085210a362e142b8856716250aee6b5818a84e7191c03442538c8601a62d58068849340c45fb419b8f6e3c32034c6b708be17dc01f8bf10d1630044f7806917ae00fc5f8868b1802094c5f285a700161adc35985e70c2e18dc5e0824904e22ccc5d5869307c901a601f8bf10d1630040e3819b175601a43208c070dfa2f020cdc03f17e209cc6048be503361a2c60086b30c8216b20cdc68b180217440cd85a7079e0f6400581c70d6e149c35a85210a36068432b87af0b3e302c5af85e70c9e1eb43018c0684e700fc5f8868b18020f6435b86b50342171c2cf85e713dd094e22f82bb166609cc60182530e96302230bc1f917821e645d542738d6e1882129cbe50896196c5f2851b0a4a13042578b14807f071c2d5845f04e62c844778253166600fc0e18bc10d66033c5a584750b5b3a4c60342bb81b22f02129c5ab08be094c30b82730b5a300438b8b2111de300c0e386b70d662cd473382bb17ae07e45d58bc10c821ef46034b358896302428d852516be132425a8b1496432cc45e049ef8c82301a477c2730b5623bc4f78b3291df09cc2d58c03046e185c2d68c010b4e002c1b08355011e00b422583e504b61dac37780d316862d2a38bc6b70d662f045988c030c82301c3de8bab03f21c5a3a5c5c7038e388238bc3cd17ad16b62d5845f0b7a1d2c2de82730c2e16ac1fe800b038e1adc35a81a118061c5c2cf85df0bc6302c16185ad166623bc4f7c249178116b62d683e511771d9c7848f8a8e2f09cc2d58c030e2e301c30b85bd08be071c35989ef172e2ccc2258629117527be1398b208e2f1adc2ee871684e71adc3598b3520622cd44f78bc30d6609cc59c49ef969a16ac22f88510c8e034c4f74b4d8b56117c428864717892d1e35b836106b61acc31a863b0bd209da59cc46d16992cd623585ab0c2e117c59a8c11179616f44288c17088a16b400581c7172e2ce401683e50ed61bbc0e385bd172e2ce429385210a361494718823701a63b4c5a1c08301312cd623585ab08be21443238c1696631adc2e18eda8c2f16ac5f2846d168e034c5de42538b56094c22f86b70c2e44bc5f446178b56094c5f286170c8e2f9a30bc5bd0b56094c5f286b70d6a06843218beb0bba185c2cf4b218b562f022fbd12f1805094e12985ab178217dc06c8b328bef094c2d5845f10a2300c22585f687cb00b41f248518d6e44ba129c5ab08be17dc222844704a62142566c46b182d094e0e385bd159a094c5cb8bc4959b16f435b8619166d29e6290835b00a206224f7c46d169d21460e385ab07fa002c53c45f7838e16ac22f8851001627bc1fe86b70d6a068421b85bd0bed29e621b89f48ef3057c2688e9f0df5001e26880070df505660ac87788fa70b44266904c8f8b1adc35987bd84e243223d7c0431a7d06fe1b08355037d17de2fb859e8e971adc30c445f838e149c28d846104a6117a0e9c0d7031506fe06d80df04b504e63b681ee81c711ac5a8400b86b6002c02b852100b20632005c1d300160f5c2d5874a80170d84293800b0f7a036c06a808c8017071c01c840f010205440e9836106aa0d6c1af85250342009c07187af0f7a036c06a81bf055a459c07881690272438c76c825b210240a43e28ba916622d245f18b5d033601341e7800a8f8b104c5de47bd881e071c01c808103a6146c292874b0cc63e7c6a347af83a6103c293851b0496037c06c846503de1d2e3a5841d08262fc23a5cbe3082e2f920e9c40f0a4e146c3a587910f5e092c06f80d908ca07bc0e947af881e071c01c805d01020f641b0852703421ebc06d80d5011a009c0df81050f0506fe0e3836106aa06fc0e285c304b51ebe3a58bbd081e1d2c3c885790bce15f23c8c68b17ce07bc5e180df0edb071c293851b20860f14232474b8842103c02e8c53038e1a2c207805d00720f640d08749038a2eb43a5841d18011d2e0cd82ad010205441e783610a4e035406d8b4d166a0234026802722ce038c5b0800b8962002a345c1a10b7a1a2a3a4c6b70d6a) (ReplayFast.packedGroup 6 0xe343aa4007800e037c009413586e612b2009c0070bf6125c3db85990b16186c30588d305a61d2c46c86291bb1001e2fd807b0c16234c1698007026a004c06c860b11a63a8c3a585930322123442186291b91164e3a588290c5212346e441c387261d2c2c980c704fa3edc13d83531abe0f0a09ac60b11a6123400380130e960f6468a8d2508ea31640678cec80270f5c3de8462800f182c46980071076001c2c9858b00261804432903b0026087c6e3402188ea31aa009c5990b16187443280071c6e371c1ec8e2907ae385420a858b004a006c0098021051a0a4c09a81c31b1a213a432c0070056219430a88a0800f0f5c1ec84370b32162c30e88b7081e0f641eb8e31000a1edc4778e291c2a1a8c34e86970b6a37dc71e80972376001a477c5990b16187447749ef8c2a3d7a477c7b71c8122de305848d11a522560058b8f095e2e723c8c3610f2122466b981f71b3521be30588d290a3031c86a483b890a1224450483387163b2240ec0c71d7920260638ed88ff7111c2228c308f7b16642c5861a8f6f21bc30a88b68f5b341c6178d228f23002c12b47799c3238ac20a8e388edb185473f474b8b32164c37e86348aff0a142bf472386ee0f0a37ec60b11a60b4e16986fd104613c44654717818e1f0a37ec02b00f622b21eec02b115a0f74188833b0eb61d8438586f71cae41ac07990f9116d1b961ff84768db345ac3d44693874209fa33fc39b0aba062482d82ef0795198e335867e8227044c331462187b20f743104127804a004c1be812684eb0aac13a412781521994093817a88a7121c229468ba2761c220c1c5430156060a331c3d707ba41d232dc3a12011195e2a18fee8c43156c8b046179d0a05ca238c61720921fec238883a8c2f185c40e818f2092225230bc1930322412440444ad87263f6a238c19510650866188833a82870e6c85c411d891a15a208bc6d70d4d0446015855f07b222b444d8117118a13dc2748823119601fc19982d30286216c448830b023a210408882190dae326210cc3d909ee208c27488cb0286224401588ad00fe216c18583d7096233ea08ec4e911960b4c46c83870a961abc1ec84f71046050c448802b115a01fc42d830b0a5a0f5c0b6836b21fa1d643ad8e630e161afc72b84ad09621b1c2388de8822f0f641eb83dd0cd61f7408e84c70a2a210407981171cae208c38484f11cc6232c16984df11b219bc2a58fc6838b08640e2460b8c161cac24d85fa8c17182c0158617086a22b230bcf3f11b218a42fd85750b32164c31a88b7090e349479e884100f6208c0c786d51135182e1ec83d70bf6126c21b46038da2472c18d45fb805622b22fbc3931ac916b66dd8d45047a30fa2d5c2190c0115fe1c88f108057185c20b8603005617dc1eb840f0c1636a2214c2d5056617ea015c6170836180c2bf840f0b26162c1eb80df01b616ac6d584290d3a058434b8db1187a36cc30081f30432083c6a18d75005616b22d5c0df0c2e106c30183d70b56037c1eb8d948b5716ac6d546178c06185c1ec83d701be369a30bc3d70c060f6420785f70c16369a301c603083a1084209840f07b2182c06f8e268c17164c2c58f728c0715fc2098421083a182c20785930b160f643018db701b605846dc8c3f005a180434e81f30432083c34b8dbf1a8a35dc2d68dc08c170f642148d168c07108420983d91b2e36e42d5c2210b5515fe2bf85ab07ae180a2bfc3d907ae15fc10f86038c06104c20d8e1e8c070f641eb8e11084238ba2fbc3d907ae17dc70584231c1117de20d84171c25177e82386368baf1a4418d45c7873a40222d6c2d519a116ae20785930b161802169c55905a515e636990488853103c2c9858b07b210a42bc8d1f0c021a740f980030d46346c68e8cfd0c9e086466a82b3036915e62098429881e164c2c583d907ae344c68286010d3a07cc00186a31a1e344467d864f0bae083c66f805505aa3f2c39186d9085110be24d8f28836f0a3c0db825885a70f641ee903c85870e1c1d642bd8892342a139c6070c1609f20e3c5e31f7506d62d98033036a10ba0dfc1bf1962135468e41bf89a613446594139827231d42578c78827312cc2588d0e81c711b462e403f80663f32005c03f01c606fc00584a905a5002e0df80e3057a2f5c01f85790b96071c33182ad001614841ad835f0a4a04e4600868b0bbe178c5f88c0b09be0be40ac877916ea41345af4139837e038c15e8bd7007e15e400581c70272356c5af815f04e6301c2f385e90bca2fc416186fb181509ce07181bf1782038c0df81c7007e410c3208c02827306fc071803f0af2071c33182ad001630242d2813904e50af607181bf038e00fc33185c90a36149415e87af098a0b4a09cc5e70bd217945f882c30272302a0dfc1c7007e0fe481481be878b17b435442d39aaa1db45e04273980e19046019043178109263208c1a81c7038c0e3803f049215e42f285eb078a09cc82186e484e72b345fa4249849209cc07185f105a600fa1e6cba503f22eea124c273007e17240e3851b0a4a0f34124427381c6120401f85c907ae1adc35a8d550eda09cc78a86e489cf15c436b445f977e13445e74273890200fc6aa876d01c61b9401f85c90af217942408d550eda038c2f881c704e616ac5ab8d5b0f5e1aa2139c03f0b92139c2bc85e5090235543b680e3038e))) (q (q (ReplayFast.packedGroup 6 0x93c5d2820b00b609e4175824884f3082c02d80d50f4509be7b68bbe849f09bc0fb85d1049e0ed42fa87b904f23c2435b8581177e165c1e385e508bd09e61da81c906c20d6c3598bcb04f204ca1dac41b08422efc5de858120522f2c3208bc483a7074c074426f80162e2c0e9c52106b6074a127c69f04dd03a61da805303aa093c074852106b6062c069857c876b0754176c52106b62f0c15dc0d30315093689c875a81d309345e18bc1084609345e1800b171616a45d281f70ba214841ad869f0d3217d45e68bcf0f761ee4389863d20363da45ab8b6f01d6059c02c80e905762efa137c00b0b5216945ce424f85da0754127857d1785093e029824d8a42146c35983c109cd08865e1821d978210645df420d8a3614943ca41fd80160d841aa82550ac21e420eac6a300a5071e3168629151504ce316867a80a7002c5d081fd02662ffc1378c1500a6071c5b5820d17de16d420986b10ece3c2410e8bb503aa0f1a10ec1fd02662ffc1378c1500a6071c5b5820d17de104c25885250a36130c1da8449049e2df41eb8b02841b09bc60a85bb00a6071c0fe851b0a4a00ec3ce8fae80a709bc60a813317fe07f4290852500a61a6c0ea84df041a104c5f7822100762572106cb7d184a0d6c1af86cd176a0c0411082db13c1014e1378c1502662ffc0fe805303ab1a6c2688c2480a709bc60a813317fe07f4203820d183e174c029877d049a11245da805503aa2f4410e86b30c5e27da224c5210a4a0ed42704053878e10045da8053076a2df2106c26f182a04cc5ff81fd13ea177435b86b3041a2ed42ed8055078e1df412685de880f09bc60a81fd13e608745e8426f82662ffc29086b30a4a106c1378c1f080e309426f84d10c522c2a203c1fd00162e8422481f7080d11261378c1f02662ffc0fe841b0b9e002c5d085a90d2a17d461187bb0f721c4c784901b0fca11d45b58b7d16a6059c075805f01d2101e1278bb484df04cc5ff81fd04de2ed4127813317fe106c2908525184a137c168c4d1161109be20d800b174216a40fb805504de30948158f751f1509be02a800b174207dc20d85cf0b5235a40e787b905a23c24224424990124202099c00b174204cc1248c1503ee1d2a124c133038e2dac0fe800b17420d5428d835f0a4a17843508c23059a0adc1248bef099212d45574249800e2dac0058ba118460adc1af8355059a1adc35a851b0a4a16ec2cf84c509662202099c74d184a14841ad835f0a4a04cc5f7824916fa138c26a8407176a0c0416d8ac908421c9460a424982661d3461282491a5e3052124c00b17422fbc2da803303fa1ad42e68421033609bc77e8c2316d61eec15f80eb02ce3a9c16b803f007a12a48a2862082671d3412485ef0bc21ed46128c15176a2df426a82db02661bf435242498e9a30940058ba10a4214943d78c150b52092481587b90c7a1ed45be84e31ed2101c5da47b583fa00ec4ae821b17a109263d78c150846303402e82488f5f1adc35a85bb1e0a3b0a3a6c52106b645ba3a5cf6d17691bf625f8b6a83fb07f45e846cd800e068c35b86b50836104c60a8bef0bc616ec2cf44498bca1ad4359868f099a100420d80031829092622e90290492307a0fec0df17c2002c3668449217630543558c0d03fa2ed43cc8645183d07f60058ba10b5217442fa87bb0f721c4c31e84dd03fa2dac5be80eb00b20f9c0b280e917fd11263668be100162e8410f8449176a07d44fa444981b240e422446cd981a1b3420e8bee8d9b3034366821f0a4e146c3d2841717fe32b406c84648d9b108c60a41c783e6002c5d086cd17c242ec0fa8bb517a240e406c81c701be11245f7841d18191b360f98bd10cfa017406f805717fe30342368b528c432fbc60d800b17420d8429383550a362cfc12e8467047a4592224cc1b181a002c5d083610a4e0d5428d8465167e0974224823d145d182e1ae8353058912b6003809f0f6911c600380a30e990f7600380370277009c04d8120824f463c6144111a3020442089c0070b8640b2088caef15ea13b449a402b86ce3ec2003c86f0056001c420402b822612b2003c007024e18844654007895a00ac238813b0a8e049c00388ad022201fc44483dd10b512b6093860b11a6188425688ca8277182c469813b00f6049a09dc1270c421b34089813a8d9b11c430588d3032621022ccc2290585162e063900c8227044c09344d79cc63c0a238c007113511ae063839d07b308a4143827c85a70d9c16943d789ae3092169c31307590b0e1ce8ea08387156c40e412790de0b4c09388d905a6157c003874b036f1b5c86241278c16234c003889b032a208a012c36b0585006e2358d26800f1bf400d802b0386001c14883750c1600941c983c308e20f641eb88ad0d46035421b4025800e0a442cc858b01523a8c09387010c3206dc36687af04b1006e003829106ea009400d85f71f6e0e3c0a746fd800e18761ba82911efd070e30588d3091a187437e860b11a615241c9800705220dd41e1909b0ad20cd43d381c31cc63c0c43d461d8726001c1488375078616642c58ea30c3a1eda37ec6fd11b11ede30c8393000e0a441ba83c30b1602a4093870104b206dc3d747558a9641721f4c38d07d11c9e6718d3504c6317230ec393015239bc3808515226117ee1b88ee28b271c9c44881f521a512b627488c48027) (ReplayFast.packedGroup 6 0x5600a800d07c910662ab91a8880f0e148aa440187fe11f21f3c39d018e06121f2c5570092030c0c343e3831642fc0f143d7894e051c27141138452044a1e6c22907b20a1c089c2771d12044c12a43c586d6185c012435f898a40bc26042ff89ae1d62128c5571e82001c0c44247848e09441b142f790aa219c0d4888285eb00b47e642ed810a00f400342eb83160b8e1a7818085af0dcc7f142d18d0a418a15ac655096e19b203bc55300ed001e0038dda8513001c8c44279800e45e2137c0072115095e0039084849f001c8434223800e459a110c00721190876003865e842b001c8754049800e0122106c0070c6107f600387e283cf001c0f341e3800e41920efc007205907660039018822b001c08a41d5800e3ad20e9c0071f5507160038f708367001c0ec41b1800e3c8a013c007004d04ee1c2873b0ebe0eaa074c05d0ced032601c81c480d300ec1fa405385121b5a01fc00700a607cc01f81d3034609bc2f880e90d6e1ad406486a90bda46dc2cf813b0b8206c40348bdb0c822f620d8c6b31d25032600381a30d6e1ad42e287491e2a032409dc00b17aa07ec5c840c980d22f6c5dd80d308ea2d12034c00b03f62e6c5c580d308ea2d02029c1d31eda001c01f806903a6068c13785f101d2002c35b85270d6a148428d852500a61dbc2e7813b036206cc2f6859f0ca6168413c8f4d008a1ee478487e508022db40278f3301d603245a041b3800e1494293800b0a42146c3b7813b03461adc35a86b309be27cc58586a90b8a3c542cf8b9b03be0b8a0d8c1d300a61494293800b0a42146c3b7813b01d209bc01f80690be20d541af81b10cde137c551919f0d5106c60e98053001603a401f806903461adc1aa835f173e17b432982c7154904ee00584cd09a2134c5cf82f516d9014e00380e904de074c01f80690346002c35b86b506aa1484359835f0a4a16a402985c5097e167c16285cb0bda17d426f87bb0e2604ec4ea8aa7154606cc0f1802f152619d45b3413b800e03a40e980690d6a1adc0d1803f00a617142cf84bf0a4a14842f684df02760b445ea82b116b904ee0ea8bde80a7001c13780e903a600fc0d185f10d6e1ad402985c1078a167a029c0e904de16a40e980690be2014c5ec8bf51832173c7a682b30f761ee43898f090d5206cc3f2800116ee100426682f480a7001c005835f06aa03a4163826f0b52074c01f8069034614841ad805307c609e42e78f4d008a1eec3dc87131e1206c43f2813b165e2dc40328f348277001c0d182b316762de403280eb02ca04ea029c00b06be0d5407482c700d22a9201fc06903a609bc074805303fa08342d4803f17a62f8c0fd85cf1e9a1eec3dc87131e1213743f28b5b16e601441038bbc807f00fc5dd879917b6191406f8bd6807f07ec70085a9007e2fe410a87bb20561a445fd42158ee208745ae403f83f61dc470085a90fda3d3415687bb1d4e00fc254821d042a03645ab421d8a420d6c1088188842b1ad45b28b2b0cda0f942df8b62842303ac0b2803705ad0836005852106b60aec5c541fd9eda074a034c1d304de07f413781d30836108c7b68bf120522fd403487c5177d07f67b685ae83af0c1487e41d384de17c4074805300160d541af81d3079a088c12b81d703fa085434882c7056a27520fec35b06be095c17b800b0be2088c1e685210a4a083434881fd1ce613820fec00b06be0d54163803b03fa0d6c17b85f104460f3435b86b50d660bfc347858507ee186c10e8459049e0ad44e0420d8be21aa4292852109c600ec0fe85f100161adc1aa835f097e43dc162820d0f060844175824f08b20882175c6b31386273c4e589c10cea07520ebc0e900a609bc0e98257001617c411183cd05d61a440eb82158d6627dc1ad835f05ee277c290852509c608544f942eb81d209bc0e9800b0be2088c1e689f501d209bc2f885af00ba0bb212bc00b0be2088c1e683550a360d7c2928051058a0f5c261825704f227544eb85af07ce0baa12bc00b06c20d5435a835f00a20b14292851b07ae130c33685bf04ae161402c852106b61acc1e186d70ae2036c761824f0b5e271a1ebc05106aa14841ad851b0d6600ec10683c31f321b5a176c7730d5109be074805305da09bc10f869d07ae29e413c43e397f20acc5ea43d785da09bc029821f0d3a146c29283d70b7600ec7d78a7909890f5e176805304de087c34b80e90d3a0f5c17585250a361304005835f06aa0b1c55742eb86be0d6c17c800b06aa0b1c44a83e3095e2f745d882eb18410f8e1af835b05f22f4c5d382eb17d90f5e005835f06aa0b1c10f83610a4e14841ad851b0a4a178c06c90b32072180412e82fb0b760144260846704f23b1c1da8be9166e0f5c2578c1887af28444c4809515510ed65558615142d0bae0fa902484df0bb4074805300160d541af826f0d3a0b1a137c05301d20bb41f1869d06aa146c292826f0b7600ec3d28faf098a059482a8f4e84df0d6c1aa83c30d2e1a7417586b30dae157c0058bbb17162f345e78b83177a05843278033036a14140fa841304de2e92175c69d056b002c5dd8b8b05662f3213cc00b04f22e345ce82b516a909e678782b3056e2d62127c00b17162cb411e8bc48493178c10790b283ab002c5cf82b116cd074e290835b057503a607480df03a607545e141d381d2014c1b0835b03a6)) (q (ReplayFast.packedGroup 6 0x19dc6c081f71bad173678384b7896e1884403459d8caa014a2c0c36b0f8115ee31584912315138e29883b2884b068c0d08ce119b207dc69442c581fa1b5a09cc59b0b1a02cc30c40fd884a138c07e883d074604e4162834f0b02063c1b5859d0da215ea2cec27f0af51606271881e884b138c41e859d0b9a0c0c41e836b074604e4190888d07060ea41d1813909c603f441e875b0e16160429c866b1dd601dc2128f288b9b03f441e836b0d0615ec271883d0b3b063c40f45819182433c40f457b9cbe2352271c3a302720ccc07e85530b2a06848048141201646342c0869109ca138c28b857b1e51160606a857481fb03f42cd85950c050bf63168fdc81fb0e8c09c80fd06061604162837911aa231c40f886b0a9e1734186888d05fa19bc1c390e70d79160607e88c703420e8c09c88bf11823d2c446830b10b213ac03f88a881fb0e8c09c859b0b2a167407e8333118e23547a58eaf0d1e223443b86370cea18ac70240fd874604e441e85950b3a1604347832101fa0e8c09c82c506f221ac41e83a3027218fc16283790022007c2d780b5185518fe04a85af116503f61d18139058a0de42cd85950022007c0c780fd104a16bc757863f101e02d4400862f012a312a2c0c3a3027220f41b5801900460bf40a786a5031e16044128805102e0e7476885df10011a961d181390046006417e814f111a231c46a881f0cea43022c0c55703110bf60d183210b020bf219dd033067517fe09c86d684f3068c0d3832920b103f63ff818f105900a603c827900a600a409c84b719f200a4260805304f204e425b80fd19e9130634e869f223903f613c8053027212dc0118011024231cc07e84a90342334c0f982b72362406a25bc6210ff2064c40d423999a633d467b8c730b66193c25982b72142406a0d7c1a1190e36846738d4102ba0adc401402984f2068c19882c5223a0d3c0148ce719f21a5c77384b6805309e4198911d0bfe166c2c682c50c360d941a782ad03e6068c00880230342130434e869705963b9c0918749095212dc6d08d9d07562edc6a08d731772368c2d987590c9e19843eb86e7035e223411c802889830b141a780530346369425b8ee70006202c35284190c4112de446830d103d12d626084b7186109e60088019003e12d4198837b223a09e482a869d0d4b45dc67c8da51bba058435b87fe896b1bf402986a5096a21ac4438ce7064e22343a4829921fa1d643588877044e2dfc89944b7896e30a23a4c383070a1ac443846fd80a604e440f8195119d1b360d181a70736445235ac36b1e72433a358c1a3034a0e7435846a586ce0da443045a18a961afa27ec6af044e18ac82f40fd81fa13f4409456f98fa309c11e8c8e81fb03f42d08880898b131443e888b062620121e4c1a30342354c2b78da480a70e4c02943bd8fde3c0a029c3bd06aa0f240298335077a1a8c42c867b834606845e18b8b03ee2e9232fc6b710d5180619783c2898f126c31143bd834606840298e8b06e60ddc1de86b5098e1a8419a81290c021a92263c1a303420cd409486a5098e180632f8f06898f006400883350102180433d843318e6207c44384c701fa168235ac0531d160ef47ae46018022008c0b5812080a721ac1e1837706e6014c1e581a10346164c0f985950b1a004401186010daa01ec090881f110e20f435a88ce8d6f1854459405386ca0dcc1bb805307951ad607c819118e5014e4438859223a20f40b681a3034e1b543698697119e235488a854b111a0a64009805310ed1a960118011024220ac42287fd10ae03e43528c728d63031c13b46a5905606443fe467b82523d7432fc67b0cbe20ba33dc6a50046004409081a10cf51a96416886903221ffa33dc67b10ae206c41c8695835203e463e467b8d2a064433d882a8d2b1ff433dc1a90cef06846a9465f910a06444014655834a069c1ba83628ca70c1414c8f2e89fb13f440146218c4206540c888308c4320e40c7889289fb03fc3fc4129825204e42c6859d0c4219b42f086d5002200642ba84fd0c630cd404044fd8b2a163427e83ca8c4304e430bc5571d9d178624d8f308ba7461478d8254827304e444b45a181f220da2c0c1a30032008c0d390e1029d04e62c081290022008c40f88870b42048441e80f9027214e47e888d5224a18a463b41398b02008c0948011024204e42d7c53b09323ca22d0c53d1fa2168209cc58d0022167433683fb027223022c0c5af0ba6225c443853d1fa20c4c1b388d5070e16022efce5b1e15174e2d785cd912e063c41e45b58dd63c2a2d7c129103d16961b38387227a3ec22d0c8872242235227ec4fd0d59165e2cd858d01660df430c9184825304a42bbc8970daa0cdc8dc8f30825316340d180110046167444383671e963abc4468877060a0e0c2c085770a7214f433688c1025220f407f85970396167e03c88588b2f32142578c828b033f4479d88d48afb0bfc78545618a723f42282c6d10d2510962ca8019084903f607d80fd105d139e3fa8f8c89bb19c46a444d786de063c88f44d58eb23c2a269c559225513162628309060a201a262c803061a21fa162c0110046069c0d082c7058a19ac09140018b5235a40e787bb00022492029c05321e5130667884b7847a334a25ac81f110e0c4c44b445f853241e222cc4871ec5112613e81df04ed0f9633181ef117d) (ReplayFast.packedGroup 6 0x65446781290a7a1a2406c8e76800323543148165112e2354892803302520dec0008d3680670e1c72f88cf1f46183c019915e82cb23543148139112e03f425b91251a6e0b1444b4139827215dc449813911aa18a489281a30abe054c13c8873111601e442481cb0dae364a09cc13911aa20f41b5816502f3064c72f416582ca233a09cc139224a054c03c8294827304e4019416582523fd407e415986f21f9a0a9c1a3034a031c14040e9844e3fca071c7fb185900ce0d281a1015200ca064c7ad0ff60af204bc30b062e201202dc37d1d15015e28d8e8a809b1b7c3e5864a80971b9c5d781f517b100ce1be825c806308742a081d51cc9006e7ce81eb081900260048d2b009634442108cf7001234ac026824b19b600c469a879919c6002469585d100963444019801b00ae066c69c40578c0e012c688801b0b7e3a6c30c823708861c62018c0091a5619143c8401b99ee006c025800904be34aa00dc03100363472018c0310f39013604b80df0edd00c60188cdb009a025c1258cf6809b00243b94031801234ac0fb804d0f7600c2026c01b1a3a33dc0258d110066002469581f71d4e1c4c82284bb088608dc02d87b90c7a032404b9027009a349c3a980d9186901360e48473059e317402680568193002469581f700963444019871309763a9c30a904480b700246958031809634442d38d68803733dc1038790801307ec67b801b18f600240698c5d006219f406f80e8806333dc0698c5d086a10b43a44009803631ec0048cdb00b600c4671804b1a2234040fa80c9085a34740f68211196503260048cdb0062338c68081f5003631ec02d81fb00a232dc659401b8062338c0048cdb00b6012c68882131a0207d43b8400983f61fa468e8e310342016c0188ce30096344400d8c7b042e356c0048d39099a13942d884af078e0164075877503a63a9c0ac401b81c605942ee8d350fd2347402d804b1a2212c40188ce30bb6054c659801b00b203cc71880c906f200e4164826f08ea02fc62e401b83f61fa468e803912ba10d400d41658fd234741048435040e349a0acc2f518690026680803119c607ec3f48d1d0bb638c4064837900b6012c6888b891ab634e425781591966413400487e680b7012c688840f08261d3c68e405799c634d439385d4806306640258d1100ae31ec01886fd19b6016c61a839f18ba020c3b38d27088e33dc3cc8d3502ca026411e8097207210b43a641658dde1dac3218769012e103c81c405b819a317402d81651f4234720b2ccf708ea1e6469a40578bc6068c0258b8900ae133402d90b3006e1c948118397037e03ac0b282f1004e06cc0c5822f0a3a145428f8363011a05e41ee82c11df1015e02b82138d4634ea104c21319ed038e34e8d3a80af068c02d80372046015c02880eb086a10b401380c11a4e038c68e405780b6408c2f190b3072e317c17d8209086a10b469380571a39082601b81a300b6178c85982a7004e408c37e8cdb0096344406082470e960ff420984e513e62a8c0d48a328097012c3888d2a83f7087c67b404b809610c469381fb1a3a081e23685ef18b907ee8288427009634aa0ccc20919ed015e1cf80e28097015c18185f1009612fc35440579a02015c10d8cf680af012c33e805700ba317468e8cf701be1c7a074c05d0e91012e3be8cdb009634743888d2b0b9e10ac2d48cf718f603a40cc8d0103f61bb43df85f503ee338c3cc8d350c8a19046939029012d07ee3888d2b0b9e00ec67b87e51966257421880d301c6349a0ccc1fb127503a60f9821b12763402025c77d19b610ac67b87111a5631ec02581f3040e086c6718b931a01012e3be8cdb18f61c446958cf7007610ac213804b1a0207ec49d85cb01d1012e02e80d9186a034c62e8083010216a4017819912ba32cc072804b0f2a07dc3cecf6d19c51e5642683290db63e5c3dd8d6919c510ae3888d2b0836108c68e8d27205211cc21580968f23037c693477d99ee092c04b87110ee734ac3b3876f8c8e349a3b3c0df19ed1d2e7b68d1c8e2333dc2f78c5d20a234742dd84330e221d2a3a6c4751a391d2e23a8d348e93347438fc46d1a4d0e7e1cf8cf68bdf034c67b42118bb60154108871f0eea3f2c3e983c68857190469a425f8be2097c06f843684bf10ac693825f19c607dc66d824b0c8e025a12fc7990bde34d412f846f18b90f3635380030d590b8e0c381850a2a0b8a006c00f001a053a184c03918fd091e1cb8351054e0aa40e983cc8017002c123412f861204ba366c6850d990f5e2ad83d68e87063c86741fd86b207f237ec00b0e850b4636882d0819316f40644473885611ca373c00b17311ade1c48e74868342fc740429786820a5a352c36d1da90a261bd82888cef0d9c80e423f867a08fa0f3c32103cd19562ae91708c7f0ccc89f41fd86c207f213fc3950da609fa24acf8103661f0a212c3850a0e142423d8fdd0f1e0cfc77042d986ea174a163c62d1a6d000636b8001036b03f444b400182520ab40d08cd9034633842c680110a7a05fc7fa868900020c0c35186990d3e0cc419084251a6a34cc42e87fd10a6211c16c82db0c9e06d479784f91a1a215442583fb092a3d62000c2ad034233640d18ce1034e33fc16381f50d3a1a446948d3505aa00042078421097e34322e9c59b0b1a06940d085d28c4301e425b46038346))))) (q (q (q (ReplayFast.packedGroup 6 0x1e241c08e8708fd08f641f8537116908e62a98fb484471f0c6b58654844312647ad421f817e009c32b4029805200441f884c282d7087c0b582030442155436891a91d5a227c457865b09d622c2110c16b0406088429d889f047a22e210fc239043e05ac10185af11721414111421f8d72087c79f86b9043e05ac101889f0aae188c27c88ae847305ac40884990a76080c4068f93047108f624581ea8473122c0f588268447227c27988b084433ca410fc16b090212640f588b8842f00fc29441eb8aa20f441e981ea842b085427c84f31179085640a84eb1031084e7ab84e10d0e0b3a0f3c3d107a6121c2a881e71f1905ae1098203079e20fc455853d091e05ac10a853311863e14436861508a23f2404788d702fa0e8408d819a82d7084c41f853d0aae080c455848f0f0a1ccc3bf8e6302d621b430a8369042e0bac05b878707a20f4c881847911ae189410ec6d10635085e436808f1fa63abc43c416b8a7a0df475b80a102fe02bc0b583a12206235a10ac2031156123c1e783d3089a113c30a808f1d6e21b2109ceaf0a6e05b4109821511ad084e109818f0a6e05b41ea83d107a6121c3e180b710f220841c2862d0cb611e446487890a9a19cc1a58fdc842b0e1c0eac6af07aa0f4c0ea421384260dac72f88d683ab15440ea4213842a223c1cd855506d6084c757838510f108561c1836b0aaa0e84109c20307a20f4c455848f1d5e062c43c80b70c5a0ebc37984788407155c0ec849b1e52155c40e81ed0c76126c101852b0a7a235c35783d507a6154431491030fde19cc0b68c05090e20d2108c18f0d6908362058f0a84130fbc80a4207854242ba102c08f2211080e2f0889883f70e340fbc4871ded07b624d872a83d7440c0f3c6291e89078e29e857083b314ec75c41d58cf2139a0e9c55b1ecd07161c386af044e0da426e41bf87a60f5433940e382ca1f3c04640c98192038a0dec2831c9906d62ab80e5031106ce22b9168835f0da41d541a7801a25720d2c0d9045e02320d1c0c704f506863148e4e8063080c1844001800200c20cdc0010929066600082ec802b000400a416b800209420b3c00107c50596000847082a7000425640078002001a0a6c001051104a6000824e8243000411141158002088207ec00104390396000821480930004024405b8002083202bc00103cd015600081e2805f00040ec402980020452013c00103a9008e00081d2803f00040e24019800206ca008c0270003000401186a3005d00060008055005e0c84094400180ae0004014867b005e0394011859b0b2a068c0d08f07002217fc31c90c68023015401780e500b600440d28019003e12dc1cc825680ab0004014802f03e6016c072833900aa0de42e9405581fa00a402a81530346000442f8863039618b46be40fd804600bc02a8699046e41ec00c805b005207cc0088023005e1a8c04080e50b36163430d86d701fa155c24d85710a76197a07ec0290002068c0d08dd11a9607dc6bd405580aa015e00086b080ab006402d802903e600440008023005e0394351867b0672166c2ca81a3034a068400f86370da21b0c12b85cc805f048402d80010346069c02b82f900aa03f4017405780b601541c98399005d015600081a3005206842c980230d3a048402d81f3002200646a08d731b460204219842d037a103c6ca8057209e015445d41218002068c01481a10b261a5c011405b8002068c01481a100b6164c0f985950b1a40da02dc33300b60396011802900020484351867a80b7008c35180e510fe008c34f816b0002068c0d0805b02d2053415b8699065234f465a8d5105b6222a0a6c0290002068c0d08d4f1afe07dc6ea4121804600041db859c81cb05a409480e4820305ec0be834f0a2a0622072c3a300463e0c36b409782e230ea02dc0290002068c0d08c7d190207dc6464023800203f4011402f8052025c017888a804700a400080230791015e0148001034606846a28d7703ea365a017c30f100d008e017802300b600a40f9805702d60ce202dc0290002068c0d3839906021a6c3014023805e00a40f980010022008c0d0816701ca0c8417482ef029a04845e88d530c06379c02d872505ee13446e140e5805e059c01481f30672015e15f82ad060600a40f98001034600640d08d531b02180c1028de50b6619f4219842d1bce103c6da8dc3095e094a017c02903e600040088019034232546a98603079200bc350869b1bca379c15b84b30b66193c33087d70faa1bfc7668057010225740a88cbd01ca040202bc40f08663c346da40538d0641ea014c05310b200a402b405380a6015a09cc38d1cd9014e0298896805300042cb802880a700042cb805280af000402b813917060e4c2ce4139912e216402b8001027233e400081a709821e5c014413990b2015c2cf81b50002004401181a1024204e426086d70d9a13140d78699047104e60008cf880af000402b80fd85b2014a02bc89710b20e8c07e862080970dec82a40018096166c2ca8001051a18e4148858d01be034c30d80571c82393c2378c7080af00041c980df00ae0004148865f01b216342cd861b08ca147c15d40578002034c26c404b80020a4414983c1077e0ee402b885901be0364745858d0b36186c0d185270096119432f4001800200ce06987c2800304e440f8897027200040b280110046) (q (ReplayFast.packedGroup 6 0x12ec029862508ee12b40278527121e260472b918701ee03d404880bd0dea21d417b45278a5e149c1ea8e53132d149e29783d511d114461c290e489cf440c4c144e386d643f226cc62d068d1346537893715d645741dc84f709a210ec2a4855b0d06014c31290690f4e1e1c23b83fd09be128c57844d187d22bfa202c0a5013a101225dc55b0d1a435431284ba87730ee40ca890f077213640ca84d109bb403c14484dc89c300bc0c444dd9256247c4a9830506ce15f226cc3b9032a134480780530f86189405b8289121e250c495891f095a134e18283670b6a1e3a268c3b9098b0654162c19311d103461b48f0a8117156c25182c50116030c0688246877313142af83b9126e134436b42c58a82156c16280a305d513462ad83a10f863e0c85f80bf028e059412383c989ee2bc21dccaeb098a1a4c57f900f079229bc21d855b0c5e3bdc1dc80b70146026c26943b98ab610ec3178ef7016e062c0c383b9069e337401742898ab60a2426880a30136097c269c02f030d13462ad828902320914017825f0771131649b84c18322268a25fc02304b512ee05b84ac896f097c057411986f604640bd43b983160d641dc82ea89671a647d243fb80760fea258c48d07d112be24983e8895b15247b144958b7e0b3223fc5b7221511e6115808c88e300ec01b84c288df3ccc2704461935613d44da44578a2e145432e44518b0a1f82227ce6b04b110d629789428867242427a8904885b096c2e18254885714bc53f442786de268a206c4a30fb9102e25184df00ce3daa202c02f1f050fbe298852d133d084e0a0855b04250f8e01d875087bb2a9c4d580ff160d0f561b582b687a70d9c15b43d18a921162155c5850b12161c1558f0081431a0c2ac80a0878f16441e38638814302841e884de840f0c8410343d18a2e39621e7c38705a50b26348869905910f361c383c9871a27a2057c14b005e06c404640a1814202ba1e3c2ab0cd102be057802e877f149426f43b98a3202320dcc1b904b1075e1b381d6876f0c1449543b183960b72167c38d059d0e7e3aa8367060a177a1cac1410ab63d9c7398f6a8723072c2a5905d0c5645021adc6291ded0bb63168f4680cb019417643558c5a11621a5c5ed0d1d0d1e30a864a868b0dbc0ba41ad8d4e0f340d686ac85df0e1c17742f987da118a043c2f9010d0c267eb8a1c860314446b64087810e160a17dc0870d950be6043862685ef021c36d42e787220dd411482e708b5032606487ac85eb10dc2f58776807b0dec01e42f186263bb2177c38515150bb60658503029d0ba62a482b6826b1b4c09a42a98d1245fa005ce8904aa044c154800a85c704b47db42e18542018216dcfe903d201947db417f83520c1c6ac40858c5e0b0201ec53d1c7e05fc01e8399036a02147a042d98da63d72167c62f090a3c7215ec3871cba417215dc38706d242b215bc3851ddd0a16032814e85071234314918a84131b648354203850a0cbc78f41eb8dba1cd41c181cb2145079e2f581ea837f02dc80540878406021c1a381be810f021c0f3889906d608241d742038ec21bdc104808709c6080a0dfc209010e080c298816d0a9206fa0f3c283072a15740c4820907a21b4c0f383e0856b19ac877420984120a0e101808707aa0f4c46b8549202e1e2414142098406152404381930a6205b41ea83d107a61f0c05b82090636416c312868108fe1ba4364869303d62ff2104c6d3113107ae75887d900c61e020ccc25f031505ae1c9855b033217da043c16b010e23420e9c0e5030906362ad802f0319021e41f8087118613dc2748821020223220dfc1bf023712348ce4087810e235c08d882120023e0c3e181370146097a08dc6b30a8213ec27888ab11920aec25184d30d06156415e8529091a074c83d843f0c4a22d4297811a82070fac24b8e5108c1021e04388c909e2208483781eb1131021e04388ab09f6040c41041d38a82052c01780270411046e15b83b282170e840cd40b18cae02ac2a180b082070ec41a790088203040c08040878ab61a242518541021639940bf84c302fa199c1a7835507de0ad40c48087005d042e2ad84a30216046c162808b005e004420281d2858b156c2518541030e062c175802f06b63f0a160c22702710afe1be8f6482030504804900b02020d5c1a780c302fe455c0b24103821e040c12f900a850718a414142bd832a196c41041998332062210ac6d304290aee464827f11310ade3d3878707a20f4c2a484768513129c0a381090f3d0a0e1e883d3091a11da140c3b120020d441a780a30136424c12f80490309091612f82e2816302c40818181069e097c0c282eb027a0914024425f8186097a13cd00d04a2097e05f801084a709441cc8541030a062c0a2851f02ca038c1234251818640120f5c48d03d5093e1ae808c8497033c1c7421f843e1f0a123c0271f51091628f80e2843f030c10f416786ee0e4c0b34215826a0912101c16b11a1079e3ec8d1e83ab072c170416b83aa23240f3816b042a080c125907109da15d4123880c849713ac10ac16b20e20854798824781ae1cfa10ac16b03aa080c30b8215114508f61488e6083ab154c0ea853d0ae6079e36a816b82d622620eac16b03aa079c282889c83cf075413f88d683ab154c11c823d03aa05b41a281e71069075631485510d5e0f441e981bf03aa) (ReplayFast.packedGroup 6 0x41cc084849582ca06021a1d00f120109361c28305053209341a141c5860a0a640e2445b8516393212ecd5504b903fe470893101fe245222ac5e71eda09ea0bac63b2295049e4a78175024d113e36a904884df10ec0fb41758daa05d20fdc43b03f505d682489430c3e0efc698412784de253c1688555126e250c49583a11d5e243c7a08189016e04b4243862d084a049c30f83bf19e2035c69141278706250c7c288e906d60ebc3ac875b0ebe069c38587cd11e205d4325828f011e183c0938ced04b2126c0f7435d889e0d7424a426f92a609bc4a789371f0a3b7447e426f92a624dc85388e884af0dec35983a10aba0d1c7c190bf0f86420c006826f04ae0454044831b059241ea1e7c025162d04667c182510f8605140b2811904bd0ec6337829687531a1483d81430bd20a841cd86b303550196032802509e22c5a1bec22f00210d0e1b483850751094e1b98f4880ab094412980bf00aa091c0138351014605940728f9080cb01940ca8342839f168c0e7434786fa0d1a142c4f11371032e1d086b30452032c14380c70a061e04142827680cb00941a1820109e201940128191042a26e21a1c065004a13c43e180b70e2e0d0a1a3c0a91f061f0c006801902f50c261c4830886870f3c54442fb94461444531423d818e207412883e70a2a147c0a280e3029906c6054837d217a39640bd82510a3604240d887e680cb019411e429f853e0bea187ce630ea901961a1806486130c3c1d8406580ca08f601284f1164d01960328025040313c457b406589e200940328201047a20741f382e78a2a41343d0423d847a12440e382e70fe61f341a38a44847b0e4c0548e6f05221c0428a8723217e3b7c0c44201804a0194128846f22fd0196278852f004a019457c89bb072606442a4906b0eda1ea4523870b06ea0a4477f83c3065e2aca032c52f004a152c10089a109220644104856907d228a43d48a6b050e1c2c1ce80c7103a0f9c1148eff0a4209dc0328a9a840300941008191137108062a5823d20d61e9c3d48e630e160b9c0ef830920223f5c4ca41df818e0a341c983750452116c22a857f09ba3a5474981df04024342173cfd709a108f62a5852f09220fa44dc906b0f521c2c29782091dfe08f4146881d07ce398429082e7142508f6528823d1411138e826818689b30e640c581850a2a136226ec0c720820f9a26cc25104a605140b28e77006e05f2268cf0314b912ee8e38f6e895b0da41b589688487185412143438a5e065414140258ab62074012424386d245541a1824287b306a46a5400b872e0df411480a9050e002c1ec446f86ee453c7958164878f038401a80b4804b009413f83c688b312442a4843b05f910ce1c48fe4878f10cc4a183c7032200942fb83930ab606240a3825f217e10cc4d8816508dd10ce2198a9108660f1c0128491201e17dc05b84591e26240222cc5f7016e403c2ad8491032212b40b3854b0c52116437487f31fae13dc52d44ad9e2625d2219c025086611ee2fb83930ab606240a390bf02ca097c237c0370e0110ce1e380250866254c2fb8457816e0b3a219c5f7016e064416789be8487404404a8242885718bc69241d5861e0752213c38d0d5e454a1edc37505220e3a1e3c3c7004a109c1ed802504fe18ec246862d0bee349406b8cf2884f0f1c219842b091a18a441984268867152c012838d0c5e1afc3f986e9096214242fb80b7091a11ea213d00f14b10f6e13f8a80878f12141e343d58806115a1e8d1af15210f1e01283c70726156c2fb80bf031201cc01743cf8a9241ac31687a70f0e0f421e3c0250abe09fc1e3849d0c76349409984fb0c5224421e3c02504fe157c24e863b0c5a34921dfc61511f90cae149832a877310cc27d84f714e50bde23784de83d7121c26c41a7861607aa081c53f020505a60b481a685d314841df41b5873206d2169c195079d0aae1b38426837b08a40de426586d20992115c3a10d6d066e05b813881ef0c3427140f5890a122456e40c9925a06444cd4025891a0092050c52f0af5010e115822d07b5009626883b9004a010c53f80a114760aec58d40a18a9202442b487a71cc63c0c58d4091a2ea19948ac4043804a29fc01284d10772010c2a483850ab628ec1b485111dde1d6434180530a1245643c3862509463f0423b40438742009426883b900860df41448f8300a6403c0a383c70bce0282021c54922ea0f544d8402589a20ee4012804301920244487852f0a9241a43d886eb152203d41c382d3040e2952048c4dd070a0a2404840c980860ee426880c9121e14bc2a490690f4e1ec43c386eb097603d65068a6106d242a2064c04307721344064852f0a9203d483483690f4e1ec43c386eb0976394c51040c98a5e152483487b10dd6144447e404387721344012852f0cca0a2480780432346032448780f70ec21bdc2b4854b230503de1698a5481930a2426e80918a5e15242bd90690f621bac1698ab8808739bc28d837d015205ec807828907423e0c3e1819b00a6051c021804505560f1c227858f01ae18640644025812203dc48789810a5e152483487b10dd61ea43858eff15222954012830d040e298207bc0f7070a14bc2a4857b20d21ec437589bf05a60dac1d6830d1572081c56d40f78a5e15ec4a940f58a5e0ba2048c52f0a9210ec83487a70f521ec43c3870b0dd6))) (q (ReplayFast.packedGroup 6 0xe8c2af86d701e20de408282a50a3511a62348593874612962af86d70c760b1a086c66b094a04346b14577894e097a050c0a108d2064c0788105072e146e4dc84e9136511a60c98195055323a414482a8872f198c45f807907f10a6e27d84f109ee2c3c14d8b26814302841cb80f19cf23f84051809b01e10e5e1cb8a4d0746157c85b43978142458c1c282bb137e14c42a48eef09120dee03d8b0e820b01bc08240a1872e0dec82a80650142019415d8952872f0e5c4b882bb137d0f0603288e8872f458c193c53105f9028647b80a111fd0bf62a482fc862b0c2c1d342fd891a0ada152c3330cd618fc7b086ad0d4e0a94378429d9cbe244214dc2b5164509be17f80d0848300dc7a741639252254433a8948818b076c1cb83270d0a45347ff91150182031407680710021022635983a10636416c3e180891f0502e614c8389227211a2014c53f0051025e1bb9150810f339c04b8c8680eb2ad4019816305260a3403a8ea30522445c524836d119a26f454689ff165205b411381a9071a1544781813900261fbc3f980b901760a7414d872f0e76090486f80871fb1084e7ca85851d35058e0b18afa82070fac0818ef082c72ad403a836702c60c44182831313fe2b644a7828f0516292484780b1042609ba0b1c36700ea0c541438a8d1e161d64731859306ce0a1c5468f0b0eba1c1c05989bd051e3e0c09682fd129e063c07c8162862b0c541b3871707810c565248367151a0e1478587591cc61cd47c682ed20ee2ca2081c43d08c643dc0814075862a01d414989fe80eb2ad418a8075051627fa03ac03300ea0c544ff828f22362bec5468f530b2e146a18ac3150aee0a445244577956a00cc57d836703e601d42bb83c1a35a2ca218ac033046e16742cd8ab5046e44dc30f81a907820c54183802315b2034c80643c19ae20f046ab459d846e44dc30f86d70b3635c40d48ab48b3707cc5ca45978eb2398c2c9cf0316510bce06b87c28113022417945778b2615dc4f545958b223e9c336406d80e601b40084593862a0c5c54e458f81d63c5a052c0a520f914a606787c284bb00347a74129a2d20972021c0430a510416805810504bd03c602485170a2a06240c383570186097c09480f08b1b01e487145839cd210ca083c2a7020e3e422bbc31313b5116e0a9857681c30e64128818508b603822bfc0b70bed15f621387ef1fad15ee1b88fe686bf128c1af41d38732074a22dc14502a50ec63578e630e6a132c1d886ba874b063c89e80f68463031c14581db08b645340d182311d2d084e80680b704261d6428d83a5201a02dc10987590af6294c015807913a1100624584008af739c42a2900d016e089c8038ab7005601e450042139cc61cd4109838505d9146e1d58f0b070e2a3a137c96f0a364034137863b0c5a034c679451b92a2146c2a790a48aef118c23283f1087e004228dc90d057a2542137c369221d08b61138511207e18ca109d103151d0686360878b0905066e109900a80eb01d458c40939ce240342a2819a810f184c3088093010d01d657d8075004606841cd91371fed068603a86b90dae008c0d0801f0a360e1c4de8a8d06d618ac8d6826f228e08b228dc28f0d7244620d0c0750d721b5c011861f226e01e40d044d5821e05f225fc1a91a99113e35784a11dae1b021d3c38722850c6618591ac83f702dc0fb41cd8c56378a03ac02303f62bf403a89eb039a1c5c53641cd8c5a41dc32d908f15ea2b042a681cb074d021e0e6808680eb07ec011807515f907ee011831903f5069e0d3830b09a90e9e134873d06a90c6618c8b28873708a4143858b073a01e426e43198e2e01d417eca8d13fe0e143e18f83211e02dc096822d15b2069c3ac8f0b00560dac55a90611379096e1cd912880eb1f0c7c180c3017e04dc03a41fb96521c5c0fd422d95b20c2c4ff406b80d600420fdca8d03f6008c52f8a49044e196c3e182fd164907ee847802283430a546ee407580ea00420cfc07b07c906760ce819f0995008e0d08023129e250c83880b71d5e07ea0d0c1a10046253c116844f1d5e41c430f83bf04fe244431d84870c5a38ec06b8dd8845b09fc4a241a18046253c227822d0046253c36a8eaf0c3e250c1df86b90c7606820fdc62903f6243a116c023129e0e4c2ab8319217e1b542f08ea912a644340068080835702dc77b40239286008c49b41279e823d0c3c683590296051c25f40238aee253c0938eaf0356243c2bd862d070a254c1168023016e09ba011cf851e823d0c3c683590296051c0119103090e3f243fb88e90c1e1bac1b5825b1e160a3c28d422d8aae18b44a983a7016e3d047a1878d06ae252c4958f85213e08b43f986230dd2126c241893c8af70e647a080b7074f18b41c2826f12a508b609684cd213e19d400687f10fee3be43a286eb0e0a08b419e83a71e5d08b6785891f06063eb428d41ab929e3abc35987c31f060e8436882d101860c6c82d86590d023f7c07681ab045a0d8c1b2890f1256247c182822b9e161d6439a86dd045507de21d862903ed15de4a78943126e3abc47e890f077e0e1411385771fee254a2bbceaf121e14143e1894b05fb02dc2a6843b090e0bf22a0c7350f8602dc7a3453b926e0efc7fb44838a9a10ec24186e489c3156c27045279cde145440e4521925619d44a5451b91e20c2c49544d186f6) (q (ReplayFast.packedGroup 6 0x24e21bec37d1db10bde826860a8347019421a8469050624da089c0c7073a12f40d182771d2a3a4c2f381fc815b031c1ce828704520de42cc80ad1f36044a0a7c067029d0b8e117877a8597128c88042c78b12161434742b58a6223a212cc38d0b061682035c06f00d507c60f882f682e714b458e415f815a0962086c0651265041676e8a0681230244086815f14aa04140b983931d1a0a441cb919682e7041453584ef00f629920afc091021a29542318a6f121e0e4c1b9832f07860a44506804b026a0e4c1b9832f07860a444c08371032214c419591c70bf63ecc0b98a85011e03cc33582cb07f243fc30783d0821b057c12b810c83cf0bcc1498f50821b04340cf815f056a1574751810d0da6443413f8ea90e3a0f240f3415f821a2ae415a815f021a0b8c30e838d058d0b8e15a815f0c3a043415a815f1e061fcc39d848d142e152c836839301d23d7c55880b70c1e13a42778fb703162abc5528137027a145424b845a82bf0ad431d810d05c60a441d4892102be263c0c8862d19e50ea615a810d05c6115c012806512363c0c3fa862f0dee13a448c86650751115e15a8ea31e0618bc3fa86f707530ad4086863b05c60dd41c9829107860f6c19a82db075214c41d981911226424447543a992b242444c242e385c63a8c0328917091a152449089ef11e50b8e55c83a9016e17dc17183c989e2247a171c91b05c6262a1d4cf030fe61cec07488f312c60b8e246853103220fa215ac10d01222a7a14dc7ef0fe6405c374829a8403115c80541e79236262c4ec8a95032233920afc92101660192086c15f04ae04320a7c1e70f8e41ea086c15f012204d449b8201026a3e0c1d0855d217e157c15a80650752053c0868110856b04d401282b50791080609a8937026a0b8c10043ef8636416c89a834085c704d41448025056a268c1f78191238a268c45281910e163b8c57842b58aba1acc029868305690b562f9864c850b3f742878d6c83f30e247a38269039627120afc09103f2057c14283931d1a0a448368397164e13a45914285871a152c1c98e8d01420cac148906d072e0a1435e82d50fe61cec27482e315a50cb61c98e8d01a63eda171c3931d1a0a4419584e9147e18bc21989fa85ab152c1c686bd0fe61cec0e38ad713fa072c1338269069202dc17182e4850b0e4c7468291072e0284142867509d22b4a142c3930c76028419582db20da071c56b848d065a0a146fc82d51b1d0a161c980df1d19057e14281050abe1b5c57c815f09d22bca142c55f0dae0a12184c38d12ce04c44ce42858c761234082815f050a18bc2af8e4500f61272142c62f0612391424b828486132bb4722849709ea2b82154c9a109d2267a142c4e909de2b7a0fcc09103f20aa447482a9137e1164154854907260cac1b9832f07860a443178f030fe21fcc3a2873b050a0e4c1c6855b040e17dc0c480b7025a04e47a3834912aa0c244b242a988b23a8c03282a888b3116423288e089230e3409844658d12157c144811088b3019402589a282d700942a187a102d606021dcc43b202e0a6e267847683f3024414d893707260dcc197863b07860a444a98f030fde1cbc0fc89430af623f20fccf030fe61f3439d862f071a0dcc1c9832f07860a4419588f111fa3f64246864d03f217cc6fc849712790a6e0c8853109620a6c032429f9da2248a078c6151f450246078809114a903c604880f1053e0c9c1dc87c31556116450b801f1319116605b8407870a089c22c43b981e2024419380b113190ed64c584ef130d0a7e0788091053e18ec55c862f064e0e8c2af86d7131a007c30f83b51c9d0b1e1da8fa2853f03c405880910746157c36b898d0c76064c16340e781ce0a7a078c091033e0c9c0788091123e06541d1898d0166087c24685491eaa2abc29682b6854b128c11a843d0d06014c31c85e709bd03c604880f1033f019448f41318a9618ac30a8e9881e30c9c04880f1032a247a078cab905763c0c3fb86eb02620e8c27b80f1131a02cc02a8f552152283a098c8dd016623ca078c98901662842048c09102620ee423180f1033e095c152897f09d225f2152c19f054a13a4203446380ca243a1dcc105004904c60488131020a0ee412b804b12fe0e8c2af84e912fa1b5c0af43b984ae04141dc4407832614c41418a8a877318ec0c983a30abe1b5c69b81c702be13a4152c1930a620a0c543415f872e0de41524131812204c4025898082630244098815e8467064c29882831521057e48784f1151104c6048815f0d66156c3418053056a014c34183b907ae125c11982131f2a1f6c0568403026213947d284b682bf403c2038e5723460dac0c98463075a057c48744638a6240ca203c19307db14c48e340a187320a8418f807900c10246050809104af1f0c7c180bf00de0122048c40707da0094048825700ca00944a188e9129612440c9836b0b25101e1f6802504ae019420388e884af046412b44078326250c20388fc87db012c19383ed050a23a21f6c3270aba1acc144868300a60ad447483d589ee26ca119c0530d06125c1eb82f90f02052c0a9846307da00bc21f877b046611941ea863885f3125c061825f02a60be215ac235056a102c22ec45d1f490a8e0a282a28b2f064c8c9417986d605e22c9c547056d0c9e1b58193064d11a60328952814302842c9819308d2) (ReplayFast.packedGroup 6 0xf140798fed035904360b68a8714822b5412680d3170103a6048816d01d22bcc534814d144d03a60b680e9163e2b4451e81c5150503a6074810d03cf286c15d8a5a821b3b4472d81d681d30c9c54340c98176045c4be89b512d6012415d80e9133d02ee0248117017606fc04891070e161d6c3848e630192403c0f38a6f1456043457f41e7a016403c04881d705f6152c7e3866f07ae06b6037825e81930244883870b09d21d6c1b784f515ee0bbc1d6831100f201ec4f940bb81d2045c02484e9017626844bf89bb057625b2024c257009203240d6819303ce08bc121906d162228f408b84911505090e5738aed2016171c05b82cf14d108be579906d163d079e0d680c900922c8c58a8567022e151c21d8a851e0618bc14d41ad819226ca0b4c305074d0326024917b0192064c0b4906d09d206b40f3811704032a242488a4483cf41b458b41ada0da2c9a0b4c4e902d21abc2a581e7035a403480780b715d20b3c53541ad809a06b40b6822f048628a41008a0484870f342a5816d1d7e1c243818e630d7a1684337854b0d5e1c54289849f1ead08be55d8a250afa299a0f3c04d035a05b42e38ae91452025475f843b0e121c3436386e309561c3a0d6c0910b8e2a6a0b4c4e902da013457c8a2d1542403c80590090b8e0dc405b838102d229c2064c049019241b408b81ad201a02dc274822e835b0124064811720da13a44ca89bb135e25b44bf838b026104e683689b88193013409c81e7035a0322117c9bb135e0b3c4bf40c983ce03220fcc969040225b20f3c0490b8e13a44dd89a1135e25b40e7c4851ff504e604885c709d2262a05dd00f017501260248139022e013404883370da60f2c18d82f303ce165424691bc8273012409c81bf837e045c1c981cf164607e4117423b80f2018403782a704f108be0b6906d163a045c04884ef045e1a94569422f80f628c20e7c1bf022e02448368393039e07e6806832300f2018403782a704bd073e2a4816d039e0e3427481c70d7e1fbc56b84271489073e2748b26837f045c542811720da465209cc04901d341b428d40498272012432d819313f101260248139032603a45374177839e0ef2086c16d021a02420a6caed0d4a2af2086cf030fde109c56140e98a920434806900f016e03a457f4139934601240488139201a403c847814c82730124026837f01220aac06486b30f863e0c1d0812d026e26041c2899705320c141d587590dba0b7c337907b0b2209d2074c38d0c5e1afc3f9873b01d104362a4809106de05b40bb810d2016402405b838102d218bc35f87f30e7618bc09c8227143201e40fc41698a922b14516848d053218b41138284821b06fc0bb816d0eaa1fbc08681ce81d303a40b4410d80f604320e7ca27084e2af20dfcaf309d22be20bbc36f02da29c452b8a0514d21abc1e68299091a18a47eb87ef0fe61c2c33887cd02ee08ec32541ada01a403c0a6c0b7055206b40a687f30fee1cec3758079070e0d9c1d5831112ae03a44aa41ad936a13a44dd40c9812202ec4b5899f136a264c4be8f0306d2468c18287628177152405d8967134a25dc113862909d204e40df89a08177152404891a3019207cc0d6814d0fe61fdc39d87cd0dd60d9c1d5830512ea259431582ed091a3d7c11382670c9a02ec27a81ce835b02441b391a312e626644c1830507561d6439a82ed016e13a480589ba81930d9c8d18295019205343fb86eb07560c44182895a829b3c0c27340c98c7625cc4b08999130618b41138bc9178e0d32024c04d0b8e1c5c1f3858b013e04b4024807300f203240c9810d1532279c5798aed157a0a641838f2e821b13d48cd40c9809a03241da89f1133e16944da40c989ea13a44d3404d823e159411780c900ca0ab404881ad023e1c5c246810d047a1314470892f127223d404a86290c2a0134229410d855a08bc048881d0a2a14740648065091a1c5c01281ad029a043449788f5053e10ec30a87ef09d21b7c498844d07be1f720a6c11f055a08bc04883e701920094841881d0a2a131402c814c8193047c156822f012206b440e85150a3a070c02584c523021f7412183eb0191090e27d84ef126508be1568203822e02420d6c2ad034602420d2c09f00d9047e156811f012106368358a3882d3289c2748a2880bf017c87a411f8042045e1f3813d026e207428f858b018e0e740378079009206941be40cb828609c412d40c18a5a251a04fc22f018210fc04f808c80af125c7784021855a02440c68021023e0a1c012839d0452157c06380cb0b3209dc2f482b900ae0e741bc82291f364264101866b022d00861568091018e068c08f802105450526298852f11c9047e1568091073a06343358243023e0c841518149051605a208fc2ad01221c5c1568091031a19ac151811f0516090c0d1839d0abe052436b81ac829314fc1f591bf1ca214742928340823f14fc0a483f1023e132428e881c85470ab4048871705450b2e1f58497086d05a60b483e685470ab4048855f0346436a0a4c0c705420a8c0a482e30021090e165814a83470cbc16b414f848623e2010c065004a152424684350ad21eac3e6861f03463e0c1798943077e192c0a780211c5106361568091038645fa0a5c0c7073a3bd40a58147031a0b8e0a982e2875309ec13b85dd03f90d2e1a586aa872f00dc77c429f853e)))) (q (q (ReplayFast.packedGroup 6 0x250c1df83d911e105e603288fc82d31c5c0b3c3db03bd02e604b806501d21c5c1f3812d01621a2402a891f004a019405c40b181d205e204bc0e900ca02440988169072605242a480b10cca1c8c0b3855d0c760cd404b890f016a251431788f7097e23b205ac8fd13de254a058c169035a06347c1812d0f8602fc2ae80e90262009403290dd0da60f84006825d20920f2c33780b5060602c20d6c0e900ca00940c68469129603a4078c065029223a40788942831b03a4231416981d205a43e180bf018605e4066824682f301940bac2c5126d05a6074855f0dae019431d8953039a118a05cc92b12a624dc329894a816323f449588e902da02c405c4139818601647db410d91fa24ac49b836902d103d60128065129503c631780f481d300a430e801f80520e6c12b80e90abe01ec08086d7021a18ec00f819301e234da07ac0f5213d03a603d80e8820f1b5c0ba40f58fde1fcc374813881d3157c24e848d020203d404980e881eb03d400f41018336402c25381ac81eb18ec0c98d2501e304cc27781c681d300a4080801f00f201bc07480f513ca05e4453818d0a9203c43f787f10fe61b843748107087613bc5358abf0e2a072c1838477083607fa0c6c3cd14e20e24562417995ba13bc574410794ca2b84317813881e315242d086bd0e2a3c0c33a8a5681d3066c2bb900a81930d9c7e2401f80521874014801f1346032401480e901e245d44c08107091a1f0c31680b7084903c6064820306ce03a42a4848d056e2602074c39b00510326014801f134600a400f80e90a921f0c05b908f073604040648981132e134c1aa40c98052007c06440e98052007c1cd810101d2012404980f1137e04a6030899681d300a41cd801f0202024c03d80e881e303c44ca839f13750106020812882ef0e14133416b8a9a10020b2c01f068d046e1cc811a818b0a2c062414d86ee05aa07bc18f01ed05262468022828301940a440a18b16028209fc435004504f60a8802082630ab4048406582a20192057c147015d046e18f82e0819303240c98aeb0326095c086c0290736157c57f86d70c7604ac24b8ae309ea13bc578804915ed03264d880290202054415589a3073626042a4848d0c5a041c32d908f0f863e0c4dc8997016e04b406487590e6a1e1c36e826908fa100438284e903a21bea083c9810c5a12342af86d7137e18ec0958f03039a125c3f9828f13521f3416a895e81d311840838f030fee1bac08684f513360414074410d933e04144c9410792fa13d44bc410586ce0322080c39b0121038e3698e4081930e0c8d5405b8192016c83d40c980b6175a058cb6902e22cf2014c2570051012603d83948053024c0248a21005201240588093022e2b3c2488a608127162c0494049805204040588105023601242a580e303260c1406481410ec21bdc0c6404980920a044b681c303f2041a082c029020202c42a580e305320db4082816d021a045c0098a8920da29ba086c16d0716064c1828141038a419c08b8a7c820b04040248281021a00a408080b101c60124182810504de041a082c2810209041e1408980820b070c0e789ae81c7013404881c3156102c65268049020a02c40714101805201241408101020e3b443f787f30dd204c44b88a3b0c5e121409cc547077104c6024828102020e2413080910532041c76887ef0d5e44e40b6836d02d200a4184863b0261041e52680490502040408280b180522c6c0f580b10f95041614089be8203045c50681171302038c76881170fde1b7c0148a7f012a3f52049c3290125038e08b8a908193064c0eb40b18a621b7c58d80950c2a114a014c04900524034128813f017e041c0378010805301240808029012202c4064810501c63c0c3f7810d02da046c2138ad720da2b0a08dca4520da28aa086c1391345038e0718b26820b01347a991a3020a3c0c3fb86eb1e160ebc1828193132d032602480290c76040404880b1021a046c06484ef00f62b2a064ced10fde0324098816d084e13bc03d8a34826325c431786a504b22f1c149895e819328ac06489a2823713bc1bd410d809a3d4c0828169064e265a082c327137d04060588029130208cc537906d151213bc03d8a7681e325fc545817914d503a61938990819305b4352406186ce05a2014c81d07ce027c28e813d026e00a2024c04900c20e842ae90bf1f0604dc3e1825f021e059438080e9016203243e180b7147e2c542038af0819301240648a8501d30124030865b016203a410a84e915121f0c05b8af7162e101c52240e98e2e0182071d06d15fd01860718a3f0092038c03080b116460e340988b1480c3018406480b1150e281c53d8a5b071603c2071c0490192040405884e9164e080458b4061819239c412883990652145403c806106a20a9c24a40c9903a0f9c06385150a3e04f409b816501c6135400840bb8e16046a024c257022e03a4024832301270e6411d404981d2032408b80bb009204340828a69144e089c3178092820b02441b7816d020a403405b8e710a8a05343178f2d062201e44e4414d8d5e14443ac875b0e6a0ca4132410d81d239c42a280c90a62045c05d804d150e2bcc1c285970b02122403d83dc81d3012405d8117019203a40df80c881d305b404880e9021a2bcc0bb8a68821b402c048810d02820c140f34141a0120d5c0a0900b0a62) (q (ReplayFast.packedGroup 6 0x140487d90ef004e1e4c2468d5b01fa3a9c31480051caa181c8278e16801703a400591c701e5014e01280e90016007c47484f109ee13ec4dc89b31352125c1f5802700ae029c0a540278806469a010c0e90112070c493400b80b60084000800b00ca02ac07a801f013e009c09e855f00aa1b5c82a824700a60774186831713a5016e013800b027a007c27884f703862ab2013c01f0002002c032802107460c4c013855f0dae014e055809f00aa415432b8d03048e077481040278016009c010913d05a5009e005800122f9008600580651d46008400f81c315ed0086278800b804e014c1c3854b01d2008400f805b0a12247c1b3848d06b63b7431480b711fa3cb400583b680b7014c141802680a7023c07a80e9003e070c499402781d2007c000808f0386253200fc01f0a96009c04880530a6202ec7b7405380a603d4000863b0abe06dc00f4027804e023c074890b00b6038c46d853100022444314848d10660d0a02dc091004e03a4481836700020a72029c0271301007e00f80278002016c02980910c76025c01380651e061fd437b83b309f6158c4d484970855025e05a80c100b7014c02d809701d2152c78187f50dee04740488089071a142429888e70bee18ac24681aa81e723a48838946812f0244029805b01e60244029854b012d03ce1c682ad01d223843178f03004a14c476487ef095e1204385892d234a0d14079820501fd038e836814c80b703d402980e9004a02cc49b82bb11f9014e02d809100a6038c00089be81c702d402d80c19d46019205ac0010949016e00080e912a5009e7b7830f0e11007e54880018e2e024400f800101c6009c0ca84c0804f007c013805387da3dba013c027018e1e0400f806502a2000415683d50a7e016c278835f1371009e2ae8027003e019400086b305e202b41d989b9054a45b2013c00101c6268a00fc00101c6009c00f8174804f009c00f80e3126d007e071801e804f03a400082b511d240cc05a4001800203a401280ab0a86009c0ca86570166157440e808f0f86042c05b8045091a243c47e894b0a920e14113862d00a63f7410981e4804f009410f8001004e0c4c01280e9055a3e0c32b8f37008a13c406081730675030632b8f8301d615741d090bf0f8602cc40e854301561a0c029821305f211742334027804a087c074800106ce157440e80c105fa243a000c2ad01d200940558543020615643418001103a3e0c3e180530166195c0a382131dca0be423382231f49000634185590d66128c11a84df087a10fc2058001004e179c36781828207009407480e30abe087c08840e38e2e024408180e300ca3a8c086827f1371043629881910975040e27880e38af21f0c05b8029812200a447e890f06da089c047894b201e1524246862d01c624aa07acea30049038e14c83891fba143c180850c81c30e4c6b740c99d8a1d5c0318184818b25c44c681a912bd015e02b83eb087a03f472840ad89e2023e07480890122247c026c025015a0132044c4cd004a03a40478089043e45fa044c08f011203a415a88e90742157435984cd004a0ecc3d487b10e161bac88389470a7e02d449b86d30e2e43741f740b581d2075c193892b121e031407a4089855a03a40ba87170da6437483f90491d520224495858711fa23c40e087df077605fa047c4cd004a03a40478ea3126e254c030892b00aa45fa047c0e912a6023c156802501d223a415a848d0c520ecc1f488330f52243c495870b013e20741f391070a3a0904072894707e23aca047c0e912a602d415684cd004a03a42b384ef11d245fc49e816d092e023c40e83e70172147412e90f8811f00941f5849701d218a435784cd121e18ec1c68f0302561fbc04785211c861a5c17a408f8e5e125c1ed832511fa040c6fc9139011e08fa05ac0b501e102e6063828d01c102d607482c481630bfc064409786ce0af2012c025012e0a340b4810c812f0094058821501d201940a48549012e04fc48785690f4e398c78189528163009404b80e3035a1b4c67c4025804a02c440e85151cde1c5c05c40b180ca03a449b80e900ca024404b8367027e15240a482b7121d00960748097004202d40cf80e900ca24dc074802500ca02c40a088e7029e0f3a0a0c0b100ca03a44a180e90782151c032820911f902c6063839d01d205040328229050e09dc0e480b10f0215240a4812d0ad219dc3d886eb125606f407ac21911e102c6074846b0c4a02c205ac0970122019405a80f181d224da05ac0e9028201942a4814900ca0f4c48740b1828201940588485128502c6032918b12a5025e04b80b101e208540748065128603a403282910292152414680b5121d03c604b80b101c70a44074806501e20bcc4a1861f00ca05241df80e281e30a4414680e900ca009407a8907128203c44a240f581d201940a48549016a0632058c0b10e2e025c0588287017303a40df80650a76254a058c10d017202c404b87c30a5202fc06182468173043404880b101d219940328055017203d204bc097021b03a401280651296019408641bf80ca250a0bcc55d04b504362748946817304344a94097812e02e40b4c3e702d20164237416981d201940b481a3123d05a640e85150a3a0f9c06380e9004a157c156824102d205e484183c7093a10c4261417981d21c5c15681690c3e08c45ca806502f2) (ReplayFast.packedGroup 6 0x3abc0458007130210648248a7f141a121c21d8371012a1854752408b814e3abc542855701161264311408b8116013c011810d1d5e2a242798a76821b155c263410b8da23ab2045c5050042013c053808b1d5e008c110890881173abc8078a611d5e2a44757830d0216403c8d183a5011625f48a48f85140d022e757808b1301042e7ad8f3d150e25f4314855106d6063c79640a7809e0084053810b021e043411c8022821b0444010810b014e043c757900f234604341868211130104368d1810d12e9044601080a70216043c8078eaf1f0a0a24088830d0626293a088d1a315224524506410f809e3abc545890b05de043c4bf8f8514124524186831314ba00f4528410f9d5e013c485868b0e85042e053804f1d5e07b4282890b09f229d2053c04f021e029c221810a821f13ac08840a7809e029c24c810b89da008a053c04f014e02f62d78022814f3abc05385af1501029e0108eaf22061fbc38587430b5e3cf44bd404f821e3abc54885af02163abc0278f4b14c1013e0878eaf0c760e2c027811d03f641c2027c43b0aa218a4243838b022614cc0a8910303ee1fcc05b86e9201611dc027811f089e05b40b78b87014e1be405e411f9d5e2a2208ec629090e0e2c0898eaf023a29ac0fd900a823b10ec2a885330342113c532849b1809044e0878f4b1d5e16bc089853900920a0430b842f07ca00ac52b8a6714e218a453281a114d5044e7578a84821f043c088ceaf03da29da087ceaf021e1584542410f8cb63abc2758a88821b1d0c1088709061a398c8818a6282173abc53f40cd84560d941b140a3851a030204dc58521d9006652686151635001e23d80190136001c7db409b800e0b9c86c4007819a0e4c1bb817b0302145486c8189017e001c087800c80330e4c1bb809b02f6060428a90d9031200dc00c409b86ee028c04d824b03a5040e3ac873502ed03fe078861f1b8d03f6228876481eb11b468c40018002058a079c001222d01d600080748047000401140f1800244da074c0012129038e0008eaa81c3000447d40c58002282a060c001151902ee0008b18816b00044de40b380022b62056c001136d02ae0008b24814f00040cb409780022852048c0011239023e000894e8113000450f406780022732032c001161900960008a4a804301940108af701120092032c00115f6155c7da8aeb1d5e29bc0108af701122b8c29c862d09061ba43f9909f1fa22bfa010c08915c60084578806509f224da032c00115f6154c03285730a2e02240cd406580ce127c010808903360192033c00115f6154c7da8aeb0876023c4d1853702da019c0008afb0d5e154433987ef1e060242010c00115f6154c31185391d8212042518fb515d6022457186d115fe18a4010809714de0e3478181f70fe602dc3e68fbf05aa049c14789ec812f00047578afa804300042a88afb0042025a047c00115f6154c7da8aeb0a7a3e142b88a2b090218540478aff0aa2025e7af80919d5e29ba047c00115f6154c29e8fce8113000457d80890aa60764575800115f6126c395800101122bec24d8f59090e2bfc31485170aa601ec49b8eaf201e29bc0f8863b1586363c69281cb02c237244f6821b1bf102260008af715f607b457f80010a9e1abc57d849b0aae02247948eaf0b5e188c4d1852b14de2bac578816d071a18ac2508ffd0d7d02260008f3d15f5019e3688afe80cb24dc57184f915e1018e1a786c480c300044ff405b8b7a16aa02bc001143e19d452140558002445c157402b80561b442ba805381aa1f0a015c053164e3abc0e38ab10aa201e41c386bf0fee1bac01589fc80a7014c04980151d5e16bc31d807903d2280c5488adb1636072c31684871afa363c06b849b0f1a1d5c58783ff1b15014e0298055070e3e343fb86eb00560184049807913c50156049836b152e0c5403c89dc80a726e404989bf02522632014c0011491009e0008b28804b2b8c2758af0804328ac30a8aea803f000457d400b956a0006005801f0326065407480ad0002009447381c311b60bfc005801f032600940ca80e9015a239c01088dd201e041446f4025804a150c00580b3015600042a580ad01d2007c0ca894b11fa070c2ad890f004e0baa000c0e90016007c0ca800112a5007e00f80e90016064401481c3011e252a014c01f01d2002c0c8808f00a60154014857f129501561c9808f00020a441ed8375078624ac4a9890f12960cd42fb88f1016e0e42029c00b003e0644078404d86a60e3a01cc06300ce3eda00fc01f000201344d180e9004a23a4010898d00a6027c146816707ce070c08989b9025e265c05c80e5092e26a41ff803900e203146a2405381d21234010898d11d200942a58981071a1d543f887f30e8a1ba405689b9201e156c2fb80e1132e02dc096845f22221c84337843907fa13dc17482351365013607a854b0002157c36b80e9004a4154025893701660d9454f8a2b0c520134561812f05322bdc0e18a6f0c763074009404d81d2157c80780550221009e05b8084803f000400f4021809a04c200fcaff01ea26fa005c11f003e070c010800b09e22ac2010c0e90016007c04781c31235002e0298531097614c4074801f0002254c2a5800b127a13bc249894b0ad21e9c7318fd710a20082005c0250a6203a4005853f095200044a9840f092e0fac03e80ad1296))) (q (q (ReplayFast.packedGroup 6 0xbe2d780470aae188c1fd85c1005e027405f80491e8100be017803b036900be01d85c50b761704023872b0d520b1c01784e10f1a01360678048808f172402387b28097009405e4049869e425a01ccae709da2ba201ac9af09da26b2018c5190f35009603d802a800700ac0478003004a403c055402589e60052001c02b011e000405980250746038c001402580021f0c059801f070600ac0478001002a02dc06180bf018e030431680310eb21cd4134802501d100c61c1830d01ee06bc08280b50052002c08a82be804b18b424583a10eb21d7c39a87870f9a0bb40b5864b005202ac307828f09c210140dc400986920cf409d826a800b1d1c3a2873b0eba0832001d05b0cde0e8438b90490f863e0c0608029016e04b41c482ed0e721d140ea845f00c20cac0054001802a00ac01a80310006122c063807507ce207428f851502ce0e4c002849d013e0004128814501ca054c01d846704e6026c31a804d05850006018800303860f9c01a80750056003400086250586017c1a986311fc5000600a8003091620742a280010be219343e48e63004e1afc1c580b2800b001c03a83e70482207428f85150386059c09c8ced01fe02e4645800d0102432c19a80051b32056c1588090800300c400183e7002a00d403a83930386032402c802b000e090440e851f0a2a059c024800919da372407f80b919161f440068dcd0102000419a815b1b31002603a80c70726070c00383e70482207428f851502ce127406d809f0012119c139809b0c6a00e2004c0db000e019402c8075205200ec27f905301ca00243e8803880130024025856f004a324a004c009096a009602b8024809705c46228001066a056c043404980ea36f46758c891b6e3a4c24e8e9b01b630fc233817109fe16b44b8400380620e4c01a8075002a03cc31d8003009236f46e980c90bee108c06a8dc8809318ec07980750073106c6e94003809218ec0798031072600d403a802b0d3a1a8c1e18375007236f40018e491a9a33cc6ef8d9f05660584048403980721c6a001c0490bf20054079803500ea1a8c31d8cf31b3e083c02d81611afa000c6a640498c7603cc01a80751bc500c601a80750dae015436b803500ea0e74063804b1d263a54024822904ee112401580150062057c24e848b1b9d012636b8049005601aa024c0c7073a00ac00a81c30a4e13640c28049209a195a025c6d7006a01d4015801508d60b0c024835320aa11ac03540358056005401a862501e611ac0d186d70092012c035c01f0052009c0378edc806b005401a8393065601e4051848b004e01ac030407986e61802035c2d50fd63c0a01ac02b002a1b5c01a863b00d6012c31d86d71a6e01be00f80b5031e023a035c49d00dd00d636b802b002a01e404280c704f60e74809827d103a0f9c0e1851500be13447b68031006a076c10582f6806b0204090803500d5021603c86d7002a0a2c40e83e7038614543ab80d900a205f403540799d2a3a4c063839d007e01e414382291cf6140c224905709b901e61f3881d09b6147c28a8e930dae00ac00a8e9b00b201e47478081007600d4233849d09161de203cc1c31d2a3a4c063839d0dae0a2c03c808504ee3934105834a810b07f42f283310d5501e610783a880df122c722406b9a6e38cc6578c5502e201961ff80ac8057095c015403d87423fac03a82d88057040401e8393066e00ac19583731d1a0cb4148813701b2034c028806b0316163428f824e805700ac01e809300ea3dfc1a9807900ea0e4c26e80f30c760b6c0748d7c800707d434e80031bbe10a46f0404981e2187c24e848b1c8100f6015803d0dae045c06f8054807b00ac36b8015022e1e0c079863b1c8a105c719402b8056037c0698f4106b21e3409b8f290a320364046806a805700f42d7802b00de0fd47578f4b00f2420400a804f04ae18ec03280490f0639cc80583d704bd01963168dae809310742098db71aee36f406a826318c500ae140804907ca00aa01ec08b00410056032808b15c6021401e8065002a4704011408580ca00f4168808500ca00f42ab810b0a0a2b1c2768ac8810b0544032804f007a3e0c2ab83a1217e1acc757830d0da2102483f86590c1a03b4066403d812a019400a80bd010a02545878065009e0e1474190ab012a00f41868aca810b01947c289a9012a063c04a836b1cbe2c3a01ec065009e02541c28eaf07323d0409980b7010a029c51b8f470e761d7c1b48f4b127e0e141d780d1031e0c4c4d5803d154d029e04a8065010a3e1405889aa810b00fc03283991e8202dc7a5804f220615443fb8085200e1bac112833f1e16043c05880a6821f3e1451a40a792e2238c0ac8313130d0256032808b009e2b941c680a707323d0405b80950b5e0192053c065009e022c572838d014d02560fb8adc802b01942d78f4b012a014c03c8014812b019402783850aea1b4404a80648163019475783991e963d0449e818f0162035c168863b026633ca058c0651e96403c2ab893d0c462c142768b08814f16bc04ac08b15c62c3c580804f1e061fdc3758ff9159628d47c28e7d13520eac1d7818f0616008c03c89f4802b022c5718eaf02663d2c00a81e90c76013c4fa8f4b15962c3c18581cb1b0602c41998aa4811741c406a8f30809f022c30b808b000e013c7578a85121e260429a80fb0daa) (ReplayFast.packedGroup 6 0x11cc0318dad0c8236ba036c6d50001001674980048083370c0208db480cf440c3148e9080cb011c01e8cef0f4a33a2030c4990001016e24d8000801b019400680471c19015e6da803d1b8501266ca803d1b2d00a62b68216803f01cc77c400d80ca386a003c00101be1cac01280010aae019c06f800100b6015c0248013005e00c4014800d0b5e3cf48b18e5f001a063c003806100fa007a02dc05700b6004c31d802501be00040068d2500d6063c2d78f3d0c3e001c71d406b817a0002033cfb50045012602d80130c76037c00080670092155c0068fb50c3e006471d4067802600c403e802880b718b40174007800e25c202bc0310041015602a856d00b6015a032c015007a38b2027c04f009b0054026406380760fdc2c28fb880af015c684406196360184000855703c6000429e855701ba035c17540618062008400684ad13620184012802280c318ac1c686af02da063c15e83af0a16141c3ac875b0ebe135c51d8e630e6a13f40ce870b0f9a089c11686bb04ce46443248605099616a432885d901cd017e1ac826d00c5016e00a80351a0d015e01c8d2080ab344c00a8d2c80a314e4893404f9b5600f46dc404d808e369a025c035007236aa00ac421002901262458014808f106c00a4043882e0052020c415002900f62098014806b108c00a403386c2010a018c08b000100be0278000805b14f439480371ced00a60068294804f13e400a40059b8a00146e286450c8e376200bc7412169003e00780170101007e24780148023148c25384790021006e07c80fb1421004e7578000801711547dc4009896a058487840078c2a26c2002cdd10c86374a001c379001a02940dd835d04a9000600287170002007c01383870dae00140038003220618a43fb86eb00123a5400980291ff202ec0e183e7034a05140054013803e0e6c29380b500de448a004c0010dae001c6f14005800e00040608107000a15741d0800303163e0c05f814500d900162ae83a100060004060801f01660014047865b03163e0c009807f016e04b40d38060800b02cc000801f061a15741d080c10c5a000c1c2818b1f0602dc0968005001200bc16e401386d60da405a81650051002e05986b90156426433a8de6800f001c060862d0015001e0038717004d002e000801f001602cc1c1800d00520a5400981af061a023c03f802a8027003400080c1003e002c0598383000e009c01485410eb1002e00380270aba003401480750002007c08c8179211e01bc312814301960724060822702061442003c001003e0e1c006802906d2001c14580c1001602cc27e8759035e0c34012808e8017001c14580c10c5601d41988001003e00340148369040e0e6415080a1015607842a782bd058201bc05b818b0a2a1342003c0010d72003403a8295000e02cc11e80a100d5001e006800100c2007c01483690631000600d80270c52004c0598001001a0a4c051802900c210cc39d87f31fad000600d800100fa006c01386af002602cc1c58007016a05b41c9807900160a641b78fd70fde19c411287f30e761544314806109ba03a431d80c105b63f6401640138036000403e83930036004c03c800b07b600a40138629000e02d4030803101820f9c2c58b9504821a54047403184c218ec5ca84be8027001c05a801b07b600a41b880270aa218a40b6800107260a34149807501460dcc18e82a104a6046c113838d200e3e341d88013016e1fcc39681850e7615ec0a2829701761a5c3ec82c900e60b2c091401b8066006c2ae86d3221a4124018806680371b4c09a8075006a07cc1c9855d217e3e0c38b8007209219fc01e905b0796006c01880e10d06025c044897101f23b7c87440358aba443438b80310af20312018c71700620302019c6d31d5100c609a8003000e02d43e180b701660e24176873702da1c5c38e807500160a6489c8ba3005f01f4074402d8726072c6be826704d200341a480b70bee061402b812d05c900361438291001a00b401980f3213900b60068291004a01bc0068075004a42f405482bf02120a240d890b504890036006862d009d003600686d105e615d2006c557050e18ec006802f005a037c70b402d890200bc143863b001a00b400a8035082e383a016c0d301b200bc01682870c760034025803108f205740ab806d193e03ac66140358fd2108c70e402f805a0a1c31d804b1f0a009414780df006a01040178015083e10440238dff0fd237c2023c15b02aa011c0288cab0fd2328a023cccf0fd2331a017c0251f0a012c143863b005a00d4263807302ba011c77c802e808f058464b40419bf2056c0aa8ca7199603ac01b8051098e048a01ac0df005a0a1c31d804b1f0a009401a815d02ae188c6538397199500d601a8039883a005201ac0d301b2037c01682870c7600340258f850522131c039857500623ed4351878d015e1ddc22880410072063c01a4041888a111c628402d801a0a1c31d8d0d046e037c06c80d31a4a30cc62d802d088e020c04c86ef0ed61d4c69487e901e900be0b08157197d00360128557005e037406b849909363d040c38f4303de0d64024839900821d4429c800d008b128c7df402f8aae3e1401280470c4615c401780450b1e11043c6804d031100be01785750d3e011c02d8379059a0d5c02a405b805e0094147829106720e6402ac0d31e81)) (q (ReplayFast.packedGroup 5 0xe000806100161e94008806b000e40a402d8079007e0034896816102ba055c0078dbb008e32a466680031bf9003e006800b00c21e94003800f1d7636e2007c05b001640a403087a5000e00340238001002201ac896815702ba058401f80791b36323465c8003897212cc001400d8016016c030803b07ee00cc000400b80b6001c027800b0d460094035807901aa0004003808b00560e6401786970492315c03b816102ba138c3168c968017016c0038056801300646ee4001805600043f4800b0002016c030800907e6001c3518025009201ac006816100c900360b08cea8017002c0038de31b86035423a8c6680171fa4000c05b001e3db4000800d00c200241f980db000e37446208dab003a35e422585e701aa00940148dd3001601ac131802714f5003e02d806100120fcc003804e80030184228801d00b60184004800f000200340168e4a801b016c030800907e6001c006800108a2006a007c0611f790036006805b000e11cc026400d80b6001c0068641002a36ba006c05b00c60032004c0131d26002400785850042392c00e802d9c5e035423a8c6c8043001c0098e930012003c00c858500b637740d9801b803a010200ccdd70c82378a007c01301b6001c2f8847f001e00c400c400f8b6e00240038ddc8013004c2c280db00c2016c0038001003a01a402785f10b7a11fc2fe86a300da0064012800f00d600b4004873112e216e400d8ca1007a327200cc061090200840338018802702440098fa68067024c749402b8026014c31d401d80b63ee200bc0130c75004602d802a8007413401b8399028a0662000c0070072017c00e80790c3e022406d802501aa016400b80450e62000400880710006010c0c540018072035400380db00f601e430f80010066182430c80850859007603c801d01de400c000405f807201e406a8186807311447dc803880870d3c02f403987c600d42db80fd00e20fdc03780250d4601cc0b0806a806b00e401a80988073026c02180391c15026e04d8e12813b37ac00a8df4813700f47134099808e005470440458106020402240738132010c03940999bd600f46f74097812e010c01c8da6812f36dc01e8da880c70054031402998ca005463040018052000202ac055000101460288000805b00b40004017802e000204ac72b0001024e2b0800081230874000408f821a0002046c5af000101de03b800081173d0400040899f0a0002043cf3d000102167a180008107154c00040818a72000203fc555000101f62b8800080f715b400040798ad6000203ac53d000101ce01c8de880df01bc68a803d1a0d01be02180391a09018e0008499000e) (ReplayFast.packedGroup 3 0x8d001200140018001004a008c017808f000e18b46798157003e32ea004c001004a008c01780070c5a33cc0ae8c908003000404a8016800b000404340038002000c0468069010201f403f83e300760fdc004800700090026001808d0f49000e0008007012e1d3c003804b00020094035803500ba000c03a808100aa05840ae809d00120494198867c8013326c00a8ca48007000403e80830f050006000808101b6018402d80d5000600743c18e73004a161404184a31ed611c402883f701d61034175910480070004030805b000e002c3d2803b20520fdc00180330011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25374 : (runProg 6 (evenMask 217) (s25374,get4 s25374 0) p25374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h24 h39 h44 h56 h62 h64 h68 h72 h79 h80 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25374 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4066,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z5411,Z1017,Z1017⟩,⟨Z1789,Z6608,Z1789,Z1789⟩,⟨(R Z2677 u120 120),Z7725,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u68 Z191 68),Z4442,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1200,Z5558,Z1200,Z1200⟩,⟨Z2030,(R Z7215 u24 24),Z2030,Z2030⟩,(R u124 Z3030 124)⟩,⟨⟨Z483,Z4967,Z483,Z483⟩,⟨Z1412,(R (R Z5759 u62 62) u126 126),Z1412,Z1412⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7442 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3422⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5113 u62 62) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1553,(R (R Z6303 u24 24) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2499 49),(R (R Z7577 u24 24) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4115 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1035 68),(R (R Z5452 u62 62) u126 126),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z1832 44),Z6704,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2785 u126 126),Z7761,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z281,Z4556,Z281,Z281⟩,⟨(R u93 Z1281 93),Z5607,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z7260,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3093 124)⟩,⟨⟨Z506,Z4990,Z506,Z506⟩,⟨(R u124 Z1443 124),(R (R Z5845 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),(R Z7462 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5142,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6400 u64 64),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2522,(R Z7640 u24 24),Z2522,Z2522⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4184 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1117 u24 24),Z5493,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1920 u103 103),(R Z6976 u24 24),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2841 56),(R Z7811 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4666 u62 62) u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1352,Z5658,Z1352,Z1352⟩,⟨(R Z2183 u108 108),(R Z7352 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3237⟩,⟨⟨(R u79 Z545 79),Z5023,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1473 29),Z6116,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),(R Z7501 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3572⟩,⟨⟨Z931,Z5314,Z931,Z931⟩,⟨Z1650,(R Z6464 u24 24),Z1650,Z1650⟩,⟨(R u113 Z2554 113),(R Z7658 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5530 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1972,(R Z7108 u24 24),Z1972,Z1972⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4910,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1384,Z5711,Z1384,Z1384⟩,⟨(R Z2237 u108 108),(R Z7419 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3324⟩,⟨⟨(R u44 Z584 44),Z5087,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1497 93),Z6212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2442 44),(R Z7538 u64 64),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3618⟩,⟨⟨Z970,Z5357,Z970,Z970⟩,⟨Z1723,(R Z6532 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R Z7683 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1022,Z5425,Z1022,Z1022⟩,⟨(R Z1814 u103 103),Z6620,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),Z7733,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4464 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1232,(R (R Z5575 u62 62) u126 126),Z1232,Z1232⟩,⟨(R u39 Z2035 39),(R Z7229 u24 24),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3034 124)⟩,⟨⟨Z491,Z4972,Z491,Z491⟩,⟨Z1416,(R (R Z5777 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u45 Z2299 45),(R Z7447 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5120,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1564 29),(R Z6344 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z7596 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4120,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z5458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R (R Z6934 u24 24) u80 80),Z1850,Z1850⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7771,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4582 u62 62) u126 126),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1293 93),Z5618,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z7278,Z2136,Z2136⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z510,Z4997,Z510,Z510⟩,⟨(R u124 Z1449 124),(R (R Z5868 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7475 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3510⟩,⟨⟨Z894,(R (R Z5155 u62 62) u126 126),Z894,Z894⟩,⟨(R Z1627 u24 24),Z6416,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2526 49),(R Z7644 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z4270,Z88,Z88⟩,⟨Z1133,(R (R Z5501 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1940,Z6984,Z1940,Z1940⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7835,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4687 u62 62) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1356,Z5666,Z1356,Z1356⟩,⟨Z2187,(R Z7369 u64 64),Z2187,Z2187⟩,Z3258⟩,⟨⟨(R u79 Z555 79),Z5042,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1477 29),Z6136,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7506 u24 24),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3581⟩,⟨⟨Z936,Z5320,Z936,Z936⟩,⟨(R Z1656 u80 80),(R Z6479 u24 24),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2558 113),(R Z7663 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4350,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1171 u24 24),Z5535,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1976,(R Z7127 u64 64),Z1976,Z1976⟩,(R u124 Z2987 124)⟩,⟨⟨(R u1 Z421 1),(R (R Z4919 u62 62) u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1392,Z5719,Z1392,Z1392⟩,⟨(R u44 Z2243 44),(R (R Z7424 u24 24) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3335⟩,⟨⟨(R u68 Z599 68),Z5093,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1502 29),(R Z6231 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2459 u64 64),Z7543,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3633⟩,⟨⟨Z983,Z5367,Z983,Z983⟩,⟨Z1737,Z6552,Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z7688,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4087,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1027 68),Z5436,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1819,Z6660,Z1819,Z1819⟩,⟨(R u56 Z2738 56),(R Z7740 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z256,(R (R Z4508 u62 62) u126 126),Z256,Z256⟩,⟨(R u72 Z1241 72),(R (R Z5586 u62 62) u126 126),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u56 Z2044 56),(R Z7234 u24 24),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3079 124)⟩,⟨⟨Z497,Z4978,Z497,Z497⟩,⟨Z1424,Z5796,Z1424,Z1424⟩,⟨(R u45 Z2310 45),(R Z7451 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3472⟩,⟨⟨Z790,Z5128,Z790,Z790⟩,⟨(R u93 Z1581 93),Z6368,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z7625,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5466,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u68 Z1857 68),(R Z6941 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2828,Z7789,Z2828,Z2828⟩⟩,⟨⟨Z291,Z4599,Z291,Z291⟩,⟨Z1321,(R (R Z5641 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u44 Z2151 44),(R Z7298 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z534 u15 15),Z5005,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u124 Z1454 124),Z6068,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2333 45),(R (R Z7482 u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3531⟩,⟨⟨Z906,(R (R Z5163 u62 62) u126 126),Z906,Z906⟩,⟨(R (R Z1631 u24 24) u64 64),Z6440,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7649 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4280,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,Z5515,Z1139,Z1139⟩,⟨Z1947,Z7027,Z1947,Z1947⟩,⟨(R u49 Z2908 49),(R Z7847 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4703 u62 62) u126 126),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1360,Z5687,Z1360,Z1360⟩,⟨(R u44 Z2197 44),Z7390,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3296 124)⟩,⟨⟨Z565,Z5050,Z565,Z565⟩,⟨(R u93 Z1485 93),Z6156,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7510 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3591⟩,⟨⟨Z953,Z5335,Z953,Z953⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6492 u24 24) u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7673 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z4374,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨Z1181,Z5541,Z1181,Z1181⟩,⟨(R u39 Z1989 39),(R Z7166 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3012⟩,⟨⟨(R Z455 u77 77),(R (R Z4950 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1400,(R (R Z5736 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u44 Z2249 44),(R (R Z7429 u24 24) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3376⟩,⟨⟨Z682,(R (R Z5100 u62 62) u126 126),Z682,Z682⟩,⟨(R u29 Z1508 29),Z6252,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7560 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3641⟩,⟨⟨Z988,Z5375,Z988,Z988⟩,⟨Z1756,Z6572,Z1756,Z1756⟩,⟨Z2628,Z7701,Z2628,Z2628⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1031 68),Z5443,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1824,Z6680,Z1824,Z1824⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7747 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4547 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),Z5601,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2071 72),(R Z7247 u64 64),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u124 Z3085 124)⟩,⟨⟨Z502,Z4984,Z502,Z502⟩,⟨(R Z1437 u60 60),(R (R Z5809 u62 62) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2315 109),(R Z7457 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5137,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6384,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2516 113),(R Z7635 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4170,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1102,Z5475,Z1102,Z1102⟩,⟨Z1871,Z6963,Z1871,Z1871⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7807 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u39 Z316 39),Z4619,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1335,(R (R Z5652 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2171,(R Z7337 u24 24),Z2171,Z2171⟩,Z3211⟩,⟨⟨Z541,Z5011,Z541,Z541⟩,⟨Z1460,Z6088,Z1460,Z1460⟩,⟨(R u109 Z2356 109),(R Z7486 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3539⟩,⟨⟨Z921,(R (R Z5181 u62 62) u126 126),Z921,Z921⟩,⟨Z1641,(R Z6451 u24 24),Z1641,Z1641⟩,⟨(R u113 Z2550 113),(R Z7654 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4306 u62 62) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1144,Z5523,Z1144,Z1144⟩,⟨Z1963,(R Z7074 u80 80),Z1963,Z1963⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 (R u68 Z391 68) 72),(R (R Z4732 u62 62) u126 126),(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1375,(R (R Z5700 u62 62) u126 126),Z1375,Z1375⟩,⟨Z2230,(R Z7407 u80 80),Z2230,Z2230⟩,Z3318⟩,⟨⟨(R u44 Z575 44),Z5075,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1490 93),Z6192,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z7521 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3614⟩,⟨⟨Z962,Z5346,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7678 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3850⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),(R (R Z4415 u62 62) u126 126),(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1196,Z5550,Z1196,Z1196⟩,⟨(R u39 Z2000 39),(R Z7199 u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R Z3022 u60 60)⟩,⟨⟨Z471,Z4960,Z471,Z471⟩,⟨Z1408,Z5742,Z1408,Z1408⟩,⟨(R u44 Z2257 44),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3386⟩,⟨⟨Z714,Z5105,Z714,Z714⟩,⟨(R u93 Z1531 93),Z6284,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),(R Z7572 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3647⟩,⟨⟨Z998,Z5397,Z998,Z998⟩,⟨Z1762,Z6592,Z1762,Z1762⟩,⟨(R u124 Z2663 124),Z7708,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4070,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1018 68),(R (R Z5417 u62 62) u126 126),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1799,Z6612,Z1799,Z1799⟩,⟨(R u49 Z2682 49),(R Z7726 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4446,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1228,Z5566,Z1228,Z1228⟩,⟨(R u39 Z2031 39),Z7217,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z486,Z4968,Z486,Z486⟩,⟨Z1413,Z5768,Z1413,Z1413⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z7443 u64 64) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3427⟩,⟨⟨(R Z722 u77 77),Z5114,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1554 29),(R (R Z6304 u24 24) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z7584,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4116 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z5453,Z1037,Z1037⟩,⟨(R u44 Z1835 44),(R Z6708 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7762 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z284 72),Z4563,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1286 93),Z5611,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z7261,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3096 124)⟩,⟨⟨Z507,Z4991,Z507,Z507⟩,⟨Z1445,(R (R Z5852 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R Z7463 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5146 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z6403 u24 24),Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R Z7641 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4188,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1119 u24 24),Z5494,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,(R Z6979 u24 24),Z1924,Z1924⟩,⟨(R u56 Z2843 56),Z7813,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z4667 u62 62) u126 126),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1353,(R (R Z5661 u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2184 u108 108),Z7358,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3246⟩,⟨⟨Z548,(R (R Z5027 u62 62) u126 126),Z548,Z548⟩,⟨(R u29 Z1474 29),(R Z6124 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R Z7502 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3574⟩,⟨⟨Z932,Z5315,Z932,Z932⟩,⟨(R Z1653 u80 80),(R Z6472 u24 24),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z5531,Z1167,Z1167⟩,⟨Z1973,(R Z7109 u24 24),Z1973,Z1973⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z406,Z4911,Z406,Z406⟩,⟨Z1385,(R (R Z5715 u62 62) u126 126),Z1385,Z1385⟩,⟨(R Z2238 u108 108),(R Z7421 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3325⟩,⟨⟨(R Z586 u4 4),Z5089,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6216,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u44 Z2446 44),Z7540,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3619⟩,⟨⟨Z971,(R (R Z5361 u62 62) u126 126),Z971,Z971⟩,⟨Z1733,Z6536,Z1733,Z1733⟩,⟨(R u113 Z2605 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1023 68),Z5426,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1815,Z6624,Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z7735,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4470,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u72 Z1233 72),Z5576,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7230 u24 24),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3035 124)⟩,⟨⟨Z492,Z4973,Z492,Z492⟩,⟨Z1418,Z5778,Z1418,Z1418⟩,⟨(R u45 Z2303 45),(R Z7448 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3452⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5121,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1566 29),(R Z6356 u24 24),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z7601,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4126,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1851 68),(R Z6935 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2796 56),(R Z7775 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4583 u62 62) u126 126),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1304,(R (R Z5623 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u44 Z2138 44),Z7279,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z511,(R (R Z5000 u62 62) u126 126),Z511,Z511⟩,⟨Z1450,Z6036,Z1450,Z1450⟩,⟨Z2329,(R Z7477 u80 80),Z2329,Z2329⟩,Z3512⟩,⟨⟨Z895,Z5156,Z895,Z895⟩,⟨(R (R Z1628 u24 24) u64 64),Z6420,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7646 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4274,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,Z5502,Z1134,Z1134⟩,⟨Z1943,Z6988,Z1943,Z1943⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7839 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4688 u62 62) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,(R (R Z5670 u62 62) u126 126),Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z7373,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3260⟩,⟨⟨(R u79 Z556 79),(R (R Z5045 u62 62) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1481 29),Z6140,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2385 45),(R Z7507 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3582⟩,⟨⟨Z941,Z5321,Z941,Z941⟩,⟨(R Z1657 u80 80),(R Z6480 u24 24),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2575,(R Z7664 u24 24),Z2575,Z2575⟩,Z3827⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R (R Z4362 u62 62) u126 126),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R Z1172 u24 24),Z5536,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1983 39),Z7147,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z434 65),Z4939,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5723 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u44 Z2244 44),(R (R Z7425 u24 24) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3339⟩,⟨⟨(R u68 Z605 68),Z5095,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1503 29),(R Z6232 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,Z7544,Z2469,Z2469⟩,Z3635⟩,⟨⟨Z984,Z5368,Z984,Z984⟩,⟨Z1749,Z6556,Z1749,Z1749⟩,⟨(R u113 Z2615 113),Z7689,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,Z5437,Z1028,Z1028⟩,⟨(R u44 Z1820 44),Z6664,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2747 56),Z7742,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z264,Z4534,Z264,Z264⟩,⟨(R u72 Z1244 72),Z5588,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u56 Z2047 56),(R Z7236 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3080 124)⟩,⟨⟨Z498,Z4979,Z498,Z498⟩,⟨Z1425,Z5797,Z1425,Z1425⟩,⟨(R u45 Z2312 45),(R (R Z7452 u64 64) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3489⟩,⟨⟨Z793,Z5131,Z793,Z793⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6369,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2513 113),(R Z7629 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1088 93),Z5467,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u68 Z1860 68),(R Z6942 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2831,(R Z7793 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z293,(R (R Z4614 u62 62) u126 126),Z293,Z293⟩,⟨Z1322,Z5642,Z1322,Z1322⟩,⟨(R u44 Z2152 44),(R Z7305 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z536,Z5006,Z536,Z536⟩,⟨(R u124 Z1455 124),Z6072,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2334 45),(R Z7483 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3534⟩,⟨⟨Z907,(R (R Z5176 u62 62) u126 126),Z907,Z907⟩,⟨(R (R Z1632 u24 24) u64 64),Z6444,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7650 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4286,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z5516,Z1140,Z1140⟩,⟨Z1948,Z7029,Z1948,Z1948⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 (R u68 Z385 68) 72),(R (R Z4704 u62 62) u126 126),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1368,(R (R Z5691 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u44 Z2198 44),(R (R Z7399 u24 24) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u44 Z569 44),(R (R Z5056 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1486 93),(R Z6168 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R (R Z7511 u24 24) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3594⟩,⟨⟨Z958,Z5340,Z958,Z958⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6496,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R Z7674 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4378,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨Z1184,Z5544,Z1184,Z1184⟩,⟨(R u39 Z1990 39),(R (R Z7190 u24 24) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3015⟩,⟨⟨Z459,Z4953,Z459,Z459⟩,⟨Z1402,Z5737,Z1402,Z1402⟩,⟨(R u44 Z2251 44),(R (R Z7430 u24 24) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3382⟩,⟨⟨Z694,Z5101,Z694,Z694⟩,⟨(R u93 Z1527 93),Z6256,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7567 u24 24),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3642⟩,⟨⟨Z989,Z5376,Z989,Z989⟩,⟨Z1759,Z6580,Z1759,Z1759⟩,⟨(R u56 Z2647 56),(R Z7704 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4102,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1032 68),Z5447,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u44 Z1826 44),(R Z6688 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7754,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4548 u62 62) u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1260 29),Z5602,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u72 Z2074 72),Z7249,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 Z3087 124)⟩,⟨⟨Z503,Z4985,Z503,Z503⟩,⟨(R Z1438 u60 60),(R (R Z5816 u62 62) u126 126),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2316 109),(R Z7458 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5138,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z6388,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),(R Z7637 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4172,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,(R (R Z5479 u62 62) u126 126),Z1105,Z1105⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6971 u24 24),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7808,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u39 Z319 39),Z4620,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1347,Z5654,Z1347,Z1347⟩,⟨Z2179,(R Z7339 u24 24),Z2179,Z2179⟩,(R Z3233 u64 64)⟩,⟨⟨Z542,Z5014,Z542,Z542⟩,⟨(R u29 Z1468 29),Z6092,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R (R Z7488 u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3540⟩,⟨⟨Z926,Z5182,Z926,Z926⟩,⟨Z1643,(R Z6452 u24 24),Z1643,Z1643⟩,⟨(R u113 Z2551 113),(R Z7655 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4308 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1145,Z5525,Z1145,Z1145⟩,⟨Z1967,(R Z7078 u80 80),Z1967,Z1967⟩,Z2946⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z4907,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1380,(R (R Z5707 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2233,(R Z7409 u80 80),Z2233,Z2233⟩,Z3319⟩,⟨⟨Z577,Z5076,Z577,Z577⟩,⟨(R u93 Z1492 93),Z6196,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7523,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3615⟩,⟨⟨Z967,Z5347,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6520,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7680 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),(R (R Z4416 u62 62) u126 126),(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1197,Z5552,Z1197,Z1197⟩,⟨(R u39 Z2001 39),(R Z7200 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z3023 u60 60)⟩,⟨⟨Z472,Z4961,Z472,Z472⟩,⟨Z1409,(R (R Z5745 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u44 Z2260 44),(R Z7434 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3413⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5106,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z6288,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),(R Z7573 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3649⟩,⟨⟨Z1004,(R (R Z5401 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1763,Z6596,Z1763,Z1763⟩,⟨(R u124 Z2668 124),(R Z7711 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1019,Z5420,Z1019,Z1019⟩,⟨Z1800,Z6613,Z1800,Z1800⟩,⟨Z2705,Z7728,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z221 65),Z4450,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1229,(R (R Z5570 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u39 Z2032 39),Z7224,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3032 124)⟩,⟨⟨Z488,Z4969,Z488,Z488⟩,⟨Z1414,(R (R Z5772 u62 62) u126 126),Z1414,Z1414⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7444 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3430⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5115,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1555 29),(R Z6328 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z7587 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,Z5455,Z1042,Z1042⟩,⟨Z1845,(R Z6712 u64 64),Z1845,Z1845⟩,⟨Z2787,(R Z7767 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z285 72),Z4564,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1287 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z7266,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z508,Z4992,Z508,Z508⟩,⟨(R u124 Z1446 124),(R (R Z5855 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2323 109),(R Z7464 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5147,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1612,(R Z6404 u24 24),Z1612,Z1612⟩,⟨(R u49 Z2524 49),(R (R Z7642 u24 24) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4262,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R (R Z5497 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1936,(R Z6980 u24 24),Z1936,Z1936⟩,⟨(R u56 Z2846 56),(R Z7814 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4668 u62 62) u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1354,Z5662,Z1354,Z1354⟩,⟨(R Z2185 u108 108),(R Z7361 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3254⟩,⟨⟨(R u79 Z550 79),Z5028,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1475 29),Z6128,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,(R Z7503 u24 24),Z2382,Z2382⟩,Z3575⟩,⟨⟨Z933,Z5316,Z933,Z933⟩,⟨Z1654,(R Z6476 u24 24),Z1654,Z1654⟩,⟨(R u113 Z2556 113),(R Z7661 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4332,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1169 u24 24),Z5532,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1974,(R Z7112 u24 24),Z1974,Z1974⟩,(R u124 Z2975 124)⟩,⟨⟨(R u1 Z408 1),Z4912,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,Z5716,Z1386,Z1386⟩,⟨(R Z2239 u108 108),(R (R Z7422 u64 64) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3326⟩,⟨⟨(R u68 Z593 68),Z5090,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1500,Z6224,Z1500,Z1500⟩,⟨(R u44 Z2448 44),Z7541,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3620⟩,⟨⟨Z979,Z5363,Z979,Z979⟩,⟨Z1735,Z6540,Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R (R Z7686 u24 24) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,(R (R Z5429 u62 62) u126 126),Z1024,Z1024⟩,⟨(R Z1817 u103 103),(R Z6628 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z7736,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4506 u62 62) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u72 Z1235 72),(R (R Z5579 u62 62) u126 126),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7232 u24 24),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3044⟩,⟨⟨Z495,Z4974,Z495,Z495⟩,⟨Z1419,(R (R Z5781 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2305 45),(R Z7449 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3455⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5125 u62 62) u126 126),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1568 29),Z6360,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z7607,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z5463,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u68 Z1854 68),(R Z6936 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7782,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4584 u62 62) u126 126),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1307,Z5632,Z1307,Z1307⟩,⟨(R u44 Z2140 44),Z7285,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z512,Z5002,Z512,Z512⟩,⟨Z1451,(R Z6056 u24 24),Z1451,Z1451⟩,⟨(R u45 Z2330 45),(R (R Z7478 u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩,⟨⟨Z897,Z5158,Z897,Z897⟩,⟨(R Z1629 u64 64),Z6428,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2528 49),(R Z7647 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4275,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1135,(R (R Z5508 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1945,(R Z6991 u64 64),Z1945,Z1945⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7844,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),(R (R Z4701 u62 62) u126 126),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1358,Z5671,Z1358,Z1358⟩,⟨Z2189,Z7383,Z2189,Z2189⟩,Z3261⟩,⟨⟨(R u79 Z557 79),Z5046,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1483 29),Z6148,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7508 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3585⟩,⟨⟨Z943,Z5322,Z943,Z943⟩,⟨(R Z1658 u80 80),(R Z6484 u24 24),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2577 49),(R Z7665 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),(R (R Z4363 u62 62) u126 126),(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R Z1173 u24 24),Z5537,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1984 39),(R Z7162 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z446 65),Z4943,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z5732,Z1395,Z1395⟩,⟨(R u44 Z2246 44),(R (R Z7426 u24 24) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3373⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5096,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z6240,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,(R Z7545 u64 64),Z2475,Z2475⟩,Z3637⟩,⟨⟨Z985,(R (R Z5371 u62 62) u126 126),Z985,Z985⟩,⟨Z1751,Z6564,Z1751,Z1751⟩,⟨(R u113 Z2616 113),(R Z7696 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1029 68),Z5438,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1821,(R Z6672 u64 64),Z1821,Z1821⟩,⟨(R u56 Z2750 56),Z7743,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z267,Z4536,Z267,Z267⟩,⟨(R Z1249 u120 120),Z5592,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2067,(R (R Z7237 u24 24) u64 64),Z2067,Z2067⟩,(R u124 Z3082 124)⟩,⟨⟨Z500,Z4980,Z500,Z500⟩,⟨Z1427,(R (R Z5800 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u109 Z2313 109),(R Z7453 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3491⟩,⟨⟨Z796,Z5132,Z796,Z796⟩,⟨(R u93 Z1583 93),Z6371,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2514 113),(R Z7633 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4155,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1091,(R (R Z5471 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u68 Z1863 68),(R Z6944 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7795 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z298,(R (R Z4615 u62 62) u126 126),Z298,Z298⟩,⟨Z1323,(R (R Z5645 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2156,(R Z7308 u24 24),Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z537 u15 15),Z5007,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u124 Z1457 124),Z6080,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2336 45),(R Z7484 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3536⟩,⟨⟨Z908,Z5177,Z908,Z908⟩,⟨Z1637,(R Z6448 u64 64),Z1637,Z1637⟩,⟨(R u49 Z2532 49),(R (R Z7651 u24 24) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4290,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R (R Z5519 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1950,(R Z7033 u64 64),Z1950,Z1950⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z4730 u62 62) u126 126),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1369,Z5692,Z1369,Z1369⟩,⟨(R u44 Z2199 44),(R Z7402 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3309 124)⟩,⟨⟨Z571,Z5073,Z571,Z571⟩,⟨(R u93 Z1488 93),Z6180,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z7514,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3596⟩,⟨⟨Z959,Z5342,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6500,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7675 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u68 Z181 68),(R (R Z4413 u62 62) u126 126),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1190,Z5545,Z1190,Z1190⟩,⟨(R u39 Z1996 39),(R Z7192 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3018⟩,⟨⟨Z460,Z4955,Z460,Z460⟩,⟨Z1406,Z5738,Z1406,Z1406⟩,⟨(R u44 Z2253 44),(R (R Z7431 u24 24) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3384⟩,⟨⟨Z695,Z5103,Z695,Z695⟩,⟨(R u93 Z1528 93),Z6264,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7568 u24 24),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3644⟩,⟨⟨Z991,(R (R Z5380 u62 62) u126 126),Z991,Z991⟩,⟨Z1760,Z6584,Z1760,Z1760⟩,⟨(R Z2652 u60 60),Z7706,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1033,Z5448,Z1033,Z1033⟩,⟨(R u44 Z1829 44),(R Z6697 u64 64),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2783 u120 120),Z7755,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4551,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1261 29),Z5603,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7252,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3089 124)⟩,⟨⟨Z504,Z4986,Z504,Z504⟩,⟨Z1440,(R (R Z5841 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R Z7459 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5139,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6392,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2519 113),(R Z7638 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4182 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R Z6972 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7809,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4651,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1348,Z5656,Z1348,Z1348⟩,⟨Z2180,(R (R Z7342 u24 24) u64 64),Z2180,Z2180⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z543 79),(R (R Z5019 u62 62) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1469 29),(R Z6099 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),(R Z7489 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3543⟩,⟨⟨Z927,(R (R Z5185 u62 62) u126 126),Z927,Z927⟩,⟨Z1645,(R Z6456 u24 24),Z1645,Z1645⟩,⟨(R u113 Z2552 113),(R Z7656 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4310,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,Z5526,Z1146,Z1146⟩,⟨Z1969,(R Z7080 u80 80),Z1969,Z1969⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R u72 Z395 72),Z4908,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1381,Z5708,Z1381,Z1381⟩,⟨Z2235,(R (R Z7411 u24 24) u80 80),Z2235,Z2235⟩,Z3320⟩,⟨⟨(R u44 Z578 44),Z5078,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u93 Z1493 93),Z6200,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7530 u64 64),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3616⟩,⟨⟨Z968,(R (R Z5350 u62 62) u126 126),Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6524,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4422,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1198,Z5553,Z1198,Z1198⟩,⟨(R u39 Z2002 39),(R Z7203 u24 24),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R Z3024 u60 60)⟩,⟨⟨Z475,(R (R Z4964 u62 62) u126 126),Z475,Z475⟩,⟨Z1410,Z5746,Z1410,Z1410⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z7435 u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3417⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5108,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),(R Z6292 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),(R Z7574 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3651⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R (R Z5406 u62 62) u126 126),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨Z1765,(R Z6599 u64 64),Z1765,Z1765⟩,⟨(R u124 Z2669 124),Z7718,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4078,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1021 68),Z5424,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1813 u103 103),Z6616,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7731 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4462 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u72 Z1230 72),Z5571,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7227 u24 24),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3033 124)⟩,⟨⟨Z489,Z4970,Z489,Z489⟩,⟨Z1415,Z5773,Z1415,Z1415⟩,⟨(R u45 Z2297 45),(R Z7445 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3434⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5117,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1557 29),(R Z6333 u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z7589,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4119,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z5457,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u68 Z1848 68),(R Z6905 u24 24),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7770,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u72 Z286 72),Z4568,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1292 93),Z5616,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z7268,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z509,Z4996,Z509,Z509⟩,⟨(R u124 Z1448 124),(R (R Z5862 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2325 109),(R Z7466 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5151,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1618,Z6412,Z1618,Z1618⟩,⟨(R u49 Z2525 49),(R Z7643 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4266,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z5498,Z1128,Z1128⟩,⟨Z1937,(R (R Z6981 u24 24) u64 64),Z1937,Z1937⟩,⟨(R u56 Z2852 56),(R Z7816 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z4686 u62 62) u126 126),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1355,Z5665,Z1355,Z1355⟩,⟨(R Z2186 u108 108),Z7366,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3255⟩,⟨⟨(R u79 Z551 79),(R (R Z5040 u62 62) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1476 29),Z6132,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),(R Z7504 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3577⟩,⟨⟨Z934,Z5317,Z934,Z934⟩,⟨(R Z1655 u80 80),(R Z6477 u24 24),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R Z7662 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4346,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1170 u24 24),Z5533,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1975,(R (R Z7117 u24 24) u64 64),Z1975,Z1975⟩,(R u124 Z2986 124)⟩,⟨⟨(R u1 Z414 1),Z4915,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z5718,Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R (R Z7423 u24 24) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3328⟩,⟨⟨Z594,Z5091,Z594,Z594⟩,⟨(R u29 Z1501 29),Z6228,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 Z2453 44),Z7542,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3632⟩,⟨⟨Z980,Z5366,Z980,Z980⟩,⟨Z1736,Z6548,Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R (R Z7687 u24 24) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4086,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1025 68),Z5431,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1818,Z6656,Z1818,Z1818⟩,⟨Z2734,Z7737,Z2734,Z2734⟩⟩,⟨⟨Z247,(R (R Z4507 u62 62) u126 126),Z247,Z247⟩,⟨(R u72 Z1239 72),Z5580,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u56 Z2042 56),(R Z7233 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3051⟩,⟨⟨Z496,(R (R Z4977 u62 62) u126 126),Z496,Z496⟩,⟨Z1421,(R (R Z5788 u62 62) u126 126),Z1421,Z1421⟩,⟨(R u45 Z2309 45),(R Z7450 u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3458⟩,⟨⟨Z789,Z5126,Z789,Z789⟩,⟨(R u93 Z1580 93),Z6364,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),Z7608,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z5464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R Z6938 u80 80),Z1856,Z1856⟩,⟨(R u39 Z2807 39),(R Z7786 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z290,Z4595,Z290,Z290⟩,⟨Z1309,(R (R Z5636 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u44 Z2150 44),(R Z7289 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z522,Z5003,Z522,Z522⟩,⟨(R u124 Z1452 124),Z6060,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2331 45),(R Z7481 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3528⟩,⟨⟨Z905,Z5159,Z905,Z905⟩,⟨(R (R Z1630 u24 24) u64 64),Z6432,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7648 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4276,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z5509,Z1137,Z1137⟩,⟨Z1946,(R Z7015 u64 64),Z1946,Z1946⟩,⟨(R u49 Z2895 49),(R Z7845 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4702 u62 62) u126 126),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1359,(R (R Z5678 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u44 Z2191 44),Z7384,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3263⟩,⟨⟨Z562,(R (R Z5049 u62 62) u126 126),Z562,Z562⟩,⟨(R u93 Z1484 93),Z6152,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R Z7509 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3589⟩,⟨⟨Z944,Z5326,Z944,Z944⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6488 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7666 u24 24) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),(R (R Z4364 u62 62) u126 126),(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1180,(R (R Z5540 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u39 Z1987 39),Z7165,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2999⟩,⟨⟨(R u65 Z447 65),Z4946,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5733,Z1396,Z1396⟩,⟨(R u44 Z2247 44),(R (R Z7428 u24 24) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3375⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5097,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),(R Z6248 u24 24),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2482 u108 108),Z7559,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3639⟩,⟨⟨Z986,Z5373,Z986,Z986⟩,⟨Z1753,(R Z6568 u64 64),Z1753,Z1753⟩,⟨(R u113 Z2617 113),Z7697,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,(R (R Z5441 u62 62) u126 126),Z1030,Z1030⟩,⟨(R u44 Z1823 44),Z6676,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2759 u62 62),Z7744,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4546 u62 62) u126 126),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1254,(R (R Z5596 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u72 Z2069 72),Z7244,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 Z3083 124)⟩,⟨⟨Z501,Z4982,Z501,Z501⟩,⟨Z1430,(R (R Z5805 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u109 Z2314 109),(R Z7455 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3493⟩,⟨⟨(R (R Z799 u8 8) u15 15),(R (R Z5136 u62 62) u126 126),(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R u93 Z1590 93),Z6372,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z7634 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4162,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1095,Z5472,Z1095,Z1095⟩,⟨(R Z1865 u108 108),Z6951,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2835 u120 120),Z7803,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z300,(R (R Z4616 u62 62) u126 126),Z300,Z300⟩,⟨Z1327,Z5646,Z1327,Z1327⟩,⟨Z2170,Z7312,Z2170,Z2170⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u79 Z539 79),(R (R Z5010 u62 62) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u124 Z1458 124),Z6084,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2338 45),(R (R Z7485 u64 64) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3538⟩,⟨⟨Z920,Z5178,Z920,Z920⟩,⟨Z1639,(R Z6449 u24 24),Z1639,Z1639⟩,⟨(R u113 Z2549 113),(R Z7652 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4294,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1143,Z5521,Z1143,Z1143⟩,⟨Z1962,(R (R Z7070 u24 24) u80 80),Z1962,Z1962⟩,(R u113 Z2933 113)⟩,⟨⟨(R u72 Z389 72),(R (R Z4731 u62 62) u126 126),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1370,(R (R Z5696 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2209,(R Z7403 u80 80),Z2209,Z2209⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u44 Z572 44),Z5074,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1489 93),(R Z6188 u24 24),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7517,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3613⟩,⟨⟨Z960,Z5345,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6504,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z7677 u24 24) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u68 Z183 68),(R (R Z4414 u62 62) u126 126),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1195,(R (R Z5549 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u39 Z1998 39),(R Z7198 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R Z3020 u60 60)⟩,⟨⟨Z470,Z4957,Z470,Z470⟩,⟨Z1407,(R (R Z5741 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u44 Z2255 44),(R (R Z7432 u24 24) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3385⟩,⟨⟨Z696,Z5104,Z696,Z696⟩,⟨(R u93 Z1529 93),Z6276,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7569 u24 24),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3645⟩,⟨⟨Z993,Z5381,Z993,Z993⟩,⟨Z1761,Z6588,Z1761,Z1761⟩,⟨(R u124 Z2662 124),Z7707,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4114 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1034 68),Z5449,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1830,(R Z6700 u64 64),Z1830,Z1830⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7758 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z277 72),Z4555,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1278,(R (R Z5606 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2083,Z7253,Z2083,Z2083⟩,(R u124 Z3091 124)⟩,⟨⟨Z505,(R (R Z4989 u62 62) u126 126),Z505,Z505⟩,⟨Z1442,Z5842,Z1442,Z1442⟩,⟨(R u109 Z2319 109),(R (R Z7460 u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5141,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z6396,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),(R Z7639 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4183 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1116 u24 24),(R (R Z5492 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1906 109),(R Z6973 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2839 u103 103),Z7810,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4652,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1349,Z5657,Z1349,Z1349⟩,⟨Z2182,Z7349,Z2182,Z2182⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z544 79),Z5020,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1470 29),(R Z6100 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z7493,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3559⟩,⟨⟨Z930,(R (R Z5192 u62 62) u126 126),Z930,Z930⟩,⟨Z1647,(R Z6460 u24 24),Z1647,Z1647⟩,⟨(R u113 Z2553 113),(R Z7657 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4314,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z5527,Z1147,Z1147⟩,⟨Z1971,Z7087,Z1971,Z1971⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z4909,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1383,Z5710,Z1383,Z1383⟩,⟨(R Z2236 u108 108),(R Z7413 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3323⟩,⟨⟨(R u44 Z581 44),(R (R Z5086 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1495 93),Z6204,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z7531,Z2435,Z2435⟩,Z3617⟩,⟨⟨Z969,Z5353,Z969,Z969⟩,⟨Z1712,Z6528,Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R Z7682 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4426,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1199,(R (R Z5557 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u39 Z2003 39),Z7207,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3029 124)⟩,⟨⟨Z478,Z4965,Z478,Z478⟩,⟨Z1411,(R (R Z5752 u62 62) u126 126),Z1411,Z1411⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z7440 u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3420⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5109,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z6301 u24 24) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2496 49),(R Z7575 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3671⟩,⟨⟨(R (R Z1014 u4 4) u24 24),(R (R Z5410 u62 62) u126 126),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u39 Z1770 39),(R Z6600 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u124 Z2674 124),Z7719,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z4062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25374 ok25374)
