import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s38420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 9002983966861419020308) (lf 57349)) (node (lf 100617059360903) (lf 1135019269370642508) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 1144019866924613662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 137999849914406) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 891803990382641190) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 7527136352371890192400) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 9298167918430513791028) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007367613317292) (lf 135250333057092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 1135014318145765392) (lf 140750776483908) (lf 12013707411)) (node (lf 101717107957927) (lf 9371846792941266337816) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 91269867290632) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576181) (lf 738671705165299720) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119309428007063) (lf 112155286855710) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056347) (lf 12885590080) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 698140415546802196) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 140750776483848) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3244337) (lf 972859988790083606) (lf 1597587)) (node (lf 11745468587) (lf 1144046255204073539) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 8264925065921484406828) (lf 4899528713) (lf 4899528713)) (node (lf 13282160193960349040712) (lf 140754334040102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891447050372) (lf 3178857) (lf 118753161936944) (lf 918828891447050372)) (node (lf 12148170899) (lf 94568200896536) (lf 12148170899) (lf 12148170899)) (node (lf 7583899665) (lf 8855401025763917086774) (lf 7583899665) (lf 7583899665)) (node (lf 132507192058031) (lf 140750776918086) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 98966046916740) (lf 1143997876692082712) (lf 8560262136579375169606) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 15033171998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 129752774836232) (lf 119311441666201) (lf 119311441666201)) (node (lf 69826975031351) (lf 1044917583901540360) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 4362330137) (lf 1008900885470511148) (lf 4362330137) (lf 4362330137)) (node (lf 4362592311) (lf 131955086458956) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 140747891441684) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002337) (lf 140753863868424) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1105927) (lf 3473723) (lf 9076843001849941131286) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 100065222246416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127557845983430) (lf 8264952088618760306734) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040943787) (lf 138005084799024) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3408249) (lf 1108015258624950320) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 864774695634059288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 9298239982621621616704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 1108013062084804712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615582834823) (lf 12886237248) (lf 1153056759033544792) (lf 100615582834823)) (node (lf 106115288719541) (lf 98967723868206) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 828747552983023628) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986815065) (lf 140748628738056) (lf 7986815065) (lf 7986815065))) (node (node (lf 1400995) (lf 98966985932852) (lf 1400995) (lf 1400995)) (node (lf 1144019871287656622) (lf 139654083887216) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892515) (lf 1130534358420930582) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1153003977508569102) (lf 3187075) (lf 3187075)))) (node (node (node (lf 891803995751956615) (lf 3162439) (lf 140748494602276) (lf 891803995751956615)) (node (lf 61026184060943) (lf 79170474590224) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315497029) (lf 7379517383576880857140) (lf 7315497029) (lf 7315497029)) (node (lf 130307900154029) (lf 1130537659237564472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 139277) (lf 3441023) (lf 9076770962947600744504) (lf 139277)) (node (lf 9002839869819446395028) (lf 8264925054926368129048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1080987063388209236) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753663525096) (lf 140753461534830) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1677910025) (lf 15033720928) (lf 1677910025) (lf 1677910025)) (node (lf 417835) (lf 117659824472116) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 747682759824424974) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 1107986671322202120) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 963875884313002048) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 1144009971319816222) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 972867689868099620) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 828743699055116308) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 9003074038853966594068) (lf 1138821)) (node (lf 15637733541) (lf 131948912214083) (lf 15637733541) (lf 15637733541)) (node (lf 13490512007) (lf 1135019264605519902) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 1130522264866586662) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217674757) (lf 3490135) (lf 8707908129171172032550) (lf 42334217674757)) (node (lf 62125695688721) (lf 7527172381168909221904) (lf 62125695688721) (lf 62125695688721)) (node (lf 122059348295822) (lf 864791189650931766) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826572574823) (lf 1130522267014070342) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161436819) (lf 13087473688) (lf 1098997064119550020) (lf 14161436819)) (node (lf 105015777091735) (lf 1008889885857841176) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 8254783496) (lf 5973401673) (lf 5973401673)) (node (lf 138554908754100) (lf 891794094777597960) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 972878684850667668) (lf 131948912074782) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 138551351017536) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 85222083657748) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 1098997064119549960) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 9076626829067826954262) (lf 1409359877)) (node (lf 15772016811) (lf 6346364587667236257808) (lf 15772016811) (lf 15772016811)) (node (lf 7047028805) (lf 7527136367765052981292) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 16844881968) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750411) (lf 3359083) (lf 972886377069330480) (lf 25840603750411)) (node (lf 16308920467) (lf 105563317338136) (lf 16308920467) (lf 16308920467)) (node (lf 1513271053890715664) (lf 9372026953419035902006) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 17114718443) (lf 1130533263338471512) (lf 17114718443) (lf 17114718443))) (node (node (lf 47830836387863) (lf 1597470) (lf 1153040265150922822) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374549144) (lf 134150821412872) (lf 119311374549144) (lf 119311374549144)) (node (lf 140204310323415) (lf 140747554865160) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6510092319) (lf 1135014320024813612) (lf 6510092319) (lf 6510092319)) (node (lf 4228309039) (lf 15033172052) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 1130494776001740822) (lf 876645) (lf 876645)) (node (lf 141304358772929) (lf 9076473701182937939980) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 9076870023447705403414) (lf 4764803079)) (node (lf 103915460010125) (lf 9664364560) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996939) (lf 8855256906177794457646) (lf 5167996939) (lf 5167996939)) (node (lf 62129722712141) (lf 17180876848) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 26939175854093) (lf 3187075) (lf 140753461166128) (lf 26939175854093)) (node (lf 101716973740197) (lf 1008889885857398808) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 1080973869248577608) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194609) (lf 1071986464089030764) (lf 7584194609) (lf 7584194609))) (node (node (lf 118209782145159) (lf 13422362691) (lf 1153055660595642472) (lf 118209782145159)) (node (lf 106115288719513) (lf 112161863598126) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 891797947766325260) (lf 2056413) (lf 2056413)) (node (lf 7852597305) (lf 118753161773064) (lf 7852597305) (lf 7852597305))) (node (node (lf 55528894341157) (lf 1135006073083625524) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 864785690750451742) (lf 4362543153) (lf 4362543153)) (node (lf 1990851) (lf 140747891458070) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 1062927584633323534) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 8781695104366632828964) (lf 79791760533807327459983364)) (node (lf 61026049777679) (lf 8264916043329066860560) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 864790090139303988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091597) (lf 108862053597252) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288473609) (lf 10939924496) (lf 9076861034940148318264) (lf 3288473609)) (node (lf 31339772796951) (lf 9297969744653746339864) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 9372026971011221946454) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662515) (lf 140753998102555) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346057) (lf 16107462768) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 139650057355316) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 1130504671069667342) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347548) (lf 127550328700936) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 30239724199943) (lf 963880277192015939) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 1135006070465789982) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130533259848810532) (lf 16443613413) (lf 16443613413)) (node (lf 3211543) (lf 1062930883168043028) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1153055654958497812) (lf 1138823)) (node (lf 127555698213028) (lf 139646433132611) (lf 127555698213028) (lf 127555698213028)) (node (lf 8486466154191170060422) (lf 139646433132574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1130533259983028262) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3440987) (lf 1153055656166457382) (lf 95117487743109)) (node (lf 11216124826914795126800) (lf 8855355968876922372112) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510190665) (lf 9371810780636921724982) (lf 6510190665) (lf 6510190665)) (node (lf 13503521126143666995246) (lf 1130533262130511942) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801122309) (lf 819744752580083736) (lf 1071984262045827140) (lf 46732801122309)) (node (lf 135802102669463) (lf 11677319198) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 10402430984) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023543) (lf 1071938082556772360) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 139651063988254) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 117661166649416) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 137998641954836) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 1071984262045827080) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 1044917583901917206) (lf 4630618117)) (node (lf 26941055131685) (lf 684626313834856464) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 8265060173910305767468) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 138003205521456) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879765196810) (lf 3342701) (lf 1062968266563715120) (lf 9961448981879765196810)) (node (lf 64325255864371) (lf 117657945423896) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 918839882737614912) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 140751985139800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832446984211) (lf 11677491246) (lf 9076861042636729712710) (lf 47832446984211)) (node (lf 3825655861) (lf 109962706092076) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 17181138952) (lf 761939) (lf 761939)) (node (lf 1144050111280365782) (lf 972867685371379720) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 6510092305) (lf 819750794189783086) (lf 6510092305) (lf 6510092305)) (node (lf 8523341871) (lf 123159664394326) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 85222218039318) (lf 1892581) (lf 1892581)) (node (lf 141303419248833) (lf 1062926485121531916) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 828752495148138532) (lf 4764917767)) (node (lf 1062952877763674276) (lf 138548129792016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 7896107279136445759534) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1130512370469748792) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140973577) (lf 3416479) (lf 891813885987291192) (lf 1140973577)) (node (lf 101716973625493) (lf 6420241640352802766872) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 9372026963314640552008) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419363565) (lf 1108015261108060268) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026202252887867526) (lf 13691805772) (lf 9076897092324469669996) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 131953073193006) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 1062934733606715404) (lf 2056415) (lf 2056415)) (node (lf 1693418338862825528) (lf 134148203610120) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88255274414894044026257412) (lf 900819985864613942) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304824) (lf 1008900880973791262) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1130494776941264932) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 8707538824106122330132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277828) (lf 3211601) (lf 9003083054849314373668) (lf 9740205143287027277828)) (node (lf 131403384971407) (lf 7527055287578597376016) (lf 131403384971407) (lf 131403384971407)) (node (lf 129756131049612) (lf 8265042163909842763828) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104127590573) (lf 127553751547972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731948684) (lf 783715955024183312) (lf 1153055657374416952) (lf 9731948684)) (node (lf 30239992635415) (lf 8264961083723387158552) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 10402881584) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056519836713138) (lf 76970377445384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 16912449603) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 12214501430) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 972862741193359374) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 135247849619464) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144907794593103878) (lf 1135017065582231619) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412128261) (lf 1008906378532012062) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 1130537657895387172) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 7969822183543728963604) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 7305658333195195957270) (lf 1204363)) (node (lf 15570763940) (lf 1135039058432458864) (lf 15570763940) (lf 15570763940)) (node (lf 57729259987013) (lf 1080987063388209182) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1130537658029604902) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3195235) (lf 1098979471933243440) (lf 774698310208405636)) (node (lf 3691421747) (lf 8855401004873196158992) (lf 3691421747) (lf 3691421747)) (node (lf 6510190609) (lf 9371846809433940754486) (lf 6510190609) (lf 6510190609)) (node (lf 16175194347) (lf 1130537660177088582) (lf 16175194347) (lf 16175194347))) (node (node (lf 810731505810817156) (lf 89620398899224) (lf 1099008059235991620) (lf 810731505810817156)) (node (lf 135802505322663) (lf 13422362654) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 118757658394632) (lf 5973286937) (lf 5973286937)) (node (lf 8523800663) (lf 828744798566531080) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 819749701120606252) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 139651399532616) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 1130531059751780372) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099733975230) (lf 1071986461069115400) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3227961) (lf 140747555242006) (lf 10000375941)) (node (lf 59926672416805) (lf 9663922192) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906183) (lf 9298167914032467279916) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 138004547862576) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 3457393) (lf 1071984262045827120) (lf 96216999387271)) (node (lf 31339638464533) (lf 139648178307096) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1135012667535818816) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 1071984265065775208) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 12215148598) (lf 9076861052532334362712) (lf 84022336846697872777953286)) (node (lf 4362543157) (lf 123156845821996) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 698140415009931276) (lf 778267) (lf 778267)) (node (lf 1144050110474928310) (lf 891803990382395400) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 319523) (lf 1080971124630487086) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 131956428636256) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131)) (node (lf 9482770506746634698944) (lf 8707836057283482812428) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 1044925280483147812) (lf 13355835527)) (node (lf 1433647) (lf 810727101253795856) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9298077843139431333934) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 1062950677531951160) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140957193) (lf 3539325) (lf 140749836943416) (lf 1140957193)) (node (lf 134702322458773) (lf 8855211858086892765208) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 9298122895628379537484) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153054011731837160) (lf 140753327054956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910037) (lf 14362632278) (lf 1153056760509939822) (lf 1677910037)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 140747891376140) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 891813885987192840) (lf 1024123) (lf 1024123))) (node (node (lf 12148056197) (lf 1135007172595253302) (lf 12148056197) (lf 12148056197)) (node (lf 140750441922744) (lf 95663149137950) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 90170355908644) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 8707601874500905631764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597722763) (lf 3375445) (lf 1107976775717486630) (lf 9597722763)) (node (lf 1071961176664260774) (lf 9297969740255699828752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681671) (lf 9298077846437966217268) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368016167084) (lf 130852286480452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 918841536031588368) (lf 1062958370958917700) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 900803493995544600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 85222217662472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 1062927584632881160) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 17047249022) (lf 5973155865) (lf 5973155865)) (node (lf 1466523) (lf 138550679928886) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1071941932995690510) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 1062958370958917640) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745419399) (lf 112155823800387) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943859833552900) (lf 918839882200645662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 91269867372582) (lf 7047274535) (lf 7047274535)) (node (lf 3244321) (lf 891794094777991188) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 9003056024455457079316) (lf 90119)) (node (lf 127005875364007) (lf 1144026463994478659) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 112155823800350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 891803996086911014) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3359063) (lf 972868784883269670) (lf 1155085)) (node (lf 26941189365777) (lf 8265006115321614434320) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 9371954894725486215220) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 138005219033156) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1144021517400522768) (lf 1044953867785797700) (lf 14161191059)) (node (lf 101717107957911) (lf 918817892505059352) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 137999849668616) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664461493) (lf 81367081844744) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007061) (lf 112163272884254) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227824150015983770) (lf 117660629778496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 738675560972320788) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 1044953867785797640) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 1098960780235505686) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1144052852273938499) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 8855220876281263800364) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 101165472088112) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891648401540) (lf 3211625) (lf 127550328700976) (lf 918828891648401540)) (node (lf 16308936883) (lf 95667712540696) (lf 16308936883) (lf 16308936883)) (node (lf 7584096273) (lf 9371909859828724056118) (lf 7584096273) (lf 7584096273)) (node (lf 17114734831) (lf 140754334302278) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966248267908) (lf 1144021517937393688) (lf 8707836089169320017990) (lf 98966248267908)) (node (lf 9076653869361651925142) (lf 16107044894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622395033) (lf 138004547862536) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310421719) (lf 1062931982679457800) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6509813785) (lf 1080958479508570156) (lf 6509813785) (lf 6509813785)) (node (lf 4362592303) (lf 138552156323916) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 738675561106538518) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304359002305) (lf 140753998102536) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1153049058022850582) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 105562780467216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15571026121) (lf 7379517380278345973806) (lf 15571026121) (lf 15571026121)) (node (lf 15772246187) (lf 135250333057072) (lf 15772246187) (lf 15772246187))) (node (node (lf 783705509597364358) (lf 3424633) (lf 140753326932016) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 918817891967811608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 918844280784126024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210993) (lf 1130538761970434152) (lf 7584210993) (lf 7584210993))) (node (node (lf 118207768879239) (lf 12885450816) (lf 8781713156148537688168) (lf 118207768879239)) (node (lf 12416639157) (lf 100067235512366) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1130504670935449612) (lf 1827037) (lf 1827037)) (node (lf 7986815033) (lf 101158828245000) (lf 7986815033) (lf 7986815033))) (node (node (lf 1466531) (lf 107214463991860) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1098963531296833558) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 738668407435853838) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 891802890871013412) (lf 40133852209157)) (node (lf 25841409253391) (lf 1134986279256309776) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167947789) (lf 8264961099116549947444) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091621) (lf 1130538758749208632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288473613) (lf 3473791) (lf 1153040264211398712) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 9297942723055982067736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 1135030259721961556) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913395) (lf 1130538762775740532) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410071) (lf 15033172035) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558540946620442) (lf 123157382692916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 85221681004558) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 140749836845064) (lf 2056435) (lf 2056435))) (node (node (lf 125905692565637) (lf 963875879145463872) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 864790088797028382) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130522264732368932) (lf 15906709733) (lf 15906709733)) (node (lf 3244303) (lf 81368424251412) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 9076861015148939018260) (lf 1204357)) (node (lf 15637880999) (lf 138549404860500) (lf 15637880999) (lf 15637880999)) (node (lf 15503909063) (lf 117653516222494) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 1044926383417786406) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 3277145) (lf 9003074048749571244070) (lf 95117487743115)) (node (lf 62126769446957) (lf 900799095949033488) (lf 62126769446957) (lf 62126769446957)) (node (lf 130855441318030) (lf 7896071254737473241142) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856897071) (lf 1044943975603830854) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7748434236364146507923) (lf 107212584501272) (lf 1108004263508508740) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 1134990677303263256) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401625) (lf 16844718088) (lf 5973401625) (lf 5973401625)) (node (lf 134706416615604) (lf 972858889278226440) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118759605084310) (lf 131954482479134) (lf 118759605084310) (lf 118759605084310)) (node (lf 8389140541) (lf 139650862661696) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 828747553519894548) (lf 1827031) (lf 1827031)) (node (lf 14093884496544365527102) (lf 1108004263508508680) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 1153022669743390742) (lf 2483101701)) (node (lf 15771984011) (lf 6715299469142098378768) (lf 15771984011) (lf 15771984011)) (node (lf 4899512329) (lf 8855301941074556616748) (lf 4899512329) (lf 4899512329)) (node (lf 16175145189) (lf 108862053597232) (lf 16175145189) (lf 16175145189))) (node (node (lf 25840603750407) (lf 3457387) (lf 1098987168514752560) (lf 25840603750407)) (node (lf 8929043885775664726162) (lf 109961363914776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513271053890682896) (lf 900825484228100160) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 140203773485231) (lf 1071975468972752984) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447000599) (lf 11544059948) (lf 9003056051943247773766) (lf 47832447000599)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 138005084798984) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310323383) (lf 90163174998024) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 4362280977) (lf 1144008874291871788) (lf 4362280977) (lf 4362280977)) (node (lf 4228309023) (lf 16107044948) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 85222217875478) (lf 876647) (lf 876647)) (node (lf 141304224686305) (lf 1153003977374351372) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 1153052356557783062) (lf 2617368583)) (node (lf 130303739076749) (lf 117657408552976) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 9371765740242601426990) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930637) (lf 101165472186424) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973581) (lf 3219847) (lf 1108019656671526960) (lf 1140973581)) (node (lf 134702322573477) (lf 1080947480969068568) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400518164) (lf 1135017065582329928) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161841) (lf 1130534364192292972) (lf 7584161841) (lf 7584161841))) (node (node (lf 819738705199775878) (lf 13423370312) (lf 1153056760107286632) (lf 819738705199775878)) (node (lf 12416639129) (lf 11677630510) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 1130512367516958732) (lf 1810587) (lf 1810587)) (node (lf 7852466233) (lf 127550328537096) (lf 7852466233) (lf 7852466233))) (node (node (lf 10773132750418740527108) (lf 1135014320561684532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806208975238779568176) (lf 918828887084204062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 140747555692566) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 9076861011850404134926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3293515) (lf 9003074047650059616292) (lf 9740205138888510980100)) (node (lf 91276186993368266130636814) (lf 8855211853688846254096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629901) (lf 8265006135112823734324) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091565) (lf 138001997414468) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 401425) (lf 9664225296) (lf 1153051259327840312) (lf 401425)) (node (lf 31339772698647) (lf 7084369463003828371480) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 9298240000213807661152) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880275) (lf 140753998405750) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893641) (lf 16107044931) (lf 1677893641) (lf 1677893641)) (node (lf 1548443) (lf 105565330604086) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 85221681168398) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347516) (lf 129749620391944) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 56628540203047) (lf 963880284506996808) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 864791188308672542) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1071946881670430756) (lf 15906676901) (lf 15906676901)) (node (lf 3277079) (lf 1071938082557001748) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 738672805482364950) (lf 1204359)) (node (lf 15570616484) (lf 1080981565829988419) (lf 15570616484) (lf 15570616484)) (node (lf 1646665) (lf 1008923970718318622) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1071947981182058534) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 3490139) (lf 972878680487821360) (lf 112709673787525)) (node (lf 11216124835161333678096) (lf 9298077826646756917264) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7583932489) (lf 7896107283534492270646) (lf 7583932489) (lf 7583932489)) (node (lf 13503584177088541573166) (lf 1071965573368102982) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 83418980840614172431630340) (lf 878307490654584856) (lf 1099005860212703300) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 12080021534) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 16844881928) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 1098959680723648520) (lf 8523800691) (lf 8523800691))) (node (node (lf 221203) (lf 783720904101576748) (lf 221203) (lf 221203)) (node (lf 12953559221) (lf 123158724870216) (lf 12953559221) (lf 12953559221)) (node (lf 6510321753) (lf 891797948303196180) (lf 6510321753) (lf 6510321753)) (node (lf 141304358887615) (lf 1099005860212703240) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 1062931982679834646) (lf 2483200005)) (node (lf 24741897609229) (lf 8855121781696298680336) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047159881) (lf 8855355984270085161004) (lf 7047159881) (lf 7047159881)) (node (lf 7449976939) (lf 127553751547952) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879765196806) (lf 3162479) (lf 1098997064119550000) (lf 9961448981879765196806)) (node (lf 29140480991253) (lf 123155503644696) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 140751984877656) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371463) (lf 13087653934) (lf 9003056061838852423768) (lf 47830836371463)) (node (lf 4362543159) (lf 112161729380396) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 17181925384) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 140748494503944) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1297071879068254224) (lf 900815593925050414) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 8523341855) (lf 131955757547606) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 137998776172566) (lf 1925349) (lf 1925349)) (node (lf 1157564759124345056) (lf 1107962482066325516) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 90164517273636) (lf 4765048839)) (node (lf 1062944631225090188) (lf 139647641436176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925323) (lf 8855337970971087274030) (lf 1925323) (lf 1925323)) (node (lf 110016824881924623630630988) (lf 972878684984377400) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3288473615) (lf 3441021) (lf 972878680487919672) (lf 3288473615)) (node (lf 134702591025317) (lf 6641602569237720039448) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 9372081006510169096264) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363561) (lf 1108015258960576620) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870386017198214) (lf 1335380) (lf 1153055660864077932) (lf 963870386017198214)) (node (lf 12953526425) (lf 138550143057966) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 1071941932861472780) (lf 1826971) (lf 1826971)) (node (lf 1693418338862694456) (lf 135247849455624) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12148121765) (lf 900827140072210486) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231151800) (lf 1080958476085461022) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 90170355744804) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 9002686729286012026900) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006739467) (lf 3244369) (lf 1153055656032239652) (lf 1006739467)) (node (lf 131404458746023) (lf 6715425569931664982032) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464460) (lf 9298059832039456702516) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 138004279394372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731948684) (lf 864780748316999696) (lf 1153056756886061112) (lf 9731948684)) (node (lf 34638307581975) (lf 9371765728147973521432) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 85221546491912) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 1062926485121237000) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 16913031292) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 117659958689846) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 1044920335231418382) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 17180426248) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10847144912192639614982) (lf 1144024267454660680) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 1080963973643681822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 1107975678689460260) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 8707691946493453205524) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3457327) (lf 9076545764274534137878) (lf 1335435)) (node (lf 1400875) (lf 1135039055815114819) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1135030259721961502) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161895) (lf 1107976778201088038) (lf 7584161895) (lf 7584161895))) (node (node (lf 918813498284261508) (lf 3228003) (lf 1107986671322202160) (lf 918813498284261508)) (node (lf 3557187603) (lf 8855446040869469945872) (lf 3557187603) (lf 3557187603)) (node (lf 7583932433) (lf 9298077847537477845046) (lf 7583932433) (lf 7583932433)) (node (lf 132507192090799) (lf 1107994370387132486) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83572884127876) (lf 83568521404440) (lf 1108015258624950340) (lf 83572884127876)) (node (lf 135802505322647) (lf 13690830878) (lf 135802505322647) (lf 135802505322647)) (node (lf 103971162662587912732344344) (lf 138003205521416) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 82467935666184) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080563215) (lf 900814494413422636) (lf 2080563215) (lf 2080563215)) (node (lf 16980091061) (lf 13690896460) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 1062934734143586324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099197104318) (lf 1099008059235991560) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 1153030366324899862) (lf 11074117765)) (node (lf 59926672416781) (lf 94567664025616) (lf 59926672416781) (lf 59926672416781)) (node (lf 127557845983430) (lf 9371954890327439704108) (lf 127557845983430) (lf 127557845983430)) (node (lf 15906726091) (lf 130852286480432) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956871) (lf 3482023) (lf 140753058463792) (lf 9731956871)) (node (lf 64325255864357) (lf 774702701744472088) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 8855401031261475225664) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211053) (lf 1130534363923857512) (lf 7584211053) (lf 7584211053))) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 9003083083436616695896) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 131952938975276) (lf 3825639449) (lf 3825639449)) (node (lf 680011) (lf 738675560435449868) (lf 680011) (lf 680011)) (node (lf 7986913385) (lf 972868784883023880) (lf 7986913385) (lf 7986913385))) (node (node (lf 417827) (lf 1144009973803499566) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 138553498501216) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1062934734277804054) (lf 1925351) (lf 1925351)) (node (lf 1157564758318907584) (lf 9076861010750892507148) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 1071946878650023972) (lf 11208417415)) (node (lf 26941189349415) (lf 819734300642754576) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996997) (lf 1080959575597416494) (lf 5167996997) (lf 5167996997)) (node (lf 132507057873069) (lf 1130533261190987832) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175837705) (lf 3359103) (lf 1153030368606601272) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 9297933715856727310360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 8855446073854818779212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124990184) (lf 1099009161364930670) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13745439023113) (lf 14362001475) (lf 1153056760912593012) (lf 13745439023113)) (node (lf 499755) (lf 109963242962996) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 698139315632504846) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 972878680487821320) (lf 1040507) (lf 1040507))) (node (node (lf 15369412773) (lf 1144014371850010678) (lf 15369412773) (lf 15369412773)) (node (lf 140750441906360) (lf 963865983540641822) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 137999715696676) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 9002749779680795328532) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11476770955) (lf 3391829) (lf 140748628820006) (lf 11476770955)) (node (lf 1071952929991475342) (lf 7084369458605781860368) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13624729743) (lf 1008905279020630068) (lf 13624729743) (lf 13624729743)) (node (lf 8855504637150434525356) (lf 138004682096708) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 107212048072720) (lf 1071965570347876420) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 7896107267041817853976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 137998775795720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 1098956382188716040) (lf 7852564533) (lf 7852564533))) (node (node (lf 48932092846089) (lf 98966985670686) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056371) (lf 139650191573046) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1130534357884059662) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131196) (lf 1071965570347876360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15503581351) (lf 963882476215304259) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 963875879145439262) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 137999849750566) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 972858889278619668) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 1153049057888632852) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 117653516222531) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 1008918473160097822) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 1130512369261789222) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217674763) (lf 3408215) (lf 9076689888258703278118) (lf 42334217674763)) (node (lf 62125695688749) (lf 9298023783451228373008) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845455) (lf 7379562420672666271798) (lf 16040845455) (lf 16040845455)) (node (lf 69826572574827) (lf 17181139012) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 10939990040) (lf 1062968266563715140) (lf 12013723795)) (node (lf 135802102669491) (lf 9298077831044803428376) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 3221446664) (lf 6510288983) (lf 6510288983)) (node (lf 138554908754148) (lf 828743699054886920) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 101165338640532) (lf 5637693470) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 123158187999296) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 747682760227078164) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 1062968266563715080) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3195187) (lf 1107967979624464406) (lf 1089541)) (node (lf 15772000427) (lf 83572547584016) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 8264952087519248678956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 138001057775664) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3309929) (lf 130849266237488) (lf 1171471)) (node (lf 12282388627) (lf 98966247473176) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256455483408) (lf 9298167919530025418806) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 140203907735727) (lf 1044953871208480856) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 1335326) (lf 8781623065464292442182) (lf 1237015)) (node (lf 9076626847213796245654) (lf 16912449566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 130852286480392) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421687) (lf 1098960780235292680) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 4362330129) (lf 1080971124496269356) (lf 4362330129) (lf 4362330129)) (node (lf 4362592287) (lf 139651667968076) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 1130493676490096662) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304358904033) (lf 639588116121894924) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 9076861016248450646038) (lf 1543577607)) (node (lf 95119232770189) (lf 109960827043856) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7896026214343152943150) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 138005219033136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 3449251) (lf 1099009158747635760) (lf 1187857)) (node (lf 93091568007182266614972436) (lf 83568521101336) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400632852) (lf 8855355999663247949896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 140753058881640) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782161559) (lf 13087801408) (lf 9076861061328427384936) (lf 118209782161559)) (node (lf 101717107974297) (lf 105564793733166) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 85221546950668) (lf 1810643) (lf 1810643)) (node (lf 7986683961) (lf 4563795976) (lf 7986683961) (lf 7986683961))) (node (node (lf 1351717) (lf 1008905283517022260) (lf 1351717) (lf 1351717)) (node (lf 4362575929) (lf 783720896249823262) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 1130537656955863062) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 1098956382188994574) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 972867685371641892) (lf 40133852274697)) (node (lf 61026049810471) (lf 1143993478645268496) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315496973) (lf 7379562419573154644020) (lf 7315496973) (lf 7315496973)) (node (lf 132507057823949) (lf 140749837656120) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3288473609) (lf 3506559) (lf 9003056044246666379320) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 6715425574329711493144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1135039055815114836) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 140753864188020) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972893719) (lf 15033983072) (lf 5972893719) (lf 5972893719)) (node (lf 1564861) (lf 131953475846196) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 137998239137806) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 108856349327368) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113556504708) (lf 918844288233209928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 98961684070430) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1044925283906158628) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 891794094777827348) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1153051256911921172) (lf 1335429)) (node (lf 15637880997) (lf 138546787287107) (lf 15637880997) (lf 15637880997)) (node (lf 14430036103) (lf 123151745450014) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 1130531060959739942) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 3359067) (lf 9076861025044543668262) (lf 112709673787531)) (node (lf 62125695672337) (lf 8855337954478412857360) (lf 62125695672337) (lf 62125695672337)) (node (lf 130856783528078) (lf 8265006136212335362102) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826572574767) (lf 1130531063107223622) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 774708756306296856) (lf 140751984590916) (lf 1220629)) (node (lf 101717107859607) (lf 8265105198911463276568) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 101165472088072) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 1044916484389896200) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118759605084308) (lf 138546787147806) (lf 118759605084308) (lf 118759605084308)) (node (lf 4094074925) (lf 112163608428616) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1130504671472320532) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 140751984590856) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 891795194289618966) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 7084234350616960499728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 8855337969871575646252) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241481) (lf 138001997414448) (lf 15638241481) (lf 15638241481))) (node (node (lf 81604190059559036492267526) (lf 3244397) (lf 1107994367903711280) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 112160387203096) (lf 1482805) (lf 1482805)) (node (lf 12396716473472743178256) (lf 8265042170506912530496) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 16040943791) (lf 1130534362850115672) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650327059) (lf 13087637548) (lf 1153049061244076102) (lf 30238650327059)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866572952) (lf 135250333057032) (lf 123159866572952) (lf 123159866572952)) (node (lf 140204310192311) (lf 90164517175304) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6509764625) (lf 810743601377476654) (lf 6509764625) (lf 6509764625)) (node (lf 8523341879) (lf 16912449620) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 137998776008726) (lf 843843) (lf 843843)) (node (lf 141304224686273) (lf 7969732107153134878732) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 1153056754604359702) (lf 4764852231)) (node (lf 130304812884109) (lf 123154966773776) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679563) (lf 7527136368864564609070) (lf 1679563) (lf 1679563)) (node (lf 68727060930605) (lf 138001057873976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973577) (lf 3375485) (lf 140753863868464) (lf 1140973577)) (node (lf 134702322573461) (lf 1134990677302820888) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 1144024264971288648) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 1130537662727225452) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963853893275631750) (lf 13691543628) (lf 9003083094431732973676) (lf 963853893275631750)) (node (lf 12953526453) (lf 117659421818926) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 972862741059141644) (lf 1827027) (lf 1827027)) (node (lf 7047159865) (lf 129749620228104) (lf 7047159865) (lf 7047159865))) (node (node (lf 10773348923200854310916) (lf 864791194952532022) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 94563637493790) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 140754333909014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 6789077440436839301140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143286557491204) (lf 3457357) (lf 9076861023945032040484) (lf 9740205143286557491204)) (node (lf 91277957943850287122169894) (lf 9297933711458680799248) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 129757137707210) (lf 9298023803242437673012) (lf 129757137707210) (lf 129757137707210)) (node (lf 132507057627309) (lf 118757658394692) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731948684) (lf 13087408144) (lf 9003083065844430651448) (lf 9731948684)) (node (lf 65424767508519) (lf 7379517368183718068248) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 9372026976508780085344) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880243) (lf 140754334695542) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410069) (lf 16107724912) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 109963377180726) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 137998239301646) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675216444) (lf 130849266237448) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10846928735012479320070) (lf 1080973869248479299) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042054213) (lf 900819985864507422) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547813) (lf 1130534359360454692) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 1098959680723877908) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 9076536757075279380502) (lf 1335431)) (node (lf 127555698213028) (lf 1135024762163740739) (lf 127555698213028) (lf 127555698213028)) (node (lf 4899528773) (lf 1080981565829988382) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 1130534359494672422) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3318163) (lf 1062950674377408560) (lf 112711552868493)) (node (lf 11216124835161333661712) (lf 1080943082922999824) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5167980561) (lf 8855337975369133785142) (lf 5167980561) (lf 5167980561)) (node (lf 13503584177088541540398) (lf 1130534361642156102) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 99516071190675) (lf 900827138058944536) (lf 1108013059601662020) (lf 99516071190675)) (node (lf 135801968418983) (lf 12214255646) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288969) (lf 108862053597192) (lf 6510288969) (lf 6510288969)) (node (lf 7986896983) (lf 140747420631048) (lf 7986896983) (lf 7986896983))) (node (node (lf 221195) (lf 878297596391964716) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 131954818023496) (lf 12953559213) (lf 12953559213)) (node (lf 794713) (lf 972862741596012564) (lf 794713) (lf 794713)) (node (lf 9445881521099734106334) (lf 1108013059601661960) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 1098960780235669526) (lf 4630683653)) (node (lf 59926403964965) (lf 9297843639466133225488) (lf 59926403964965) (lf 59926403964965)) (node (lf 5973286921) (lf 1080958476085788716) (lf 5973286921) (lf 5973286921)) (node (lf 7449960523) (lf 138004279394352) (lf 7449960523) (lf 7449960523))) (node (node (lf 96216999387275) (lf 3285391) (lf 1108004263508508720) (lf 96216999387275)) (node (lf 64324987412517) (lf 131951596797976) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 1008911876090396736) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 1062977065811017832) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 12080930868) (lf 8781713147352444665944) (lf 47832447049751)) (node (lf 3825655833) (lf 11543412780) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 698136016963354636) (lf 761883) (lf 761883)) (node (lf 1144050111280234678) (lf 91262686642184) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1297089473536000016) (lf 900827139535339566) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 12953575607) (lf 138552827412566) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 891797948437413910) (lf 1990885) (lf 1990885)) (node (lf 1157564759124345024) (lf 8707691942095406694412) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 891802890870849572) (lf 10134610055)) (node (lf 1062952877763674252) (lf 774698303697960976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663115) (lf 9298059828740921819182) (lf 1663115) (lf 1663115)) (node (lf 110016382146554406048989228) (lf 1044936279022436408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 139279) (lf 3473789) (lf 1098979471933341752) (lf 139279)) (node (lf 134702591025301) (lf 7084324427007554584600) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1080976068271833164) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347177) (lf 1130538762238869612) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870385950048390) (lf 688195) (lf 1153056760375722092) (lf 963870385950048390)) (node (lf 864792845495992472) (lf 139649654702126) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1098963530625744908) (lf 1728715) (lf 1728715)) (node (lf 1693418338057388088) (lf 17180262408) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11611185285) (lf 963877534855512118) (lf 11611185285) (lf 11611185285)) (node (lf 1153027620231151800) (lf 1135001672419213342) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 137999715532836) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 1153003977911222292) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2885804043) (lf 3293521) (lf 828753594659766310) (lf 2885804043)) (node (lf 131403384938639) (lf 7084360451406527102992) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 918833285667848244) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 129752774836292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1187982) (lf 900827137522073616) (lf 972886377069330500) (lf 1187982)) (node (lf 65424633159703) (lf 7379562404179991855128) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 85221680726024) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679221) (lf 78068546912264) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410057) (lf 17046986878) (lf 3825410057) (lf 3825410057)) (node (lf 2056383) (lf 123157516910646) (lf 2056383) (lf 2056383)) (node (lf 138553499295948) (lf 1130531059349127182) (lf 138553499295948) (lf 138553499295948)) (node (lf 141304224719069) (lf 972886377069330440) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88859811120685952352403462) (lf 1144024264971190339) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1135007169977434142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1130538757407031332) (lf 7986815079) (lf 7986815079)) (node (lf 3178785) (lf 9002839851673342902292) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597579) (lf 3178801) (lf 1153012774138593302) (lf 1597579)) (node (lf 3154485291) (lf 1135039060579942512) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 1144037459110920222) (lf 5973286983) (lf 5973286983)) (node (lf 7047274569) (lf 1130538757541249062) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046280383705464964) (lf 3309923) (lf 140749836845104) (lf 7527046280383705464964)) (node (lf 92487031301390908245950482) (lf 9298239956233342550032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7584096329) (lf 1008906378532257846) (lf 7584096329) (lf 7584096329)) (node (lf 140203907735783) (lf 1130538759688732742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 98966248267922) (lf 1080971123154092056) (lf 1099009158747635780) (lf 98966248267922)) (node (lf 135801968320663) (lf 688158) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 127553751547912) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 891795194289242120) (lf 7986798679) (lf 7986798679))) (node (node (lf 86441664369572064459407374) (lf 918828892922937388) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095064) (lf 1130533258775068692) (lf 123709958095064) (lf 123709958095064)) (node (lf 9408965512754617893054) (lf 1108015258624950280) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 9076770944255903072278) (lf 11074183301)) (node (lf 59926403915789) (lf 95667175669776) (lf 59926403915789) (lf 59926403915789)) (node (lf 14497161414) (lf 7379508373079091216430) (lf 14497161414) (lf 14497161414)) (node (lf 15906726059) (lf 138004682096688) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 3252619) (lf 1071986461069115440) (lf 11745239183)) (node (lf 64325255864341) (lf 783709901133430808) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 9371909865326282195008) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946225) (lf 1099005862830047336) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615582834835) (lf 13087719478) (lf 9076897081329353392216) (lf 100615582834835)) (node (lf 4362543129) (lf 138550008840236) (lf 4362543129) (lf 4362543129)) (node (lf 1007699) (lf 747682759690207244) (lf 1007699) (lf 1007699)) (node (lf 7986913369) (lf 1044926379994693640) (lf 7986913369) (lf 7986913369))) (node (node (lf 1351843) (lf 819754099167117364) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 139653010145376) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1130533258909286422) (lf 1990887) (lf 1990887)) (node (lf 1157563658807279808) (lf 1153051256375050252) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 1098968476816900132) (lf 13355901063)) (node (lf 26941189316623) (lf 864770297587548176) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315497035) (lf 9298167915131978907694) (lf 7315497035) (lf 7315497035)) (node (lf 139104127639757) (lf 1071957876786708536) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140957193) (lf 3383707) (lf 8781623057767711047736) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 6641611576436974796824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 9298167931624653324364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753663541484) (lf 1108016360619688046) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 31337759301653) (lf 14362894422) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 112162266251316) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 698140415144149006) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 1062950674377408520) (lf 1007723) (lf 1007723))) (node (node (lf 15369281669) (lf 1144021519950659638) (lf 15369281669) (lf 15369281669)) (node (lf 565315) (lf 1008901980485435422) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 891802896575283236) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1153011674492731412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11476787339) (lf 3424597) (lf 7969822193439333613606) (lf 11476787339)) (node (lf 1071961176664260750) (lf 7527091316375616405520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040681615) (lf 1144013269855010868) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368015970476) (lf 134150821412932) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3422740499) (lf 963877532305375248) (lf 1098987168514752580) (lf 3422740499)) (node (lf 93696104703966975552176150) (lf 8265042148516679974936) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 90170355646472) (lf 1777753) (lf 1777753)) (node (lf 7852433461) (lf 1107963581577674760) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462613) (lf 105557411520542) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 109964048269376) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1098963530759962638) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 1098987168514752520) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282290311) (lf 1080976073842098252) (lf 12282290311) (lf 12282290311)) (node (lf 12027664485213765386246) (lf 1080969471201902622) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 1130504672680280102) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 1044916484390289428) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 1106053) (lf 3211559) (lf 8781713109969049321492) (lf 1106053)) (node (lf 12416508069) (lf 123156241842260) (lf 12416508069) (lf 12416508069)) (node (lf 15503794375) (lf 1080976068271767582) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 972868789379727398) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3424599) (lf 1153040263003439142) (lf 42334217707533)) (node (lf 62126769446959) (lf 9371810759746200797200) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528134) (lf 7527136373262611120182) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856929839) (lf 17181925444) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 10201096216) (lf 1071975465952673860) (lf 14161207443)) (node (lf 105015777091751) (lf 963853888913047576) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 10402267144) (lf 53332287348761) (lf 53332287348761)) (node (lf 1135041812513980596) (lf 81368424022024) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118757524684948) (lf 117653516083230) (lf 118757524684948) (lf 118757524684948)) (node (lf 4362575925) (lf 131954281152576) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1130494775867523092) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 1071975465952673800) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 872488965) (lf 3375413) (lf 140747555078166) (lf 872488965)) (node (lf 11745452171) (lf 684626310210977808) (lf 11745452171) (lf 11745452171)) (node (lf 5973286981) (lf 8264961094718503436332) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 10402431024) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 3342697) (lf 134148203774000) (lf 25840603766799)) (node (lf 16308953267) (lf 100065759117336) (lf 16308953267) (lf 16308953267)) (node (lf 1513271052548505616) (lf 9371954895824997842998) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16175194287) (lf 1062968269717995608) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650343447) (lf 548894) (lf 9002983994349209714758) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 17046683678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687640) (lf 138004682096648) (lf 123159866687640) (lf 123159866687640)) (node (lf 135805995245751) (lf 1107967979624251400) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6509813777) (lf 1135001675037114412) (lf 6509813777) (lf 6509813777)) (node (lf 8523358271) (lf 14362001492) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 747682760361295894) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 8707538819708075819020) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 1153051257046138902) (lf 2617319431)) (node (lf 130303739125901) (lf 112159850332176) (lf 130303739125901) (lf 130303739125901)) (node (lf 7181279307) (lf 8264961095818015064110) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 17181138992) (lf 1941613) (lf 1941613))) (node (node (lf 9346855575561) (lf 3539321) (lf 1108016358136594480) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 963853888912605208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 1008916274136907848) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695729) (lf 140754334580840) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782145171) (lf 13423108168) (lf 9076897090125446414440) (lf 118209782145171)) (node (lf 12953526455) (lf 109962840309806) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 137998105083916) (lf 1810635) (lf 1810635)) (node (lf 7852597337) (lf 108856349163528) (lf 7852597337) (lf 7852597337))) (node (node (lf 29140078338053) (lf 1080962877555081268) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575921) (lf 819749693805658142) (lf 4362575921) (lf 4362575921)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1107963581577953294) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 8707836070477622345764) (lf 9739988966106397196292)) (node (lf 34637770711055) (lf 7527046280379342618640) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 7527136372163099492404) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 140754334187576) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 139273) (lf 3539327) (lf 1153049060304551992) (lf 139273)) (node (lf 1499191) (lf 7084360455804573614104) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 9371954913417183887446) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 140754334679156) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301641) (lf 16107044899) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 138550545711156) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 828747553117241358) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 118753161936904) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 109956800512067) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1008905279020367902) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1062939682415673380) (lf 15638241445) (lf 15638241445)) (node (lf 3162391) (lf 1044916484390125588) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 9003083046053221351444) (lf 1597573)) (node (lf 12349391012) (lf 138551552344148) (lf 12349391012) (lf 12349391012)) (node (lf 15503777927) (lf 138546787287070) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 1062940781927301158) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 3391835) (lf 9076897053841562697766) (lf 112711552835723)) (node (lf 62126769446929) (lf 8265060158517142978576) (lf 62126769446929) (lf 62126769446929)) (node (lf 130856783495310) (lf 8855301946572114755638) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826438324271) (lf 1062958374113345606) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801155093) (lf 810737553325326360) (lf 1062977062656868420) (lf 46732801155093)) (node (lf 135802102669479) (lf 11543085086) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 138001057775624) (lf 5973385289) (lf 5973385289)) (node (lf 138554908639412) (lf 1062930883167813640) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1269787) (lf 139646432993310) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 13422461000) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 85222083821588) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 1062977062656868360) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 972859988790247446) (lf 2483134469)) (node (lf 1417261) (lf 7526956208386795044880) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 918828887621337132) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145161) (lf 118757658394672) (lf 16175145161) (lf 16175145161))) (node (node (lf 9961448974183116652550) (lf 3309933) (lf 140750776483888) (lf 9961448974183116652550)) (node (lf 31339638579237) (lf 10201235480) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 9371846814931498893376) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 1130537661385048152) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836371475) (lf 11678277678) (lf 9003074066341757288518) (lf 47830836371475)) (node (lf 31339772813337) (lf 105564659515436) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 138005219033096) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 891802890870751240) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6510092313) (lf 819750800632234030) (lf 6510092313) (lf 6510092313)) (node (lf 4228243487) (lf 17046683732) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1130504671606538262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224555201) (lf 972854491231944716) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 747687701318516772) (lf 2617434119)) (node (lf 846771849111306380) (lf 131951059927056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 900815588623450158) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 891813891691561016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 3391869) (lf 140753998102576) (lf 26939175854089)) (node (lf 103916265447589) (lf 1143997876691779608) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 9298167929425630068808) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 1108015258624950299) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386017198226) (lf 13690830915) (lf 9076870070726705397868) (lf 963870386017198226)) (node (lf 106115288703129) (lf 123156980039726) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 1044920335097200652) (lf 1827019) (lf 1827019)) (node (lf 1693418338862825560) (lf 130849266073608) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10773348927598900822020) (lf 900819991971561526) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 963864884028997662) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 747687708499165220) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 7969669061156398088212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 3178833) (lf 1153051257985663012) (lf 9740205143287027277830)) (node (lf 91277957943850287122169870) (lf 7084333429808762830864) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120960038027404) (lf 900818887158333492) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104127590605) (lf 138003205521476) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731948684) (lf 107212047630352) (lf 9076897063737167347768) (lf 9731948684)) (node (lf 65424767508503) (lf 7527091320773662916632) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 85221547401228) (lf 135804116164807) (lf 135804116164807)) (node (lf 16309182643) (lf 76969035268104) (lf 16309182643) (lf 16309182643))) (node (node (lf 5972893717) (lf 16912769148) (lf 5972893717) (lf 5972893717)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 891797947900542990) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 134148203773960) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144912193109418018) (lf 1080973874818842696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734143692805) (lf 100061195714590) (lf 46734143692805) (lf 46734143692805)) (node (lf 1099008067021611172) (lf 1098968479434702884) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3408159) (lf 140747420860436) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 747680004737122326) (lf 1597575)) (node (lf 15570763942) (lf 1144031961552699459) (lf 15570763942) (lf 15570763942)) (node (lf 48933166964805) (lf 1144031961552699422) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 1098969578946330662) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3514795) (lf 1071957873766367280) (lf 112711552835717)) (node (lf 1466419) (lf 1134986279256752144) (lf 1466419) (lf 1466419)) (node (lf 7584096333) (lf 9298059833138968330294) (lf 7584096333) (lf 7584096333)) (node (lf 140203907735787) (lf 1098987171132375110) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190661) (lf 918841536568459288) (lf 140753058463812) (lf 99516071190661)) (node (lf 105015642742935) (lf 12885426206) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 138001997414408) (lf 6510288921) (lf 6510288921)) (node (lf 8523800679) (lf 747680004065902600) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269907) (lf 810742501865848876) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 138551887888456) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490649) (lf 1044920335634071572) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099734106302) (lf 140753058463752) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 1107967979624628246) (lf 4630814725)) (node (lf 26941055082509) (lf 9371630615761105649680) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028745) (lf 8855446056262632734764) (lf 7047028745) (lf 7047028745)) (node (lf 109412288176133265261412394) (lf 129752774836272) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956875) (lf 3342703) (lf 1062977062656868400) (lf 9731956875)) (node (lf 33538930286629) (lf 138548666662936) (lf 33538930286629) (lf 33538930286629)) (node (lf 1089988771729391762) (lf 1080969471202066496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372026984762366017710) (lf 1130533264412213352) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832446984199) (lf 12080144436) (lf 9003074076237361938520) (lf 47832446984199)) (node (lf 35737953542169) (lf 117659287601196) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 698139315498287116) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 91264028819464) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 303139) (lf 1080959579020197934) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 139652339056726) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1044920335768289302) (lf 1876163) (lf 1876163)) (node (lf 1157564759124213952) (lf 140746884153356) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 972867685371478052) (lf 11208351879)) (node (lf 1062952877763625100) (lf 783705503086919696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 9371846805035894243374) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091627) (lf 1130531062167699512) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3288473615) (lf 3506557) (lf 1107986671322300472) (lf 3288473615)) (node (lf 134702859460757) (lf 774702704428941336) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 1135019264605585484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011731837160) (lf 140753326931995) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1253401) (lf 1597524) (lf 9076897093423981297774) (lf 1253401)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1107970729880502284) (lf 2056403) (lf 2056403)) (node (lf 1693417238545760312) (lf 101159633616904) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 15369347237) (lf 1008906383028650038) (lf 15369347237) (lf 15369347237)) (node (lf 140750441922748) (lf 864786790262095902) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 828752501791981604) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 738671705970737172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033287691) (lf 3342673) (lf 1098969576328527910) (lf 5033287691)) (node (lf 855780147877691534) (lf 810727103401459728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 129757137707148) (lf 8265060178308352278580) (lf 129757137707148) (lf 129757137707148)) (node (lf 9298240007368016167116) (lf 138004547862596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1187980) (lf 918813493921341456) (lf 1044943972181000260) (lf 1187980)) (node (lf 93694038668630720082395158) (lf 8855301930079440338968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 85222083428360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566549) (lf 1044913185854963720) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893705) (lf 17046683715) (lf 5972893705) (lf 5972893705)) (node (lf 1466539) (lf 131953610063926) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1062934733740933134) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 1044943972181000200) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282355879) (lf 1144024269602144328) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115941660810297348) (lf 1144014369366392862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 140748495478820) (lf 7047274567) (lf 7047274567)) (node (lf 3211553) (lf 9076626827968315326484) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 828744798566744086) (lf 1335443)) (node (lf 7181033515) (lf 1144046257687216240) (lf 7181033515) (lf 7181033515)) (node (lf 7047028807) (lf 1135039055815114782) (lf 7047028807) (lf 7047028807)) (node (lf 7584161865) (lf 140748629696550) (lf 7584161865) (lf 7584161865))) (node (node (lf 918828891648401546) (lf 3342691) (lf 108856349327408) (lf 918828891648401546)) (node (lf 12282405043) (lf 10200793112) (lf 12282405043) (lf 12282405043)) (node (lf 6510157841) (lf 8265105215404137693238) (lf 6510157841) (lf 6510157841)) (node (lf 16175194343) (lf 140750777180230) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 1134996726496591896) (lf 140753863868484) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 14362001438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 138004279394312) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 972859988789870600) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080579601) (lf 918841537910636588) (lf 2080579601) (lf 2080579601)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1071941933398343700) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002353) (lf 140753326931976) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 90169886736517) (lf 3440955) (lf 1153040261929697302) (lf 90169886736517)) (node (lf 90673421238059478307651620) (lf 98965710602256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15570903238) (lf 7527082325669036064814) (lf 15570903238) (lf 15570903238)) (node (lf 16040943819) (lf 134150821412912) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3375481) (lf 1099008059235991600) (lf 11745222795)) (node (lf 64324987297813) (lf 819738698689265688) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9371954901322555981888) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 1130537662458789992) (lf 7584211049) (lf 7584211049))) (node (node (lf 118207768879251) (lf 12885426211) (lf 1153055659521900632) (lf 118207768879251)) (node (lf 11511056563710617616408) (lf 139649520484396) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 614427) (lf 85221546786828) (lf 614427) (lf 614427)) (node (lf 7986913337) (lf 1098969576328445960) (lf 7986913337) (lf 7986913337))) (node (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 138554572243056) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 1071941933532561430) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9076473702282449567758) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 1107975676205858852) (lf 13356032135)) (node (lf 61026184060967) (lf 918813493921300496) (lf 61026184060967) (lf 61026184060967)) (node (lf 5167996941) (lf 7084369478396991160372) (lf 5167996941) (lf 5167996941)) (node (lf 139104127639725) (lf 1130534360702631992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288473613) (lf 3408255) (lf 9002983986652628320312) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 7084333434206809341976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1080981565829988436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753663541480) (lf 1130538762373087342) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 48929945346069) (lf 15033172003) (lf 48929945346069) (lf 48929945346069)) (node (lf 516123) (lf 12080283700) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 738675560569667598) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 1098979471933243400) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 105558753960000) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 1135002771930857502) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130512369127571492) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 7969741118750436147220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13624270987) (lf 3490133) (lf 9002839861568947552294) (lf 13624270987)) (node (lf 1071961176664227982) (lf 9371765723749927010320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040845511) (lf 8265105214304626065460) (lf 16040845511) (lf 16040845511)) (node (lf 9298226494919463764140) (lf 138005084799044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 1080971122617221136) (lf 1107994367903711300) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9298059816646293913624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 137999715434504) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 675621309442588680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507029) (lf 105564055535646) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056363) (lf 112163071557696) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1107970730014720014) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 1107994367903711240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15503646887) (lf 1135019264605519939) (lf 15503646887) (lf 15503646887)) (node (lf 12027736542807803314182) (lf 1135012667535654942) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 91269867536422) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 1098959680724041748) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p38420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120c07a5249a492215a96ec02d09754b6e0dc860105ea07ca96cc5ff24814b5e0dc860303e5494e0dc816705d6494c03752d584ba07c2969c3df0372180c0f9840105ce133439b52d1908a21a489e44cf87be17fc2678400a59f46f443152cd912a203293bd2772597170c35b52c9a4522282963c25f03e14b1633c92c38b861c1225dc3dd0bba12ec1fb52c1897a0fda95fc52d080a149a95ec16100d94aee17a880aa57317fc26a8400a56f22943eec06d064f22543ee4325864a0dbc193520f836e483a405c1b910154ad61dc91628fc722f43f152b38b9216f4958c4eb08214abe005800702954ab6003814ca55706e40f8925100d9202e2fc804f03e50b960dc80fb02ba0bac0f9813b101622d43f542e185ca0d9c17052a98b16101427a52a78b0a1672952c5870b41472e2c786a30f291c3e1df91ca82a715242a183bd0f31053e0a98013029d1c2622684888d031c3c2da87088cfb1a042d9867ca54715c43d585a0a5431d642b68087240e1944120929f91aa205645d881499731be437e8cb880ff123c243807f01854a7610e826ea53701e404c52998d06121a94bc3bb063d4a562e58022a52703fc0a652918b6216cc35b528f8aa212228b7c26f0eb645ba453c845114d1f063e088a0a51b03fc08f528b80f2030a944c58b0abd4a1e03c809c8e731d843af87b68e6b1cd42de8738a50b06fc102c61504094a0e2b79212a5030edc8e747c58a861f1293fc5870b3a1f162a384868b4b47f43e245a38b4a150c2d1527d91ce210e1b18853108549ee17d927991c220ce462883295e71c7c38c8af2a4ef18343c787328f8b2acc0cf8b20835b1f140d881ad155149ce93992758356069454f52739552067c58b527180f2026a937c19901353e9606a80e101d63e92936c1c10446008a935c5ff00920ffc91e806ea48301249205269a2ca0d4c08c526785da07ca932c3b707a1498e05d80f4a4c30124015924090c31f543e0c7c110c20ffa89ec60307ff0f7c1ff50e1a27a1d243a390e0a27b43bc3a6913ca4bf154c244525d87be014c200525b853e0e0a77bc0d51ded49661b5837d049d495e0df86110b9949560dc816105ea019c929c1f324a345d43ea524f820e139425b524d8b0e122253cd24d14f21bdc53b524d8df21bf454b524b80d61ff63fe924991961f5a410c8bd1041491e31081f1248b45d44504875912a21d240ec8c91039490e914886ea4830f7c1ff923f80d648f643088c90fa9236e46d88dd10f148ee1108276a473130491bc8d310fb231443e52358d6a030c24452338b9a1d8c375855e8dd31ba43825231866a0cf4642522f87460f2a916c8d311871d4c3e6c7cd118548ae2b3876887eb0f741fa522991922182913cb1103462a8a912c54b0aba11ba0e6c1b70399488e5be8b1903422aaa3b5c7590ed53f360b5816102ea3f323b4c7590ed1488627d8528a43f015c90b521da43633e40ac8cf6a43705ac0b08d80a4331814318521780be1222908c763242148561ee85d508520fd2909c5870b394846373855ea41f0ae42eb8033039d4836110807d0185028e07f811a813f027c00480a2a4171d842c6872d0f3148263ad87190f09481e1c886510edd1dfe3b083b90b121ea43cc860d072e15c43bf8639024548162c487610f52480e1dc879aa40346e43f851ff956a067c59151fd835a069c54f47c5956606ac5c243db8ae61dfa091c75f0efa1dfc37285e90b99047608e800b02450f661ed836507b11f0e00287c50f8547ee27991eea3f30efc3ce51f791161f6a8fac5d7039947ce1de8796a3e313a420851ef863a47828f6c6e506221cda8f5c2a7070547a614f8320a3cf00640a651e581fe05423cec7610f3935ee110824e916723244594d799af635e42af485d912a21728f1c8cb0ff947863728736a3bf0ab41aa51dd82020e0a401c0ff007a0b6408f47cb8f96200a040c1990101222e45a888aa3b715bc8ecc44d08dd475e0ea8022a3ab06fc10251d3820a052a8e8c0ff0295473e110827ca39b0d4c8d051cb8ec2163c35a879aa39306fc30b8204a38f0e5c1eb51c590b61f9645a87e4915b22f445651c38ae22e8a416c6e50e091f463e8882ca38315c41cd91bf8ebe1dfa8dec8cb10ad220e46e88829027234440951bb910623744664889912e22228dcc7cd110d46de4448897106946d642e8895100146ce1ca91988f2f1d843cb51b190ae232c45151af8df20e3c3b651ad8c7219e28d5c8db11ba209a8d4c22104f1469e30386308ce7088433981d704a146962f287070b7a18c245cc60d0e651f3e3e788b8a34745a446651a1872a0f428cfc35307a1458e1a79162a33b0d6417d519b8382070c1c15199844209528cbc4510abd46561b48278a3271d7c1ce86750f011f4e3e9882f05f546461d0917aa31f45fc1e5518d83a60e64127482991a220a28c5c3e707d2157a8c4c501095e13128c3c4af09b546163268240a3070e2c5cb51818eb20ce437c83cb0ed645fe4678848a2fb2aac0d58a44a2f70a6417d51798696062a8bbc7fb22eb2324402517391ce0f2c428c7d110a145be8b7878aa2e309bc8b7c8e3103722ec40d481791ba205a8b6c0ff0045233e46888ce8fdb23743f6516b91ca1fce44b87f2a2d3237446d516786ce0c828b2c34d22c70e4c1e85161873209428afc8db11ba211a8aec453090d) (ReplayFast.packedGroup 6 0x9d430891d4a75f07dc0a75367a6ce4cd29d6c4b50dda042a09cc0fb02ba04e28f7c61523dd4eae1a483d08c7b091c31e939ea7530ed41e953a78062118c982c4a710e221bc8de922926091f8e02692f104c21f8a2a6c6cb0d7e416a114c29f05b502ce11485cc816315342aa848c800702cc00180b0a71348a49c453a58aa61574244469184c21a429d1c3fb09154e862dd8676a73f01ec116539da66a118c9c9539b88b621029ccc3b907ad4e5e2ca84aaa72b118490a5393a6da129a9c8c4bd07e54e3e1de8382a71b15c43bc538b8dd64cca9c4c8a126bd4e1e9c0905aa48b4cbc3659244a5930ffc35f92c8a70b48a489e53838ade11b299ac03126694e063729332a6ff17741fb537d83e64b34200537b8a9e16829bcc19b157d4dde3698630a6eb181c9845373854a042a9b8c5a707e94b3e9678400a6df153c2ce536d90e621629b5cddd1bbe157a9b4c46307e94c1698283f4a6cf46c49af5245a48a4d7a9b2d35f0baa00d445191bd07ed14ae2c3852a95f7141428b8afaa65f012c99753638bf207c29b0c87511494d7e2ea8620a697183c20850698d961b0c8345339a59a4b5a99ac46324294c7e02692aaa5434a8489e53038a9a155424452d388aa008a960c7b107b14ae62b785a0a55744f4301825d254321a440781f0a4ab484c2c39356a48f161c384520985ce0552903c5e30c6147d630b8410a35f1824208519181521f0a8c2d2130b0e4d2a46ec05325a523468c593389197011492a48c9808e4aaa462c5f9248d22f62e8931e9177183499a48ab87224a82454c3912309227e021932e913b011c96a489b80a64ae244bc053260522560db91f491271d64903477f8efe4812448c57f24111dc63ac877083a306dc0e841cb836e072a0e7c1b7039d0fce1ee83f287f30f741fc487f865a46420cec191033907d60dc81f483db06e40f6440187be10020f8c1b903e107be0dc81ee8f0f1d6c3c3478d8eb61e323c4c75b0f111e163ad878490a71d648d7476d8eb21db2201c3df08051dbe3ac876e8f171d6c3c5442d885a4b0241bc853106d20fe44b883e908b225c43f47c9908a1f223efc8450fbd112e44a844a8f8f22543e34867912a219a447c8bb111d21b645d886c90572314415483d91a220f23dfc8d10f7d18de46e863690832374420482f91ba20ba439c8bd10e51fe645e87f8853b232c14e40059192001231bc8a90c6d223e45586368b5f227c2d7488d913a16ba435c89b0b5d15064488540908322342a0483f9126150241ec88f0a81112e435844a86c720fc1b1482590820d8a3dfc83d06c50a76412829c800b1efc00247c78f8e00123e4c7c900094b163b985e925894d762e18678a5e3013497852b380ba4aca96bc05325ad0c662118318a49f0fa492751cb8ec2472a89ec05322790f6e3af83daa6b70edc8d052038ec2480a8e1c56f2385042e0cb810a8de31d8c378422d838208b23cac7610f291e663b087988f371d843cd41e5837a0792322c7650c891df63af877c8ef71d7c3bd47798ebe1de2208c3e508210aae0e182aa896f0fa425b47818ebe1e02990c58f26414c663099318a4170ef490551c980be47228c9c57323254d661bb837106410b36529871b1481095e166838284a7094c1b48256a6af151c24653558d4e1b6a9a9c24d07054b0601a92c0a6a3006404c534f8c7219da9a6c5432697151c2445349855a047a407c845101d4d1e1808382a68b113423953338c1a4cca923c1b904be1b0492353438c724572964d2c90c414d062aa84faa67f1134243533d89d614a243dc8d110f54b061ee85d525814cee30a830f23c14ce6908855f020e12da99bc1030abd4cd6965873087ef0f741fb41f3837207ca97fc1b90bf24bfa999c78f0e61031e063806a840b016c0df831d04094b8e2f492e2a66300a40b9806c817f02fc01152c783724b1a443c4d70a82221c4628890a65f17e496a532d8baa17cc3608620a657091c1c1532981ca01aa993c6390ee619da453c7df114e1882992c8a70fbd4c8e38d8b00a6431ad48fc531f8d8e188298ed24900d94bce928806689e313c497952b180ba4ac298dc4810abd4c661f2805d09e61042172c04f05c9123e226855e8917122c2a7848e8fc323243f05317900a0a4297ec18125f920760dc881c916f1a444078845116d4c563d293138b121682988c3c9052520ee46e883b06c522d60ab85288fd71fac45a87daa61f06e4067825d00de49440f6530d87721e9c1eb52d583724b52985c0e500dd4c263728730a60f178c31c86cf0cf50af615e84bf02254c162d383fe87fb0f7c1fe530385d64b5a980c3b922c94b4602992d725a2203a432c395049d1f8e05787e310c9218e2aa854f09e9215e42b88cb00a6218a40ec1f10526201640e88048fcf23243f352ff85d607ca97ec4ed0622053a97dc44d091901c60dc80708cab18cc32a52f985aa047297bc03922d94ac630483e508724ac297ac5bf0b82008a95cc3df05ea4ae496b92cda59a219a979c4ef0abd47c61f28607087247c2978c5fb07fd133e2b89212863301242674315862a0c641c152ef8b4e490244cc8cb113216ba431c86322794bb600c80a0a4cf06e402380718c02499a037c06f000201c28f2c17d23c94bae117867aa5d3020c07b52e78c064902972d2c30ced4b8e37287730e094b8605e80f4a5bf)) (q (ReplayFast.packedGroup 6 0x4d262f09348a76b000c104914488ff446c00191451f3a3f2c86080cf008611fc8a893c11f3a00b4a0587d723c602bca02447f9f3a00b47e580432182033c0ab80010c2211fc001914527de01a43eb91e3041241b42f0802f1f76000c8a293b51f3a00b47e580432182033c0ab80010c2211fc001914527de01a43eb91e3237a0fd422c8003228a082483681cd045e03d404f53ef8bca104c31853d59f3a00ac067804300ce1f5c8f181cf0bc2446a9dac5e128092a3601c81208007000c89893b51f3a3f2c02190c1019e446c016806b0d9617543eb91bd07ea116c1fb85690fb221cc23f8ecf1da612ac286915501ea2a342028a98a2ab15e425788869dab221426b4003a23617dc7ce842521823f2c067800288ff3e747e590c1019e010c23f93d49da3175c017447f8d723e7488d8431005a175403587d70fb20c9c8de91e310e622941fb935f0bee44c40009155223617547ce84310c323b4476a906d040e43a43a68749227245442f683e50d7211fc35386990d4611e425591c924ae164490892bf0eea1a043db93ed876a458a76ac0011f3a446c01686b9038a073c10c82ad0dfa454434087750f563b5422186a7257e0d2c8e44ed580be000476a8ed123ea11e425592c90a1a44e29eac001228a1b4c8aa48a78bae229a320c64104594ef6016806ca5ef040c25b514f8b8616cc38545a98bae17cc36093d5005d031e0138043018d000697b85a91f76453c00091450be61afc9b3911aa777036403552bd808a009c95e48a7914e01aa9dac4371f394bde7ce8001086e4512964c4e709c2157a2d4c001228a3e7421b914f000245142f98f9d0b5241b42eb92c921821b0431088a5064e4c2a964c001228a16a483685d7229e17cc96493b5064e229497b8620a593055c96491311f3a01140239045211a05dc0ba913921d213ac9d753b5a7de22ce7ce93ed00d516a69f78f9d276a3f2c02185a900d61a4606790c08b534ed47e5914f000245142f987d5064e22cc45290c10d8218842d48690a76b4eec964913100f24fbc860914f0002451435f80590be63e7407486db151a10149de88a5064e01ac0378045008e055c82293b521194eee9dd900b229e00048a285f31f3a031435f816b27e201ba9ddc03b037a4fbc964913107ca453c00091450be63e74a068fcb00f2016401180ff208a01149f6806b064e22949dd540da7de43047ce8043229e00048a285f30d82033c03593f1864e22949af911aa7df1a247ce53ed81ce3e7297bc6c121814b267ce8049229e00048a292610baa446a930c5f3259100067ce90c101ca000215bc5e127950006000913127da453c000913121820adc9db908c856f453c00091310bf63e74104926120d9000e01692408003000c7ce82b7000201140239045211a4ac49f89139086a01bc3eb91bd23c6446ca028f9d256244e421a81bf00b20f94a0193ef1f76402c03c92f6856f453c8608f9d056e402c01493f300ce1f548ba8693211a1f5c8f1911b27de5016104906ca7df17849f193c1841643a215bcf9d26361a2415b531b9f3a10ac88d42b7a182453c00186c300b20f947ce806b0faa1f648ba882110e61a4c84681bf26363eec03c8039056e008c07f9044a637129c231911a856f04948a790c10d2642340df80030d86016430483e500f200e415b91d500460824152820b06460d941b88251094e4c4622c80a0a58f11ec98d46938bfa4b1a15bc0392182453c00186c304b20a4411780bd2535000e860914f1f3a3f2c00190e90d2645d415b820b21191a5625388730fb11a4e00190e90d263e7486080cf00861f54035806722364fb48988f9d085e44e495893ee8d273e74015820d20d9000e7ce80030d1300b488d40039f3a4304067914f04c2010ca0587d70faa478c8ba922911660adc846860b0d1244c434a80030d261ae4104906d00ea02bc8a84689a7da4bc215bc5fd113902be15d940480eb17943184003a182453c7698ecf04c23e74067804328161f5c3ea87d910421f8400180af00ea4c448ba91e30b060ecc344878925aa237c846820920da446c2f081cf056e0abc3df46959f3a010c86080cf2816453c3ec8873082610e489c86c327811a4e34985ab0d29502e7ce806b00ce05ec0b39139208a4ac4898841b2235502622c94078bc20fd2a02c5df039d500e2f09368a80317ec01380dd24814ffe2278644a7fb0a7c19153fb81ce01aa9fcc5fd008e034413493f780d64fd692881f0a7e73e740ad8173208a4ac489c53f19f3a082c95890e902f644e29f7c16120894fb62108f9ca7d71b2c20f8620a7d321cc25353e7876a45928d8c3f523621882017c02f046e07329f2d37722a94f8e01a82b9039d4f862668402a7bf013c17581f2a7bb0a7c1dd8322a7b7150c27c53d9812a11c29ebc13f02154f568f188a30c414f4e01b85e127960ae49e8c85f0f96073a9e7c3c902f206d29e6c0530c064b1a9e5c4bd07ed4f1e20993c6a793012c12e85f910391346268841d08014dde3029376a78f17840e691b507ed4f163658620a7870e541e8837104a94f0606a9396a77f162c97d5349806e4d240e752458bf249129dec4132777446c35f935ea75f0c349d791c8a77320c417d44778f7a1ecc1e6879c88e311c42a38476a76f180c029825f25414e4601a9390a76b4ebc06153b3a3b211342a18486a763) (q (ReplayFast.packedGroup 6 0x1c6c2c38c51188650c60a2851f09f250b62a2921286b750b4346835aa85b4d6c5a3435b8f5e2e5ca1680f711c6206c46f88cf07660e541ad8a45014e0a24137821b04aa191ca0a542d91be233c1ca83d1076a50b45c680950ade23943f98583076629145b680a7033a04d45c8942f8a3e484aa0ac76f0ad62e3a1adc35b282a2912a16c56d0c961da4a15c6f7171d50a61a9935aa837015c01154158512029c137500b8b6a402a637c6f70df231ba661c76b0eda192c2b58cc2a33b467455553238cd646fa580c6f716024c8c9bf916ca45745b437b88df119e48aa8cec15703465054a0c9223233a506c5c95427866a1c6c8b686f70a264dfaa0dd41b0f620f5c1da92c10b060ecc5b68127284220d43f99425833a508e05280f4a8430cac1a68b5b0e3645eaa0ec09504a946768ce8095172a2e4ca0d856f0766160ca1080f3014a1e2c46f88e5119e1fcc0ce8129024e2e445b6858527ce16845c78b5b0f5e2e5c97ec56b10a546765c6941d17262e542c183b3284650842c183b30f16237c47088e5119e20cc3f992fd07b20f443d783b5172e2db42b6864b024e0cd438d919d0edd4bf61d9832b25fa1ebc5cb856d0c96214c3b78b5b06b24f9c5b681270e360bea97ec32b0b060ecc1eb9349076a2d1c5b681270e36067417f825d204e433c97e9212a84715842b88b8f172e192ca10878b11be233c37b8768a8431a0c3468b47017a4a02a0fc2d50d0150765c9941ba7e22e62a0cc19f1489505e3d892a4a82b0e549115413a53e08faa08c81b04d9503e1cb9348a4234844385540b91be233c429540586ee09429fdc3d106e209429f8c3b90f520f5a9e7c56b0dee1db28acc71b22b14f163288bbea783468c3b6537f8ea64df63e688e0a6f321f42605349876e0f5a98ec4af09ad4c6e3908788a2db0eb4898c71b0f11446e14c883aa1d30d4c1ec50c18f9a234a846c88911c941b637b9136a03317a4383900b8b8619da7ddc3b3033a1e24092871106453e760fb82769e2f0ed41a483d4912f225c7ce805300a23c5a7cec8971e72013c78e4897808a011c0249018805f178401748618086033c033468982e24f8c3fe806e800701548b640019f3a1a2443080010006120c8988f9d0842225c9fd48618002000c24191311f3a108444b88610fae1f548de91e3245244f41ff908d0b4e082410590c120da43a4017802b039a073c7dd822f057201e4805803922364c4698883f4a5ff180c0f844c9908221e42645191807202828a2c02f01b6492a459c5a703e1225e0008003112e3e72430c00300023e7443088978092225a430c0030002225c7ce86891f3a451421285f710c222ca89cc6410705411602b93b09f9700ac06d924b1da13b4e06c806e9d9f17e4023936303e60a64412c3a904de206c4124bed8bf2175c9e248578936215a44bc4832261209e98e84ba8ff3229431042f3807603da09cc4bf26fd027626682e726f9000e3fc931b1f3a3f2c021911b005a4f0403587d522ea000c846809d20da08348c8409d9f3a446c016931b1f96010c9e0806b0fae46f43fc8139013a060c89c84bb280a05f482281570656478c0868003211a3b3c76981cd039e0e348608231261e0bc4179883b104e0b0a04ed31b1f3a3f2c021911b005a4f0403587d522ea000c84693f10ff24c6c7ce8fcb0086446c01693c100d61f5c8f191bd0272000c84685a70bf20fd48a28459041a41b40e6822f218200bc7dd80392692006407a809c8ff343a47ce8fcb000642343fc8175112e2fb482282eb26f12fb63fc940b112f3e74874817526363f2c0218003211a0b9c98790c08ff343a498d8f9d1f96010c88d802d278201ac3ea9175000642343fc9045064a225c17592ff226245140cd818b08722fb23fcd0e926363e747e58043223600b49e0806b0fb21fe409c817f227216549e790c0a81b170c385540b827203fc98d8f9d1f96010c88d802d278201ac3ea9229000642340a5814f00ba133489886030801501698d8f9d1f96010c88d802d278201ac3ea9175000642342d393f0a7e7066c52d4267825a1f0a131c5d7005617e402187d70faa478c8ba8895039e227c9b181f305320e34131826727bf20ec4088240a323451444f90c08d230ab40c1811c88ff00a421793ca8273402c7ce869121d205c4001908d00523f2c02180d100ce1f548ba93f11f963e740218003211a402c014869121d205c40688067027241143eb91bd0b4e180c2fc9131228a4ac489c843508fd04e63ea87e722ea1f5c0dc93df05d603ec2d681ed232204e29f8d2d521814f9615c81ca8d23402c348914527ca43029e0d3c11f95215e42b83f4a7df0bec8dbd1b709b54f96001908d1f3a00a47e58043019e4cbc406832722a310dc03546919f3a00a4001908d1f96010c34893f32262180c86080cf25aa2034193842100d51a467ce80291f96010c8a8869100cd4546001908d1f3a083483680291f96010c3eb87d5237a45d486080cf25aa4f542d3860322a244c42f293e5227210d49f753e5800210e49f253ef9f3a00a423f53c1819a3e7223fd3cb2235000e001914508fe4f029eac5df057e019c9dac7fd039d11fe23f8f9d1f9643049da906d27de41140b393d5055a0ae408e900aa7df3e740ba8f9d21824ed48368fcb019e11fc9ea82ad0572402c07f8a8d1f76094c11b80f11451) (ReplayFast.packedGroup 6 0x168c96084fd065653942b0857129d20d045b6942115fe2c0457c542186560ecc0938b31172e1c6c1c8948d284153a65ad811d0d022aac5cb8b8f0df2539e0879010a9cb2c64a0b94d8a9c71d4c9be8788a9c304d43c694dfa2d60672989c7a9262553761da9486a9b720ec408823ea9b32aac0d18b92a8335064555436390660d8aa6bc56f254953562b79314a9a71a343c354d185320eb437c83310e360b043a882f9038a18640f38210a99f043427e818ca99b0da41b2836703ee09e43c78320a9970a6419882c0a9931eb41ec54c7869e0f62a62c7af298715c495254c18a261d4aa5fc3970f464e62898c57b226152f610e8285048152ee328856d0ee1224e2b68892a973113423654b788c2132aa5ac34b041d52ce1b08231058152c635380bd091952be1a8818ca95b04940c254ab8a021bdc3a954a9895e140426d54a78b0a1682a52c7ab2549528e0e28212a33b0f2c42391692339528643e84c4a93f049426d408188aa0202a4ec201252d526e3e3888ca9331c94395865b8cce196c2e654978afe4672a4ac3a70f114eae1da93aaa9270ed41eb5491869a0f62a47c0bd04ed52364188833105e233c47088bf0ede1e1c3aa86470d06186436c548b8df251721adc35b1631522684684daa90f0d1c1e8548383a60a8416d4cc38af645b21adc35b19862df2a34c4af0a021c6426288db0f11515e2c487a10b41511e1cc9446a89b0e74a26545580ba062aa28c56f0b3951160489454a307088405e86b5077e09f2661d45106b6488c6618ccb23062e3c37b9468a3071bcc1d284fd0a3e2e445c78581095e1bf437b8b5b172e0e642b8877d0f422e6438c878911c246e426d813516da0a7ca1c4cc386b6332c91183a528a2515c5ad8399198613f428f8b91171e12bc8c183c707925114a418b94a88b51345cb856b0eda234c3e687530e221c7c38c8b6d173216243d281530b41460e1cc9445289a2e5c8c1856b0eda234c46c887d10a213141e5810d06662db4a23c29f03a60b6aa22c399288a0ccc5b6829f288d52163058630a8eb1a343c554558116008a661c35b28a2488c66581a5148a515c5ad947519860e94a2a548383a60a1c10c820f168e182c11086310bc60942a22d445213151562c392130a8a15842b88b9723061db446688d922d221441e5948328c62e643c4916d0e221c64a2a8b6ca907520c5ca4cc3874a160c5cc946324262e542b88cc329070a1ca40d2e1168d51d60d294751489020605b8080a8f7074c1075475928e252c1998b6d053e06340c58117022a0504a3a802301164632a2bcb8f055a0694522835b1996488ca28819128f6147c5c88581095e0ce4a2b839d172e1a04a4087590ad64bf48788b8d119a166404a8841088a11baa2bc33927de2db428f8b910b020e940c883390a3e2e44257838728ca2e342b49481289a515c5ca948310962d1c14383caa7df0a649f7548384420eec0fb820f042e09e40eb9218a8af147c5c884af09fa21f43e684c528ae1d4c08686190e221c7c38c8185042e2db45cc83170b121e843cc54818ad213f45cb875925fa51fe46688d3108221f4a3ec45b098151ee15681a5148a0d6c9119451031a062c07f8a8d01ed51e641f88d6a8ef463c3b6547586e249b40a081fd063d51461ad94511995517e14c86ff288551461ad922328a2517c14c835116b551ce2c1916ca8e313f428f8b91171e1c7c37b946d8ad61d4c860876ca8bf0d44a2f542b879645fc3b74cc38b462e545cb91830f6a0f2c2c488490b3a233c2b7942b1985517ea2f9451065651b45ad9465171a51be9f783ab28de2e54a3185a317321eac2c1871b172e1e242b6940aa8df4fbc1c383ab099e2e5c37c856d10a6192ca2188cd230204344178287030e2d1c09282fb0e221c6c9908b98a7df0eac27e851f17222e3c2c081350e3e12bc9f7546da8be51ae0d28a44a8d3133c5cb54678ae21df2a32c09501ed518e3d285a2a8c316243d0859ea8bf0d6c5be545d8532510e1c794428fe30eac2c081350e3e067417d88330fe151362b8944ca8b7160c89854598e361e249be8750a8af13f43ab86fd171d51565c8814509f1514e3538278a8a30d6c911834b16d9513e42888c6a89b1eac991544b8f56168a8cec7190f11332e5be81a917250d6e1ca919d19960d6aa24c1910eb2159c1c7883b119a214aa23d439288b074c10c820f0c1601d21adc35b1731510e161882b286b234c3b64ccb8772467a639cb93034e29121adc39519960d6c63983d1076a0dc41b786b90f060f643d9858307662db438d878911c220cca1f8b5b06620a64a1a82f9288318640f38216a87f074ca1c943d8ee60942a1ac39519960f441da8b6d0b060ecc38d878911c21f34419836f233a1d543a884fd0de650e4a1a8b5aa4ef183493b543983a60b72a1ac29905f6333e092818a99970d4c8ce4c97872a4d22639d19d21d2325c1ad919d18e60d241a78b6d286e2e5a64bc7ad172931ce2c183b3072a0f441da94352872333c64b8c730e360cc43c488e119961f34286943b8dfa1d4aa1cd435072a0f441da8b6d286f160c8b688df119e2e4c2b3885316b550d61ca83d1076a2db45cb858322da237c4678b8f072a0f441b886f70ad61da4323943383a60942628c35325810d6e8ce90e9233a0d4c3d88b9526b6160c1d9835b0f161e2434687110e32)))) (q (q (ReplayFast.packedGroup 6 0x11846a2551180924512363c3e50d8e08ec232899e8d8f065c6a28d491a76176410382091a8233cc6a7802d0862012436385f70c422294193806d02ae05c408d8d36aa1f354c6a885d106d60df412a8d3f032e0dcc0cc8d3d04f2097c4ca82391a7606f40118d4507ca35240298419118926560cb8199132a264c01154f7847234ea0d8c1b129ed54360fb834b042d2a562868a94aa17196433285ccaa131d9431f855ea8e30b64a385507844e09f2a82c3e708d9540e33186570b9953fe38087030b9953ee2de85b10e1553e652194f7834e2c5aa77c41508563d62a72c42b08523e5aa6fcf73086e445a911c1f704f5251e05d840d0915090e4a38243244552ee2b586ff0ee248dca5d54d9a5921222a68d25103e552ee25785030989332e1d994de8487251c58c824319954a9e1c4828b074a4a9aa5bc58f0f3150ee1c482812875529602c84fa908b159442294b6a8e317b40f2546f83f2083aa35c34b03fa083a13fc53b08b6130a13dc27f06e209eaa2bc0bd0d4e09f2a24c059082150ee10e8240a86f02f42444cd38336136a1adc66908d9090e669894716320d6c12154318f4a2d1e3528b46a40b1cb4a7b4c6186720ccc63051f983ee4d6413c519d814a03ba629c5e703c92aae3c4937d171d090e5558571048652945ca4b8f867250ea121caab0ae2090ca2b8b988487314c5be8b31074a2aac14586b9099e2e3c28f8b91095e160427e857107121e0c38c919d0f120ce419988df11c22d6c5b6881323721f3414f839b09b604940c292a5240a47e416e81c525d2090a8fcc6f323f218643a752058c8e193ca5c8b8ca3f31c0496282d9000208540ff8730a2371c64a544b47877e1e6a555cb7d074a48145a38b990b062aac46691690f121c4438c8b910b0a50c2555cb7d172e2cc41c48aaa968f2df45cb8b3107122aac5cb875916fa0e9446688d311ae1fb443e8b4706722d6c14f8b8f0ad61bdc88d818d031604340a291891721446e1de8589032213f428f8b910b0212bc41f84c5088a04340c281250282540c0ce80a509112d1e46c885111a61f342c48b7d172e2cc41c4911b0796147c1458281171e2e445ca8b4729561a9438891f8a40b2df45cb8b3107120e945b68333240a51cc5cc9471223548165be8b970712481288dcb7d172e2cc41c49463172a0a2c88d4cd386a2334a88dc3cb22362122a10c57128ad46762c083a523394fbe2b894a499a70d2c4a38cd316314a9e3269180a2631be432894bb23022334469883b105652ca669c32b18a603d40528b7d16b62db414c93ef28de1fc45c68b9118e715bc9534c53a8d62df24a3cb1906b6251c6398c5299a31ec42d14ccd8ae2508264ac2990662029c3f84c578ace214a629cb3106a6314c62b8b9529920f643d38c9507262d6a64ad3ab172653645cb8b9916da15f4a7248ab843a0a0c4554c5398a6315e87487b11729314e5c98ccd06a6314c64a8c57073e0f4264ad4ef19a1315ea74835329924c349d58cd318ae50dc64c4c5387662e4c66694e90afa0e340c8913118a608749d58b01192944c6a74835329924eac8985437843a0a64a245131876615f41c6819116da44c458088df11c2087441488330f9a534462a54198966042a666c57d055a0d4c1b38365072e2e545cb90e90ace1e9c5cc83b3286e214c5b688cd22d21e24388871929f131ce58c8ccd283231caa20c58b081a1c22a0cc94728822e6458c894706b62cc4a0c94fb07220d242c183b3155623348b4878929fe1c4438c8b91028a54060fb8324a9f72e5c1cb87af1e2d50665b6941906b62cc41c88b190b065396902916ca9c3160c1d9872129c133364a38b1906b6333459854418f5243a2a0ac393069e0f52666d0e929f651043d487af2a02237c467941519a60e449e78ccca82b1ebc46f88cf29ca19341c89414a9cb53a462a828529c9540e98c91f506415286a5088d2aa0353ec1a9926528821ea4a7fcb99168e53f634694f4a9f751041b38365070a0e5c1c9835307b21ea45cb864d16b62e6437c83b30b061dac46691690f1245b4388871916da53e65c894f7828a0c8aa7ac3b30b061e2aa72c58307660874346878b11c6206ca11826ea88351045988397070a2e5ca7288d5102a193407b80f5010602f4a5e8b46a8832cc4a20864f0c9a191c5c68b9729e315cca5c544186a649945c9857d168e0ebc142821d29e21a343c588e310361f3c13694410d9953ce30c8216a9e32e64a77c3b907a153b61dc87a307a953ae1a49264a9d30d4c93254e58c9a1dbc2b38b92a9b30e445cb548d876e458aa40c7af0efa46fc2f4940da81a19eaa10c7af237d4b2e2de92caa7bf15b43b751d1843a4f7a580c75b0e360a6493e87888dd71bac25b4af98a1a2be24a5c30d00b647424a3cb0116320d6c4a394d91662252ca0cd4c5172d252e1c8894b240b237c88dc8cf15574f3c5c7494b8b060ecca0c878b0d1a52024a3cb1929b22c0435c835b15562cc44a5894717320ee43bf87a90b122e5c3cc83910c9a1c4495285610ade1dbc33e8b8f11a6144c37b87cd22a61d4c340832b07260f52637c39326912c0658c835b29b22e5458087b10b460644598894b128e2e643bf920529aa4c3498a8b970d4a2e341c283930ac21d645a3865116b631bc29483af043a1dc490588cd22362db2580cb190b061e0c1ad94d90f62) (q (ReplayFast.packedGroup 6 0x4be619388a5257b1b2c9af4ee19dba3b849718eda9b870124200494b9b924af46ac403f805a10b425d803f2a4e350201fcdc301b63b4c0358157007e011c70b92f91b0900fe6e180db00d60124769816902ae065c0cc81bf040e252c6c9803f2a79370e69b8d5505aa04740ab817d00da011469c494b9296047416a8dc2aa7b0f94011553b82f64c2a993c5e92a6a3b749938eeaaa6b17a437292e31dc2387ca99c63924ad54c674d8e9f25c63a5a9ddc40504851a460cb811a88cf1a442338e3300961d0472187472a654af60b48ed28d23119c7198691086e341a3f5c19709d60532348c4671c661faca9c92bd004a38bc69f804b1a0e54c49dd95350d22388aa9cc5d51c4d1a463eb91e3237a0094a9c8e431c4e1a4401e8d89027238fc37282d30e151a460128dd3007e1a440e75539864e22942fa86210d721cec71f8e472a6f1dcc1be836b258a1a040ef824eaa6b54d43a18e42aa6b1d24a99ce3f25c6391aa98c1970092011c0228e2b1bf236ac2758155063a0c3472187431c454af63f580251c5e119c69f804b0b9e17ac713803f1c66341c2188d071ba608641098183129604746d582ad039e200419392bcaa5f1dcc7235295832e06642e492948fd7119c0cc81970fd6008ca96c1bd037e084a3f5cd3f0aba152ca9644679a7e15740cb854b03321fac23380232a5b389c23784631a0e037407b88f888cf06f41b5837d049e171c3f592f50096178c233862f2a57489433d44678bc6119a97ac19703324bd2a94c4150485546e2dd867e8fd71fac7178e271a7e341c21784632a5236240b9951b272154a606e842f004a00f46e9940310be1f7c769806b02ae05ec0b480471c4636ac4a58df8aa4f05dc76947eb9c4e00940258d3f06fa0dac3f5803d1a0e093c6e995231c7603742159401280638ac42f92b10fbe36ac022806aaa4b104c21c94011c55548e2f1855d0a961b3c31c846f0cf51fae02585e30fd61b3c31c9225007e547e0ea867a8fd7362471380251a7e38ec01f8d0701ba10aca008e2b08721fac1048df888cf119c318551d8bc6543e36786308fd7011c95891af23e236ac2668e4302b603ec03382f50fd604eaa7bc19706e60de40a6815503020c8223ac4350485119e36a8e46809753dc71394f71a7e38dc02585d908ce11d411e8dd3007a341c6c4950f1c5e10bc0b9847f2a37217c3ef8ed2aa1f341c012842b07ea215442f91750fbe00f46c48d07032e3b4c0ab815b02e236ac71192af029a081c17384eb1bf24b5c71544758a96157423a94f71a7e38dc233836b06fa095459954f7a9ee3484a7b804b1cea354401280db2a26379c01e950f1d6a10c4a8e951b1d1e120c76486c10be64d9aa8ed4f7009639d40128d512a26379c01e950f1d6a10c46bb80c70fae46f499a550f9cea10ac73a95131bce366ca8787d70faa46f48ba92292a3e548c747913d2a39548ea9191f1000208241068e0f00e23962a91cd9b1cea3a9c2319390aa3f011ca8ec2091c1d543e06d950f00ce01ac7538dbb00924ac47475513805e200442e842b2805019e022815b00cd543e0b984351da553de1b5837d04aa543c679823b0aba152c239846501c653daa87d50f0096009436480e91a8a544c2ec842b2a2b4e4c1fa5511886e120c745550f8aba152c23980db04760dac1be825508ca53de07b8a66a5570fd46d1d24900d526e60718cf2903f478c40f49b5861a4aba4cec42b1cf126560cb815702e2056c6eb8da3061a052a402d32500d51b1e12f85fd008e0a4440281f080970dac1be82550aba065c1b9854b0332012c4ca81bd038a4aac011847507ca2674a7b823b0d8e354c6a28d491a7a543c13c86bd04be353c4dc862f19e6106c4da54f787ca0df41b98d511d9239d474794f704f2383c12f8932a9ef17ec01882091a423ad406d841b009201ac360932526bd26761b5837d04aa26540cc8197037a24b4011499580960dac1be8255032e0dcc0cc95152a3e265413c81bf004653dc4964995a9ee26740cb8199132a5474a928ec91bce097c70781bf2a22008aa8ed5131aa153dea8e94f71aa1547611b823b1bcd35e66bc826104ba384a6bcc55d0aa6152c2ac8d6104be35e2a8ac36b06fa09542ae854b1c6e545469f404b86d60df412a855d0a96012c71b8d3f255654562398dd3047a5492955cd3f1c6e15740cb854b033206f401184751c4e119c4a8404b86d60df412a855d032e0dcc2a581992a2a5474a9182772a4e06f4011847507ca54a469e8d351a8a352402592ab083633caa94c23b2a522652a93c37306d60df412a95152a4609dca8e855d0a96549c11d899508ea54a64ce84671bfe09746b555279a7a34d469d825d04722652a91d51d06d60df412a855d0a9611cca91823b2a4b11944ce55238d92548c69d82392a262672a91c4831a92065c0cc81bd00463514a89841513fa2794a90c62f087d26760cb8199133a267c011551d86d60df412a8197033254740118d51037a379c11b892aaa3f15742a58472aa3b0dac1be82552a2a354470783e51d1e180c73a80311a42036c20d9240aa2f46f409c5515832e06640df802307ca54546a88e751d1e00c4a8b8de70412348475a80db2a3710c4a8cc5f72481545e11b892caa2339d42f0803107ca3a3c690841b2a2154562a5855d08ea1b1c2a5855d08ea08e44cf951388ca) (ReplayFast.packedGroup 6 0x4c1ca008e78929700fc0178695009615741be836b0aa6152c2ac894b049e4daca0095231bd5252e013846701d2012c01f802f0d2a252c7348209041a380c72780471ab301ac3eb87d5237a45d41fa80710bba54c24a5c02708ce03a4024923f0092009c23380e9007e00bc34a806b0fae46f4104913d07fe4dc46ff46959a9e34747458695084215742a5846f087e2e3234ac4631ce100be233803f005e356475c86c31a3a252c7388199032e0f940df8023004a353ca898de5007a365c231842b01d2081c72a81710d293566233803f005e34746a78199032e0f944a581bf00460094025855d0a9611bc73895131bca18e42f581d50cf61b44762402f9296012c1be836b0bc600bc31c86cf0412093ca95402f9296082c02585e31296185c0178413264e00bc698842b1d09353621a842b1cd900be0cc819707ca252c0df802308ce012c121843928e200bc36a8d591cca3ac40bd930b0fae3b848de8e851bee118c01e93911b4100be233947101d2252c6a68d591cca00bc6aac17500dd00be3eb91e31d0a00bc1048df69a9b51c412184390332065c1f2894b037e008c01284670096500c6a08d451a9a54ec3eb91bd097654dc6aa540388ce51c412184390aba152c2378199032e0f944a581bf0046009402594031c96503498587d723c608241be836b049e376433e80af0ee639f2a01c46706fa0dac23194031d561b0c104824f1bc208dc619540388c6009423395190d863974a9d87d7237a500c9c88deb007a367aa8cc04b08ce0df41b58209049e30cc33e82370ee6375c3a58deea8e3090c21c855d0a9611bc025894b06fa0dac6868d1925d634c43a58d2904121dcc127867ca81b392c0bd8e6c8d2b1a5498553b19b2a05ec6c5539386e60de48f892b106454c9e36a8630a5d71b546984ed180d64944349494b9da20f942ae837d0aa60dcc2a5819908de4bac13c894b09194be62158dfea5e7011c9798692a5d7012c2f1837d032e0dac0cc86390d9e19ec12781bd23ad4af6037806702e6369c9588e069da300fc2338d4f1a3a382c73892bd1d72011c06d802708c610ac03587d70faa46f48ba83f50b4e227476852bd808e036c0138693101a0c9c0359155885639c27e5c197007a0b440c18118819334f47098e0301923582775c027005a3512772c5fb24813b863eb91e3005e3a1269dc02b004e34ea768c4831ae535be01e94709aaf08246804cef882633bc20d92191d1533be20992191ce12a6668a84191a2100fe01f8a95886e10a4688494b81ee030a402ceab265a39b22d4c45925d500fe6b78467152a00fc025818f01d216a46778d4d0d9620146ab83fb1a76175c0158ee50fae1f6419391bd10e6229431085f30bea354c4a584e90906351425584a701e20fdc2b1845b22aa2a622d4c6190b5236fe21f82428b5315742a58199032e16a4237804b0bd606f46b783e5004636fc31c951e9b7f15742a5846f08ce35bc01f86190d9636fc736844308c633126dfc467152a03a42d486cb0332065c0de83e5004600f42ae854b08de35bc025939d1b1e39e495e85f30c42174c73e85eb03b20754a064d718fd636c22d4c467152a03a401f8ee10b523b446df8d709da3119c365939308ce00fc6f08a9501d23b842d48ed10fae46f499a8dd89adf119c54a803f00963bac97c93268b5318642ae85530a9615649b58fcb0b52011c02180451d26380c6b78db527620c3410c5327804e03a430c855d0a9611bc21f93272a3239a297cca950096119c01f8eeb0c3215742a592f91cda11bc221932788c62e326b8cfcb0b52010c75584831ae14be60258467007e2a5477586b91b7e4be499393939bd617cc9b38dd8a64f18640258467152a00fc77592f90dbe1ae407483e5032e06640de8023007a4e7473c8d8f0be64af431085d31cfa012c3b992e31d021d0c72582d30d014af601388a3114a46f41938ed300ce055c3f592bca5f303a43688ed10fae46f499a8e84a57b4cd46d84ed1804e3b4c063806b02ae01143f592bc9b7f3b447e585a91002010c02283271da6055c3f58dbf257b120c6ae4eeb81d21ae46a6880507ca355c69d85d700563b943eb8327237a478c45281cf17da34f40df8d450d720ab469d802b0bae0dac2a583f7265a4d7c37e8d530be217d46aa86390da2252c09186809dcb4c2c0358157008a3b926abc80507ca065c0cc81bd0bd6008c6a28025007a34dc6ab930b00ce055c772c7eb1a71355e3eb8327237a229409c932d26be35546a985f50bf218e46ab8d3d0dca495a402cd490bee01246a2802d100a4d7a770c0272a312a567708d2508ce1b046888a9519e51f8e2ae8553090d032603980c90fc53b860258d310da23444679861908ce15742a5846f0d96118c0718cc5152210fc24180f0952b4cd423180e32725186e274933a807f00fc02587470e82186a4a5cd571be63f2c2d4804900863b7474d84831afd186e73e8e8525c63a0201fc04b0e8e1d0401f8d291a624b8c696403f8096119c3a68ee5007e46f445192bd08ce012c3a68ee5007e46f4451932d10b221cc3a087470c3217dc30d846700963b84a98894b090603a40788a950955252e27e86d108863bac98c894a9dcb1d043a387d7064e46f4452932d1dc24be42fb85f92a620f9499386d11dd654d47725327805a1754a9883e507ea116499393351aa9))) (q (ReplayFast.packedGroup 6 0x34f469b84250bee494c6a08fcb243f11041214ec9937200bc0028ea700ae012c3688e9f1d9210849738e0aa433485c6be8122a42f154c1b983790ab21bc43b987989d9317dc21289b924813ad62ea83f49d4f00149d24d7d8c721e3c36886b69abf108421b8e8a9a43357c9788dea800b00bc02f8005042509a62fe869303e209a46b140c79c16384c9968dfe800b00bc02f821700b2017402089b91d4e031c00284371ae5001654a8d4f1b6e382c90c802700e610d40028ea50faa3f2c0338d96818f016402e805f0082031c6a78db71ae6382c90c8d20818f01642ae8553091a005402586390bd6005c30785cd00b2017402f80410d96031c6b08d5d1a6a17e4013806b0faa0c9c8ba88a5257618846bf85d30dca35f2063c05d00be031c3eb87d5237a45d49978d3d266a37fa063c06f018e39d2753c02f00b2358c7198d3f086e031c3eb91bd266a389a064c0c91bf1018620480609d1f1dcc6984e7582c234e272cc929128a06a44b24e379b1212f47134e0f8362295a6abcd571d15379e9398a249b77065c0cc930a9b370dac2a5867d0cf617a43be4d77a4924cc26a8c41300d5348601380c700e600143ea48cb8c02232a430c25d02ce0bac430925103d9032e20d83fe815b106c121404b819602b40258d5106fa0dac12880f50b5933ce0cb8199037e017c01140ed8bc200dc92581cc819738dc056804b1aa215741be836b0a96066412880cb08da0282065c0cb015a379c0258d5106fa0dac12885ad1a42031401c8e751b3610ac2f0816b048601bc3eb8327237a229423f8ea708723ad4241932d1d91032e0568de7009635441be836b04a216b469080c50196065c0cc8e8f0842090c0768e0f037e015c01180391cea10fc6cd85e10d12082c72c40ed809635441be80ad06d6094407685ad8aba152c236809e81db02b46f380c51a4200ac21092e68197152c0cc800f2a0a0282056c04b1aa215740cb854b033206f401d80ad1c1e16b406580231cea11b41f2926f1d1e0314690802d25cd032e06580410b5a02b40258d51007615742a5846d24de031471b8cf31a4203b4121820d087d33ce0658e8f0b5a02b47078055263e35da065c0410b5a02b4707805900ba34846bb8dbb01a239d40168e3704ba49140358eb50faa45d40f682eb041a3962056cd21019615742a9921f01591f860b3806e815b012c6a881990076065c0de802307ca090c104843e8097020c0568d770b5a012c3f045ad81963482025c5ad1a4203740568d77010633cc75a804b008e079c02c8055041a03b2679cd2101ba009c023806b0fae46f499a8e748fc3383c02b802e8b5b379c73a8d21004e544c71b412d808e01aa056cd21014a15740418553015a485c01740ad815a032e2158e74815b01cc06580431c1e02b46dd8027018e1f54002825d1c6d02b67078027008604b406387d70faa46f42d6917503e60b9c05645ad8b4e4da473a412d884210dc21a8e8f1d6a4ac475340ad8faa48a40cb913d1d1e01749dd8154800b06e43f0917503e207b405685ad025a0012453c4370bf2229a538c25d14e12a0e210951094af295c5414c3382c24bca426c8151099295e51c81a9149903b67078dbb1d1e3964301842124a500fe0178d0701da33d402b8a5706d60df401f8255008226e46908cf304764c9c9b58cf31a4208ec2ae854b08e61b242328c32a6d71b4c69853279a02341c69292eb8d7a4c5a01fcd0725d600fc3618d24807f18e452b860525d61ae42f1802f01da33d402a8cf900ae340402c8d15002a005c1be836b0a9600fc106824f0cf218c4209889b1a5a4c9c091403f80aa33e402b8d0100b2345468682eb007e4b429b3c017002a18e42e6800706d6152c1bc85590cf20794a7f877d0de24c9e3c780c10d6d4bae52b802f01da33d402b8d0100aa33e46798d0706e60de49b3823719fa0834686831f05d64c9c6808d0706fa0dcc692827904be4bac6245367805e03b467a80571a02341c4dc8041262e3494993ca571a8a104c993531784be4c5c3495327805e03b467a80591a2a33cc4dc8041274e344252bc02f01da33d402c8d1500ae34043018cf31a0e3474365841f26ce3442076c02f14ae345402e8cf91a0e017c680825d06e602941be827701d9295e0528cee81db02944dc80ed0336295a4dcc9b91a7e036468349b981ca26e2541d4f915054c2e2db85b900454bbe20f84291cd14a661f28488a4bf0f94243523f821e52ea90ccd7304ba382a770cdcf04ba357a732d3070919355e20a8e7099df15741fd925e92970f244a2469586fa0dcc0cc80c3090609e2233c3fb0fc500fe2098d44805f012c233803f005e1a542f1855d06fa0dac2a9894b08b2355c0748eeb090e1b3c983824f19de082473284631cd23b169738dfe9ccb35249738d3c9aaf252c67984631a21252e025803f005e1a542f1855d0a96252c6798d151cca33f42378d11006210543f186390d9e19dc69887731a5217741fa8855245244f46ab4eb186a2083a732c02f0aba154c243836b06fa0714127804b007e00bca9186949a8b178c732494b809600fc01786950bc6252c20984211a8a3a4c732c6cf243135162ae85532531252e23380e9005e252c6a480491dd635146d0c06b0fae46f497783f49297119c01f802f0d2a012c2ae837d06d6152c013894b038a544c127846f1cd2) (q (ReplayFast.packedGroup 6 0x12c2ae85530c12019c0f380c7256210e4a8e848d0d2a0314121899d24364bca063c0470c1200ec01c8025001a001c007804b0bc63534063818f1b0603a403580ed0fae1f5411791bd22ea501c3498459260e367a0c7cd4d008e00ec012804b26521f5c3ea91bd22ea1a4c074818f08fe0fd46f08eab08b203b41179306831f00ec02585a70bc207c46f5825902b7003400785e306d6152c31c86cf0b9a1adc90c8677012e19e2063cd4d008e012c6c78dd91cda031c074933125e64f543ea8e791cfa45d431c85cd0dca3a04300889d090635aa033c0e9000a001c017803b00ce063c0ad802504c6082c30d817300de1f5c8de91e3100a392c15b8dd6900b001c017803900760dac1bc82db004a012c4028dd902724e446f784591bee1b543b99018900b012c2eb93e5015e08bc73e8e850fcf1b54962461b9cda378472985e10d11175e2f093e2852728fc0878a2484c70014003802f00ce063c01c815b1b2a098c1058d8a84c7001c017803b0072360c6c785e1004a0014025817b00de1f5c3ec91bd23c621cca0381cd08b208bc9838d9f0d864e5a0c7c067000a001c017803b007200946ff8d851b9e178407492bd0fae46f49e58e0702b710e412140678856001c01780391b1e37fc06380e900cd031e0b9815b1cd9019e003802f0072363c0028413004a35348d784cd23e24ac47408db1008a019c07d87d50fce04ec10582ef1c9500160028a95018d056e0ab815b1ae1031e8aa8005818e38cc1318e0b05263a2c00280e50c062a0a002c0c704c6382c02380051c6639c4016804b01d2063c0358de50fae17ac12581e5237a085c16882d31b2e04e475e4293818e098c7058047000a38cc738802d00960664149800700b203a40c78d7300d637943eb87d5049646f48ba80a125aa11649b8429387ca031c002819703320a4c6f2842d837a00ec0114293800a098c0638e0b1c66011c738802d01d201ac3ea91750d263ae43eb91bd01da501c117845925be027a131c0c7000a38cc7388dbf07ca33cc01c803b1b2e37942f080e90d12098c72a80451b6e26d40ab818100de3a943eb91bd08fd098e06380051ce236fc1f28cf3007637942f080391b2e00b4025806b01da1f5c11791bd23c60fd409c81cf08b23af4156809f0bd21c2c34085c30ee619ec96f86de831f39c42f0802d033203a403580ed0fae08bc8de9310818f36fc0028e9f113e001c01c803b018e063c13186cb112a120c2eb85d5114e4cb49af8deb1b3e17d43448edd1cba0c3c9428259085a216442f88210fbe1f2c149806f039e0f0c0ab91de885b4cb409c842d1db6186c40248a7800e228c45291bd23c60c9c1fb806b00de01140ab88a71b0226d43f593b0914f33c44ca45d79bb2363c2eb8e790be6188445188a523c60c9c907806f00ce392c0ab89b51b612256365818f007600e41f2804b112a37646c78d6b0bae010c03587d7064e478c45281cf0c420afc2fa85f31cfa3a044538e78912b1b2c0c7803b00720f940258d5f242a116407a809f045e356c3eb832723c6229444a932d26be360c2fa813917d9356e035806f008605ac6ad4d5f90be46f43ef88a300d601bc9af8043008a055c2fa8d5d1afe0c749574cf1821e073a5f6cdeb1be637bc453c6390dca17a492b4263913e54e4002803b1ba6389c6df8e9f031e00e46c4804b02d601bc3eb91bd23c604e40e78e3f055a54bc340418f818a03a40688e271ac6120c71d85f30d7e4d7c45191bd23c639d46af809e818f227c0038dbf018e031407480d10d2a358a063c005113e00e40038e9f1b7e031c035806f008e01140ab8d851b4e1fac0b98e06818f001444f803b0072003474f8dbf01060c9c4528ed1018e011c0c740c7864e22943eb91bd07ca012c6fc8dff018e361436586390c1e04e49af8e170bea17a470d86e50b99063e2eb87d723c6073c44a838d064e22943ea9175031e2fb4453936319e21afc10e82631d9d3b466ec8dd31b9e1754764c6cb0bf2188244fce9f1b7e0f940028197033233cc76484591da23f2c925806b0fae1f548de91751cea48546ec8dff037a227c01180591ad5492e0cb81990082011c01181bd1b9d3f2e6df83e519e6528a768c199018a03a404c8d5f236a39d2764cdbf07ca33cc002804b03320284753c24b04253a7e6df83e5000a012c012802d005600a46798dd91b1e17ac12581e505a2085a73ac459242a389a6afc04b045e092c44a8dd29a9f08bc0504d3b9c56490469bc02d1c4d2a0e0129240800b00bc0028ea700ae2a0c6af8d371a7a380ca008e129a6f00bc7538057150600146af8d371dd617e40178041137201ac3ea917526c634ec12f92411c5534ee2fc89b924823a4a69bc02f008226e47198d4f1c163ae40138ed0950700bc7538057000a26e45418d371d16353c705802725cd34de7538a83005e010400389b91a762034193806b00de009c01481570d2234da69dcea7150626e469d85f71dd6490269dc0051d4e34ec5418e75009600bc02a80571c0636d495d8e9b0c1a35f474f4e75805e015402b804104b202e47648e8b1c0639d49b14ec9805e01044dc8ec91a9e382c013860327ed3b260178041137239d49b18df90d96293a73ac02f008226e4406832700d601bc0138e749a77012c368802f1d4e015402b8005008226e474f8ec9004e00a469d8d4f1a72) (ReplayFast.packedGroup 6 0x1ce1f2806719e601cc02380431ac101ce1b983e500ce33cc1be8277018e03a40cc819708ce008c0de9295004e001402580730d9e07b46b58dff1bb2097401589b300d610143ea8e8522ea4ccc96a86011d0107b60de83e500ce33cc063802d00d61f5c3ea91bd22ea03c40f68459280e0fd477088b283db019c1f28cf3000a012c0de80f1005a01ac3ea91750c12031c2f18199014208bc31880ed080a3b840f881ed0c020b9c39b8df281e306646e780f1056e03b2233c027000a012c1f2806719e6031c0cc804100ba016407482691af201cc125820d0142116425d802d00d61f5c3ea91bd22ea0fd423385a70fce07c470f44bb9b6237fc73c8e4b0bfa494a233c02d07ea169c2ee81f11c2d09a630485e30d9e1024318407381d201cc133c1991bd639e401580ed00d608bc3eb80a1237a5022039c1990d8601cc11780a108b203c434993e9101103c66e78dff0056368ca034073a62e373c0768dfe804f012c002855d0aa600bc912802700b201cc92c8e64804f031c064802f137248940208015002e012c00285e31a92009c03587d522ea4e9402b8e030d263a4c31c86cf0c0a19dc13485cc80e7019c063802f137248940208017000a0df41b98cf300ba016413b80f11dd601ac3eb820d00e634f469c8d3510c23502039c37906e60c7c2338dff1b4e35841ee846300e623dc52f826714f9119e2eb84671b6212ec6ae45d79c96359c25dc46314e1119e1b9837906560bac430831f1ad6118c53e40c981923bac064802b005a3764025800500ce0324014802d00920fec0638197033206f41258209041a02640628d8f1bfe392c301931f24a635ac6d880550046090c0ba843d02fe2422064c46701920fec063804b000a178c2a986390d9e12ec33b867908b208bc12580950bae1c2430d80e9009203b4762461b833209d402b80c28baf01246ec80e91b4112ee03380c90096001436786050bae186c02480c500d61f5c8f191bd07f612ec2f1855d0aa6066435a92e72482169c2ff848928421a44050845907ea3a046be8e848d23012c31c836b06e608bc12581cd1b9e37cc92b90451afa0c3c1e98e588c37012c31c83fb0aba154ca1b86b68baf066404d8675013112ee30286cf0c7217242e58269252903261fd804b000a178c0178017002a032431c86cf0c0a173425d826984d218e41b5854b242e1e3c09144bb8096001406485e30c721b3c9128676819301244dc806b0faa48a48ba80c7000a12ec06492410b4e17ec6a991450412348225dc9b9005e015c25d40c987f603246bc92fe89774b9c92085fb1c2509a62ae855309761ada063c26900ce031c7158421000a389c01685d70c0e1f7497a45d78d220014713802d018e38ac210855d0aa6186c4028487002a005c02585e306d6152c31c86cf0bae173409186e50cee19e471f8459045e092c2ee8dd3112b0fd48da81cc900b186c3488e27005a019c0638e2b084201242ae8553252a201403587d522ea48a446e8df90912031c0258e2b0842201444a8e3b0bf634ea44ac2751afa391a402ce2b009215742a980c501a2358c945848704b209d41318df88c37031c2ae8553090e031c71580490842186c713802d0fba201472185ff0d22490406280d11ac609d494548059c8617fc0cb8df9113636aca7b84cd0a4210040a5886905ce203c96b47dd9c861f740688d6300ae01546fc889b1b551f7696c8e428d23001430d8e27005a012c0638e2b084201242f1855d06fa0dac2a5802f137234fc2378017002a01aca9284630fae1f5471d91bd22ea18e4302930707ea173412785dd041a082471f8e231bf21b940388e428c37031c21e45d78aba154c6be84bb81821222134c0c71c5605ce2108242818f031c2158e26818f031c02c8d6307ca019c6798df9000a012c0b98e2f0872351471d8d3727f105ce063805d1b5605a41f2806719e601646fc8047000a18240258d3700da389c3eb87d5237a45d425d82691c7e38ec367840900e9031e1f2806719e637e40238005032e066401780231a6e06f47138dd30bc210ac0638e2f02e636ac0b4806d0fae46f48f19407039a0ade22c8d4e82e706f41078e2f0aa6152c0b9817d1c6e16742ca8a0682e738bc3488d891c6e05cc48c40c79bf20dcc1bc91f1256210e472183291b560bd44e7406780ce389c2158007005e00e40338d890076374c7138025000a0adc71585d70416388c9e980c71c5e01149588daa8baf019c15b8e2b000e00bc713803b1ba6178401c8d89004a00140258df9008e056c71d93f91ac61a54062806b0fae090c8de843908fe38ba0adc609000e00bc1be837302b6120c13b42b7800e00bc01c80671b1200ec6e98e27004a012c0028049018e388c1058df908ce18140ad825904c5031e2eb81710fba2002033c067018e1f8a0c7c1a9153d031e00280c70c16019c003802f009615742a9815b04ea1222063c0c700ce001c017803b004a012c002837d06e637fc6e78e030092106c3f1860502b609dc05e80e900d603b43eb822f237a502404f40c7808e019c003802f004a012c00280c70fc618140ad8259031e098c74d860101d24fda131c6032541063e0258067000a031c3f18605001a178c00786390b9a001c0178039004a1b94072804700d64b9c3eb8e691b26545c74b40c7885610847344067800e00bc01c8025000a))))) (q (q (q (ReplayFast.packedGroup 6 0x128442b4533875a5162131c41904c509fe299827e94e30e34a594a078af648aa4e7c41f24c126e62fb93ea933b011c98745df876251d22d4c5790b5101ce0cf8072809b177c0264995a5de355a065c0490195252e1de920492330e3c91f488f873250e23aec51515f518de3ae8636853b1d7444741bb83760a72225c3e108951fee2c187fa8fbb0eb43ee49138b0e4bea47bc5911c1d23c601b940691bb18346be48c580a64bfa3f5c05d0fd522ce1cb94ec914f10bc96e4139806a04e244fc57128c122761c59180912b438439d87430e82437a133c5eb04cd21861cb8ccc900b017c8fa47fb87661e223f1c1f7252d1f762bf931a8d2b16241de879889df184c27784108d231ef4387468986e20d94128461b850e48ba2ebc7ad238d16a627f918689a30eec7ce44bb8a6214bc1d3871929121e22233c37706ce50ca216c27904fa01e4a0d43f78732501416e430f87164f3a17fc05725090ade15b848c85fb19d41ed42b98a1a32aa15bd28b00b2121a134c3bf0d4a1e5a133c03b04960792131c02d0baa17dc131806d0fae1f548de922907ee14046e142638bee00b42ea85130a164b3c1fb41f185fe0d7417e41ef80724bb4546415b832e066421640ed89d21cd206bc5e925c9031e2a983730f364b8c3ce40738346293201fc05d263200fa026c2bf039d00fe27594f6804b01540aa4005809615741be81970aa60dcc0cc8005004a341c68c80ed19ea01340638d1507ca3444213803f1a0209dc12e815b01ae26cc039802281af00140638d15009a012c076803f1a0e33d4680825d02b60f9406b840906e60df413b81970332008c07a88f082b715742a9815b091900fe01280051a32013401f80c71a2a344421383e503dd031e0768cee809b00140768cf5004a34646838d1d0d9610cc0638d15009a17dc1ff93891a21031e01280051a3234742198d0701da33d41f280c719e634049228d10818f346468e84331a0e1b2c01f8007007234442218cf7248a031c25e8d0119924d942fa85f31a5a3494353830f250903b600280ed00b234540128d1900aa33e402b8d010c060104683804b083a4edc268889b1a4a21a4696880f0c1a4bfc12c8d7d1a6103b601280051a3200fc02585530a9616746888427048610f422183e501da07be6798209041600e467e8d0d27a633da076c3e51a32344421382430b2a065c0cc862f01da344468c8d07007e00e40ad8cf71a4a12f43618ce081e30d4c10740ed92c2008a064c5e101e102be04a867680cf10a41214025815e0f94002804b007e341c03384130872347468886cb0baa07bc6798025007200ec67b8cfd01da34a42f481f10192228c99686211a4a17d431c92570dca34b2064d1bd23c648540648459045e027a0f8c04b000a019c20980af1a2210e468e85d507ca07bc6798025007e00e467b803b19fa03b469485e900be06fc6838197288a024c0f88d25265a228c8f181cf055a1a0438587730b861b7c6cd41f1a5be02ba0f7cd11087234742ea8d070d96104c68085f9248a4d7c67a88a122ea120c02c8d010bf2104c68381971a4a231412f804f03de10149048cf880cf02bc00281f11a3a4ac40338d0706e60de41318059090647c469280bd04ce082c19191c884cf34b467c837306f23404194825f05ea2d0a131c005009607c468e855d0aa6351424641f1952a090a033c243000a012c0578067152a3472033c03f0bc618240f880670c6107c601f80071a8a00e401d91af23e234b467e8cf7256233e42ae836b0aa60de42468695041634349c982db02ba0bbc15c8a7315ca127c28f8c62818f00fc01d8218815f001406380af1532090a057c0af000a34720f6c05304c503c601b889481db04e415f93d0818f10fc057c04b0aba154c05786cf090d02be00280ed1a22345468384130096178c0788d01018e18e49d280af041a33f401b93850ff6215406485a9280d02be302804b0c7200146888d07007e104c2f1819706d60dcc0cc8d0d03da02bc0de824b00764d9c01183d1129507b601f85e3041e092c747867881e300140768d11007e104c0258209041603c405792e31a6102be6868cfd006e065c1b5837905ba34a4057880110ba04e45468cf681e3082c0028d110096082467e84130bc603c4698877303da217c3e580c9045e1f9a0f6c037280e116497240f19a1a34b439f8d2881db012c6a287e2819300dc2f081cc818f34546928d111a0210549db406783320264013c66d013500160258005004e104c6a280670fc501ce134848c80cf009c1f2806719e6031c1be819706e60664039805909064be44ce802304f2097c4974073804e104c02580050c12178ca87855d0aa61232013c0730192001401380f10412377406380671cd206fc074819706d60dcc0cc85e101da010402280231b6a082c1e88e4f04860f240ba8689087a244c0bf8d9281e3031c064807301d2009c033804b000a0664701804701e2092c734820d014200b472784591ab103c603980c91c06011c06380e9004e019c6ee8e6901db00ac03587d7237a066407682b7280d01ce01380c700ce00140cb85530a9606641f28cf308ce008c0398695018a07c40788243087207b473640f187ca33cc0cc8197004606f4078802d00d61f548ba86930906099a078c0f11bfd07c62a9854b008e01146d392b11c0e07b62ce859512c1) (ReplayFast.packedGroup 6 0x22729f1c38b0edd4f7e2308cc48a7320a453887be84cb45a4132853922d94f56258855ea7a712cc085837b0abd48ce3099232a7a312bc1f584c0a7970d4ca6453bb90661c6c67553b187560ecc65353a7843a0e343df4de58df21daa675c299065e379266dc4530cf50ad6467876b10261efc15a823e986f46b431c92fe986330c466e8c390c9e33aa618cc370c9630c261bccdb186d0bf61ce82fca52b075494a5397820e157a9c9c24f0c7217ac33b5391971e2ea29c4c71f0a021d4a75ec361052e3af413553718dfa338a9b5c6f718f54da62c785cd08a21abc3ce5295812e093a646d1a328e531ae646929518d5323619c833119194d9e1538320a6cb0a6416053578a864d5a9b1c1f7077646a29a8c4b50de1389e38d8e26a66b1d8c1548382a6670064005809aa663006404d53278dfe15ac08794428f0b1a0c3c242658532099298fc40508814c6e1f584caa623043c5d4530f871e2fb2985c1d5043108460de81bf04214bc638d92f0a5ff16c435b52f98256491297ac2a506454bce1ca83d684cb1d6c38d8264a5e30fdc86752ef8a121d52976c62f0dc1339e2c08ce6a5cb237ca4b52dd876e521a96cc6fd17514b5637287329b9f0ef46e752cf8dea1bec2d752bd8c12173295dc5730cd252e2950c4af09852e3e2808b8ea52b0ccc6315261a2d2177a92fc03926a22a3292cc6e529f61cca928d25109a1494e13c834b24a30ddc3f152238d4e488a320c2a50fc509c61388640a4970d1c1ec48c391a60cec4615245875a1c8493d87dca47f210c46c876aa457468ca4b52258bce094a90dc6a70db9486614c88df11c220a441987cd05860bec0af8752a41f1794383520d876e0f4a904c01b001a026a902c03b00720b6a8fad1f51c4e329a8fac71b0e3e339a8efc7a30e1d473e1db85d68d630e2411f46ab8d561ac267ac5e119e946d638d937ea30f001c08d518185be00f416e5177803a003c04c4d818ae64d12663c1d91b0123c620988f095fb2bf428c8513198d2bf6584850f15f945c668385cc99b7194466d4235846a1daa609c12b024e304a8aac5c30b761cda8a2c64d048120de41b88c6a1c307040df8278a0334a7c3b54fcb8b1a1e72359c1fb04f51ab635686b30b993e7630f8b929dd716ec33c4d078ec6341a770c03900760b8276ecb750e362ef276dc5730cd24d12320c07d0c813b4631786de9d9f423426b4ec58966157a75ec1e7063d2a660f38a989d731c443a74d8f8de6363a755c0a50d064efa752c8cd279d3a7e16d85ed05bd3a6e02e81508ee314ec26042418722090494f87709d2f0e449e74e938ad61da2116c22d0705364e2b986690f0107ae08b8d9283d307ac0f4949a9d1f01540a54265875245a44178265107539961dc8e649d17182c8ea4e8187721e9ca0a4e7da516001c94d43d58f5a0f5273cc68d076245c42ef4e7588c223c2738c3b10d1a09ba26dc71f095e140409a84da9cdb0ebc1d88c1c9cd317a42f286d69ccb1e9c6c24e5d8a6e21ec2624e178c0a385a71dc6a91c753956945800724e1394e02381f29c0707147014e4f82825272165c37705960942725c71b0ea536c61d48db09c8f184435b4e438b1e1e6c3cc86a908a138ee35794fe9c6f0e6438186710ef538ce10886d507b138be32d8d310b9938ae3d983d89c4f1c6464f4e1f853e0c7a013c027049d386e91b87689c2f181c3ce4e13880a383e2c584869c170ddc1274e078e0a0b8a227c58b089d380e08682da9bff181c3994da78d06369a6fcc4b70abd37de1d894969be712dca8443f78c1a4b2c39941e183c20fda42bc5e1006e215a6f7c57f0bbd37ae28191869bcb049c17d4de183ce1c4409283289bbb162c1de872d1b7d376615080ff05b5375e1c5876c9b9f1cb43ce4dbf8d461e726dac389167136c638d94d284cb09943c344df87f6137a227c44f09ed36ae30f87569b4f1c443ce4da388a61aa43224da1909a50ea6cfc4050879366e388949e9b2f1dd48c594fe9b2b462c0914d9383b20b826c7c1c505b9362e10f868704dd36261de8d858d4635aa6c1c79f0e1d360608b82da87b719a41ed4d7f880a122a6bec1c31a5935e63b2822507050bc6178826a9ae351242464d6b8b1e1e6a132c36104ca0be205fc0c1017d359e290818a9ac7077c08b82e09ac31bdc289946c9abf0ccc5ba4d5d83be49c26adc70505b9356638282de9aaf18bc5414d538c5e33826a7c5ed0e09353625f93649a930e8c1d28bdc9a8b18e41284d4186662fc269fc37706d20df40594b0d961a04d45644d3d86ee0da416e4d3b822a008a69ccaf1193e04a45f84d3785461bc2618c64d186134d62b68b9e9a63114c3224d2d8542008a677c6f7298111463958cee889f1554243422d889e11441164d298a9615742d684728167466c05983829a4b0e941d08bf0988f0e8c6234d21919e0c3a68ec6a30b1e0ef4a4c879c9a33074c1094d15a41a4a2c8c64c478742311a686c3bf239d341e15183829a0316d42d8873699fb0e0c8cd82250b9933e61f3925e99ef00640a84cf5a2ee073a679c58f0f2933c603e822c85930b241c146b18d621732677c7250b9933860fb8216999b08949ff4cc9902a50ea655c1d308ce0b6a5f6c64b27bd2bee0ed821895331a0c1364a958d321a7c2e64a8383a6086253ec58b091929ce11082508d371a6c35085cc90af)) (q (ReplayFast.packedGroup 6 0xf9453e840d25a555c636d866b0f6d55be2a8855b091955b61a788f6a9771b4c24544558b1613da1f4d54d2976063408a811703160024167956d08aa1a9c47b83930f5a4eac6ad95572ade162c0a183e925a61222ab7c18b2a62016c10b4455aa9a52ec0c68115022e062c0048454aadb5534a5d818d022a045c0c580090da6115624583e500ba23dc1c987ad2756356c22a9530aad700440038098aad3185c2e6556787a2554410b44558046115453e422b84561912a7bcf5708323d62717c5cd044a38baa4ed49d1ece53dc7c1556587361e02ab1c36f06ca0b726cbc39b1b2e1e02ab0c103023555260de95489abb0e641288d5d04a90026a5d80090da623dcaafd3e7208a085aa5dc34d297555762a8855b090d556e1c99264aab3162c67c5557a392085aaa6c5912a9934563e2950487d30fa42e485bf0e6613d2004cd1500ae002447b834d1ac6555636a82169ac70e641a683d106e250ca68ac00911ee34541a6935a9a2b345400442cb8732077c6b182cb05b5553e1f485c90b7e1ccc27d549da93a4486881841b224155260e08250a9ef10647ba549d884a10c487a53d78a8a150c3e284f908212a2610b86db2a364752004c2cf0b2200241a88a8925761edc1c994e922ca39f4a7b82172aa24eca94dc64700092a2654487ad11ed2a2e25993d69513164416787b727ce5522514c51517191ba630b950a80135554aa782cf0b2228a495d87b707264f9c8b2836f076e0024a0d86e9023653dc6ac82170b7a015c8ea4a2994521eb4a444a298b221edc1c993e7293a164429680e1151628a454446e98dd24a6a961c5e9258619faa4ec6e9250d3ebe2f285e705b92a26850949d1e923ebc23180dd151155561a69488aaa71b54236554f8c5e10fc31785912a9e23daaa8c3b5076e4722aa7c34d042e0e4c22192bf27ce53a48e4554d8b4a55342c885a5147155360398a24aa971c6c5b942cb87320b2aaa4ca5b1bf1551e006800f1ddf0e6ca7f87809bf3294c5288a49148e28ecaa28a4081c3039c07080eb1ddd296e0d38499163529562b18a48946f15cc2364a2b854228aa517c4610bb25452515c37b054637e2514c0eb14aa068c51b8a35146228a451795451455295652a8a6114b6299452f8a632a8b19445035543840a13d2a92c1bd2a49550632386daaa7f4814050553d8126008aa9dc29f077a0c7aa9cc5b90b8e19fa9ebc2a127ad546e2d8951aaa6f54ac0d48505170554ae2828b1eaa2f1ca499040c38ace15945d140098012001c0614cfd873233f2167c7a70d46163ca8b8cf9059e113497d94b1090e02ec05b95372a5654e40c7949b86a2526c10781bd1a7554e607b9516aa6f545c2c786a3059e4bec05b80bb089a121ca588cf90b2218bc07b809308864afc1a882170422472469d80232a6b04f40c25531831a062c08a8154aa5f06a449254998ace158c5d642cfaa2e03d42c786a32a2e33e43d38591017602dca4c818f01ee0d44a8881bf1a76063416781850a4a1e7409f836f06ca48140114d3b807234eaa95d50f23915446a048eb10141381e1b8836506de1b6c69886250c5646bc25984b10b9a003470395111ab554960df820ea933545c05b85910c5e5264a92835104322a0c0ec9527814203daa92d2bf087d548e5bf81a91635063e0c79523162e063e0d7818eaa47068c554551f85420b8aa8ec3bd0e4a4d9aa8cc38907162cf2583c517160d545e3d388f6aa27021c58d551186a2046a583c505160d0b3e0c6818509da1492164c2cf05914e3e3b0829f271d543e351858f1bba0ef4208872b0f3953e62338351111d53de36a8470a9db10442de84b6a9a7045408b80bea98318bc36d4e1f80aa015c70f4d2da33634b41c154bb86a25222a59c18d030a13ac2924a8b8a1a145454546e9a40a3b8437485e90bca1b6aa51c5bd0b621c126adc1bd0386356aa4fc5170a1a2b12758c1d31d61356e2e585b91ab5381e0de85cb0b72381aa4ecf4908564282a4dc351031a085c9588184a93318bc2214a5594aa12645e5548f9f5e08f482b50dd8822121a849c3a105f141f6849907d04be437215cc515057152262c881ad2912068c0d78a5ca913289c0d48a2c960f143458354878c321b6a74fc3331455356674f8d58a8eb0cd453d4cf7802233daa38c581026a06728b9c3a722e6525a930d26129794ec646f8db0a7330d241ec5261a4c220428e3c32b07b13b765b190e91dba163c1dc87990e1e492c8e38bbb16421c44a019399072a2d3c3ac83af15662dd459c8ceb05324e9c4184edd96c60f64195834706a63b7293cc5df23462fb276ecbbd27620e5c1eb839f16422dd45598edd24f14ec65908b7515664ec476e8bbb0ff60e3c37c9218a4f31fec93c8ceaa8db07dca475461a3461dbaa2cc299274d34e6340936b21992c365868d38a893187c12153718bda1c1a9b5d36b26e232029b5c6f926d5304e1a3834d05550096a0d8024961b304c586513980320a9489c543986220d52a1bc3b925e5506e00c8013018550361a988b2a8130d440ec820ea80f04940ce5405818209eaa01c19116411c362f4870ca7ef4fdca004641827a1902a00cb85034a2c828bfd17f245d4df69be8754a7ff1be429953f7a1d21692922c1352489474e02d91d2a47f0e3411982bb055e48fa6f2c64d1bc94fae1c382c2a7d3049443f53e58c9a) (q (ReplayFast.packedGroup 6 0x398c73349eb842e343c4f58e51083637f47128daf0c0a37026d7ce251bfa36bc6e0d3b71cbd36be65186d31ccd328e3b287610d6e09640f649eb8eca1d8c0de83e529e6395c2f392bc913710c49de405186f60dd418f85510aae085c6ff889b0be21894302860909f601447318eec80a3225c1ba837b063e27ac028837f06ea09e43b08e2d1c0a3a54176825f188901461bf837504f21d840288da91c2a0bbc26a8c4519461a3465040518ec201c4176880d10ce01446e08c4504be36b2622cc450e32312a4f5c37f06ea09e41bd831f1c4a37f46d78e511cbe0bd426a957a93ab3a1c20d8d32913706f41bd8375063e085c2f38dff0eca1d8c2e682170aa2155c1f284fb06f60dd418f889b13d655fc4ea8d2f1d3a106c74149d58ec2275417682f51b5d55fe6818e050836380244dc3e506f60dd418f84130c5e226c7318e210aa2155c1f284fb0ec23bb417689d593ba1c644ea4e6386da0dd43af87611b8f0f443da489b9bfa36bc728889b1cc527ae2a8855707ca13ec1bd8375063e1d844e989eb13ee1c847318e1d05d6371a737d57f1a363a2420d8e6eaaff55fc68984231cd555fe20b842f1a2d37fe3b187611bfd55f672887491d3155ee12f8c44aaf323dca008a4caaef063c5599575964206845c255738de6191c3b455678e863912aafc8bd2aab1d2476649b98baa26e2aa9ce8d29b339cc20d8d1ea98317542e98e7ea8d30e5ca344fad8472073254ec2391f59207e0e6881f05292a46a608a9d0ca22a42a60c64f0c9a2a4a308c6050c22084a028c05109aa100a95bc02d0bee4adc9af54b38d864c5aa50c02b00d54976301925c99ab3d1420b8f46986b30d43288cd4a9030e4cab183d2a30f004c8c35471812a094aa34c7af0ef94be614c92f8a87f0d3c8b183d907721eca9ebd22d1bad4d461ca93aaa66b0a2c1e55305872e1eb41ed4797877e1e5a93ec6250db545c619c9172a2630ecca4b50e18eb6087493e85dea1834bf437f94a0a0fb0ecc0ce44dd8e32137226dc58109b5354e1a58d5284c701241314fbb875651c2320c34b0c8107ae1a881ea9a6b159c69a404d80660132154c2a926a13ebe1be80050c8e0dac12a4f83872244c2703c5831f75356e2b89480885b43842164bf58b1653625efc57f28d12c061d68b0095570e64a1f4a89882a4c1234cc3a715550026239818f069a00222f7c1972669002600487ad1511002616785910f6e00242f794b3017a02ec34c862528f64f9c8ea475d9252068c4844699950617ba0f0c5e503c117be3ae86d117be1a6434f86d3001252cc05b847d04e203dc51b85ee97bf1d7400482cf0b2203d43db86d32abd2f16aac80a08ebb1d74544c473031d1d761c98bc50daa559c3ae46e987ca06fc374475d978a1b5400494b3017602f43d6955508e611049f38a89089a121c2c5875d293a090a5e3cf6708523e0a5e2d4c1001245c436d95730c1252cc23d83e50c3202dc05d80bd014a1eb41c9955508e60b3c238809307a24f9c6be8371073e55447d78d311c0e356caa985cd048614541219499178a34dc3888bdf17ea2c7437b8bc697eb44242158f8897bf52640d18ab7155e2a8437b874f218255b25e2c6f325aa4f5c0928bdf178a2c545e3956d119a234c8b487cd0eae0cd46618ace97bf15f40d1819d156e2a843f788cf2ad92f1e5ef8bf520fa2b325e2cabb178a2f1c83ec33520f955ce3e294b922e30024a5980b7072645c41e8836f2a7d55b61c8876caab3006408d5555aaaa1b542398591257e10fc29655558db611cc2c8862f0a5945c607b80088bdf0e6ca9f80a106de17ba239c4730da61b4400482cf0b2252cc05b847d06a2085c5418219208a07649f69170aa8f164472c51718f6e03dc51b80a08bdf0e6c007800d2a8e00eca7f854b0bde45c294cc3e7253154c64498b2eaa232c543ee8b2697d72fac3ee8c00a97754bc4a054b381ea0022770c011000e02826cbc50d163911ce2c882cf08e61edc6cb8ee1068a063408a92bb053e002407a80bb01ee01e42c882cf0f6e0e6ca9f866b2a9251141f2843d1dfb548c2488242951704545454d978b220b3c23987b707361ce400480f701ea01e495d8ee1053e0d14a9f866b2a921b6c312862f287e223c292837d044a1dd42c58d969dc3164416784730f6e002495d80f501ee01e477e87730cd602841a88ee09dfb11cc00480f5017a0b3c2c887b7257602ec07b80790db618948ea951088e700241c987ad069e03dc9f380f500f202ec239818d2a62356caac8d3a88e70e4c00480f7069e0f441b780f5017601e49f3948d0f5a164477e844d1ab611cc8ea94bb0b16148467c84871a7652caa5dc5252aaa113436d84390f8a11b277ec393001203dc1a783d106de481407a80bb00f24f9ca4687ad014211cc8ea947a94b7255c37b897288e7356c2de85bf1a7635621f4c57b0afa15e460b4009aa9a0b3c1f486d114b653c42c887b714b611341f4869f0d4e1b4c3688009069e4f9c8b182172aa247549a68473150655aa6fcc0e701aa3bf252dc8f70f5a0d3c1f486d3059e4f9c52d8a831bf1016e02d9292a5a704340c243e9a5a60fa40048591257e122a969d56d11ee4b4c10b800907260f44aa8848aa5a70fa4004859129764ac421c95752ae6061408b81150a4a5494969557586a255ce1f48009297610e42c8852ca5a7) (ReplayFast.packedGroup 6 0x129c037846102e2364212ec05f03ba156c323854908da191c1b6855106ea15243af83d10b3a063439c86e1031e30c20eec1dd0886090a0eec4eb02fe4a4a08fc0db0c8e033c038806b00a2081c1048e511d1a38b4aaf80e9023d04e60169394823f22941938d5481b7036c067807100a2081c08f85eb03ba076c72d8e771c723b34aaf80e9114622948de832702721f840378d9d064236f208fc0db00d6014410381bd2afa03b63b2876307ca55a206dc06b00a208243b28763037a3a3475b83e50c2e03b2067c07100d6014410382090eca1d8c0de85f1019e036c7468eb707ca03b62f585cc81b70144104820700d601c42f881bd019e036c3b287630be603b42f585cd07ca10fc74a89ef0da23a8a076d5551cb5036e03587650ab60e042a88549037a036c36585f51c5a391471c83e50bd648ca06dc06b00a208243b18e351d1a3adc36183e50bd654cc75d40cf819e1b243628e34819f156c2a4864708da17c43b2876301b611840678afb0b9a0f9421f89e481b7393473987491cfd033e2ad85490c8e11b42d385ab005a11841fa8859115a21cc32980cf0bea036c74c8e611dc603b43a684e91d5d036e37b86f918e9033e71a80e9094d01c60358051040e08243b28763037a347c6878d1707ca185c03885cc80d701ac02882091a3e081c68787630ebe033c3a487051a55033e028820900d6347c1038d0f00e317b46fe406b87f60144104806b2aa60144104806b00920fec739802d019e01441048e3501ca01c2067c0490faa48a40678ec30bfe0ffa067c04901da13341fe406b884a17dc0248051040e09741318e251c9a398418881d903a601ac08f935e80d700b445188a5237a0c9c75a806b08b2031406d80cf1a864a1c6b4426384ba014410382d104c6174c75787c102ce37143a18ee3100713b407647c1884a012495b86b91cc63b9a2e9c7630ebe353a188c7630ebe4dc2168c25d1cfe0b440ab817102ce36444018db285a3097473f8e29084a17dc02483ff10d2219c3ef88a500da3b4c45e80291a8e39dc6c882d904cd0976028820704ba1d24726425d80a2081c21285f700921f0412e40ed8ec61d84076425d8bee4d7c3a4811f8d7236ba076c6150e610146028825d01da37ec70083111c0a26e445191bd01da09746818e01086201441888e0504c6382440e8e190272361c01e818305a2047c07f8da900922294193816111350c461888e09103a3864200873b1c3910063b1876110190c461f287650ab60e042a88549037a1d0470e92330bda1d1c70c412d84ce03da076c401114245d4028812d1a16097440e8d2b0e761d1c6978d1b01da0b9c188880b19f503b63b1876101da22e468b93cd1a4d10060968d1300a204b4685825d0bf2100469587471a361d8c3b0873b1a5e34cc2e984191a2e203630984e90e61174e3b1875f0ec24d7c99686b91a4e1ed41a388b888032074028412d80a220740969175114220341938807237a0974a6084370bf2188420086cb1c5110062fc8621008e00b475a849b00d504b612e843700a21d8c3af840100a209742e988c9114a0c9c096804700a209742e988a10d264cbc73d8d6d09064e14735412d805a039409648c9a9823b222e9c5f9008e07cc17387630ec22074720873b0e8e3914718873301da174c716481d8ec61d7c20045d38ba61cec722860d139e38f2404c621264a04b2200c2d326e109762008051041a347c70680471c6a03a412e88091d76120c74692e7005a39ca404c75f0ec217f412f86930d86207440483c310e612ac2c887b71d8d0976028820d1c6a38343b2837f0ab61d8c2a883750a921d7c0de82771aea55bc244929904ba183c2e68e730bd617b40ed8eb729723afc2308c590df230fa200c051041a347c2158e7287a705c46cc432182ae4a3204ec2e708010146028821680e3554c035405193d601441b6855106ea0dec2ab81bd0bce397c03886250c0e189c190809d122a13d473183d31192242c3b1836d0ebe0dec0bf8d58922b0db41ba87611cc60f4c48a8c9919261c6477649158ec20ccc657871b1dd9242e9188aed06662bd2464cc61190a0cc4632409d837a179c72f8e6313aa3a8a038c1bd0bce397c03889eb00a21d943b185cd013a39ac016842b1c0a38b409287630ec2232438887310e6613b40a282e71d1205ec4ce892312161fec2c18cca919338140238e9d24ce20341939328813b0dd41bd809d005a106c48a832111920dec1ba83210ec22774622862f13ee1c6c4e94c459cc638824eec2ed13ba1c6420048c99c8a387430188c90c5e328c9db8ede919318c44e9833511923bb412f86d31dbd245604e841b0ec60db41ba875f0ec21cc439984cd09da051417384011c1205ec48a862f1b8e3882200d33924b902763b187611c02180c04e8e830e621ccc26684ed05ce39bc96b92cd1b850276700860306ea0dec388926705da0c8440688670ec22774024871908421002038d4f313d601440de8d1f0bce397c68b8071013a344a038cd030c06014c685837f06ea1d841bd86070c0a0c8469782791a4e01c4176825f101a311443393e0813b397c68b8d030ec61d847338d2f013a39bc2768730813b180c02987630ec21cc404e87329ccf345c68182ed25a2105468b4e5f8eca1d8c1f292bc9c2b0f949194dfd8e9234aa6e0c609042d27ae4f58e4c9b5f)))) (q (q (ReplayFast.packedGroup 6 0x15ac257810f2181005e1ad8965002e15bc09c88030da24a9200bc01712a100864cf8242802f005c450813906b6259440487b10b6e17243828a5b22a6118488f4017914204e41ad896510121ec421d86830b8a16dc1f28021002e19fc24292f3076a161c40e80a51372147c0a5954e914304e41ad89651012215e3d894c2901320244a2481d87ca0f9c9264809914220241ad896502721a0c007801d01ee0284a268957119a45a44bc94f512512026351813886b704e41ad84910bee090a3f0c7190e9d0d6e1ad89508f230e4c4fb44199ee610647c045f58baa00dc8d8435b82720f9c1ad85f508da343c9ec8973125a0e444b981390bda25e42b08683125253d446f88cf14b61db23a4c00921d117d609c866d0c8e0d6c2f6868312f225cc49689290ace17ae1c885bfa8c253d2238c58f0e1104e609c890108e250842f588030ec216dc2e485bf0bea25b44a889730c961c1452d91528b7f16fc2db83e50a964c4c3f085230c62265412145eb8b8a16dc32386770ade00142f54471827211c44b29547281a1d72238c81d027225943a487bd0f221e3c3c985b707ca172442b88ed08e21c14062875d12da055c477849d00024594404912f24d63e6a476c76111d9207609c85c50b6e19e433b946519891d265768e588e77207439d914b0e7e439a39dc73b0e9243ca40ed0f122b61d0c8a448099012207220cc4191f2d23b62e285b70cf215d4476892291df24b4326897291db242c50e89a90c9e280242bc395233e1d723f0c909125112161ca93f084eb02548ed413992da04e42df85c50d6e0f941f384850fc2161c2b788030912191c13a8005231603ac02883e51c5a375471488571bf51f862428cf912c9121609c85bf0b8a1adc480868309fa16fc2db83e5090a4b8448188ef29ea160c47091b91a1e25942c3856f0a3e148c47e88fb0c6223d438c84af132a187c26b94d9231512161f283e711da02f424485870eb904e62df85c50d6e24042db83e507ce17242428677134a161c24480bd11f2148c28e873111fe245c48181390fc223f248bc49b1306067c48b48ff931623fc0cf891c91f3090c47c89fd092a23fa47ccd43092623e26a1c495094227f2695c05104a126964b285bf0b8a1adc97089a4933f5394a6f4485933e34ac24280f49a57267c2c38d1e933f1d7c2df85c50d6e0f941f38489017a267c8c585711a3d26462bd857d1321272e028837f06da0942480c9cb1201347e687896488e317142db83e722ee11bc23885730cf126964d288ff093227f2687c8ed19f3069c49449a5892e2692665c38b17d933162c783e5002e0f9c00e9235090d09f61df827c995f0b3c6c24ca38f3e36224abc973061e255a2f6c3e507ce163c2f64c938e360002632c6fd231131861ce866b0ef5316e1ce932298b318643ab435b8ae60d6a622c6f9213130fe3d18edc95f7468ca7a4aed95da0f6213ec6a504f92bd63358a7295db0d4c3ae4a0fa89e1d5a4fbc341275127be9bf949493d70e6c16f49e5a9ee109421890d093bb1bdc4eac38b28ed274e1c7918f25f9273e233888e90131bdc40449c3853e0d041da831e934b128c47c48098df2270a1adc3e706b510ee4d2843b1012168a484c945034224224e5c3e5087926e64bc892912ba538449e49a5887616fc2db83e5087a18c24cfc017001e49bc017499d933a03640728fb0933b3d3406f8ef29247012c8c5443b92020f9421d4915a3460c3a485c90b13fa19444d2490b8c9619344cf49018ca6090a464d1d5042522f61db923a916f0f2484f48a191da0694494489b8ae216142cd46938bf61a4a3aec75d12c9219eab1916490b30e549864237846e3ee2406d0a1083642a2329c6531019207650786fd139520361f2880d1ece10547ba480d87ca108421590f4901746d48b648098da61fe2401c56f2a091fe62c38cf88fc31c6400047c18b0e157a349c05304be22dc3494653886a0f94213841d1ec917de1f295208beb16642cb918a8bdb1a8c24345eb8ec216248c545d3897e0fe226ad0b509aa40822ddc4370baa00b41fa9249008516ae0d18ab4860f0c1c9a344a78b6216ec33d4043808603448a843d3872219342b3876e8703176c7d6432187b20f441cb87b2862318e497f867685a315c4a34426384be316a12ec04725d5081e2fc80e90d9620220eec6bb0ca905ee2ad928e82e31cf472040cba452032a09cc9010c9623e208fc421082a344a076cd171d2a38b474880db808e1af4072931680e31694aa68a4c80d706b4a448a4c80a30144104806b00e210a4067c42b1a3d01c668984371ce501ae0358051037a033c2f680ed1cd606f402880cf0bda03b403580db1d2208247468e2d0d9601c407482071ca21d943af843f023e1164231867f0496352a08fc5d5005a0fd442c885f10e61f7c256806f0b22055c0bd852d1d11036e028820900d606f406785ed01da3a3471686cb0eca156c3b185490c8e11b421f8e6b08c2279466292570db5033e0388051040e08240de80cf01b6047c07685cf03ae05c40ee86c50c42228c45291bd064e04e47268e291b6603a43f041dd9c6a39cc6dc80e9005a118402292aa82e303b42e7805f03ba097440181711cae39347308d8d0d8a35320b8c26301d21b2416884a702e2118419387f91ce50b4643b88750fbe229403788bd07a5098eab38e3482e3) (q (ReplayFast.packedGroup 6 0x46c268bcff320120aec7ec40f1837e06f40784d158382070c1ca954925360e0a689c9c70df22862687d4bb12c105e6687816f02ee05e47824d0f9a1e3d6c0b68f0a9a1f05d40b58ff0804f009c687816102d63f3a687c0271e16056478f402782de05dc0b28efe80370e5400681c1037a006c01395489a1b0314685ccfd1249340e941894c99ff043c49a4cfd928206944744cfb8f7646fa322c9c10c8a27224e0c6f91381247e4cb86f9134d243e48786f9123d282e090818493831bf4505465786ca0c7a322c6f71381153e32b8cfb0f36150c2a791bf06d2191267dc36506e246fc2a38644952311448f947298e521e52536c1d5041d29ae352879c94cf07dc8f4481d9522299c535864b14d910b6028837f103a093c368842c80230044003809a99f3162c2028708998b04d4198871f075645ea64cc29f068a0b7a625c7590ad620f2624c50f07d615a42654c33870e45c2616c281245d308e2b483eb08d12df62f2882c95db51f44204a958d6a4a0252dc3b722c928760dd879894031ca439185cc93fb101422a49f38b121ea41dc879893a31ad468647958b1a1e524dcc39b0ef926ce2c485710f3206ec3cd49b18df20ce49eb46a98d5e1aa42e649a98c0e1bb42e642ef85de0bac83c49a5a04a0bb480b499fa6064aa23f4c0790072000a0ddc60d237e18e4091413b8c72183c2e640fd81fa0ba40dd87e90275266e09e81411201003e2c784530d521232001c00f000526560078cfc9323003c717498b801e3bba4c1c00f1af925e6007949a92e7003ca69496d801e34b24b2c00f1a75257600793688d5b003c3564957801e38ea4a8c00f152925160078e42817f003c05f40b3801e02ca49ec00f1a7d114600784509267003c68e442d801e10b232dc00f0cb51a6e007869a925b003ca814923801e542a48ec00f29fd22660079444903f003c936477f801e1dfa091c00f0245173600785cc8047003c0114807885639d2342c7b327ed19de068924088ff35dc23f40cb81961f522fed17d16f916be915830e8aa312bc2a4c56b2181036e8d187fa819f033c3af891d01b60db41ba87610a9218ac6e34549801e01443b287632a4a1734305820e88db178c33b44018bc61b5433c417b8bb6207a0b8c7f91671047e1a6868081b7036c067c11f1ce6033c121411f80ce344c076c4370485036e105891d0eca0dfc1ba876101da047c06d4169885e090a08fc60909061b4c13b86b681b71004028837f06da15441ba85490ebe1d840bd827904a205a406d8d271d5a3b2c49184350d92266c4968c2c81b7014408f8de31c12346c06d8ea8823f0144361811f1a0633fc691825f0472308c4c9892c823f014421a80e9023e38446f4825f0bfa011c9fa94a0823f1b0c2ad854902e2397c315846d27be047a0b8c051133626cc11c825f1ba105a602887611c6237ec6ea8e3d1a1638e42fe8047086a00ac31985db27f2359402c91af02d24c6472281710b5e1cf438d8e4113e6179472f45af837207cc4e88c99100e1c4c44c41718ec61d7c1a1920f02e105a60288dd50056011c71885510aae13e46d68dff02d20b9ca68806c880301441bf837508024ac413c85af1bf637547228dad1a1600ac07388ca8b5f0dec1ba92b1065224cc2d78d03048610ac70045af8d0a16bc76f8d2f01d600ac6194685a56233ec121842b1b6516be0db85af1a4e03a401588ca8b5f180402782f503e6203c3b0825f136226bc6258e5f0e26173c31585af0d0a3122499c37b06ea0ca40288ded1ba237d46d2825f0d860bd44d78c49125b18ac72f492984724baa08fc0511c0239dc6898ddb1cf6036e11c80da81db2474076811f0485248e0288ded04723b2a0bdc6d50b3a1eca076ce050eca1d7c68b8e2d008e039c07685e30daa4ddc33c8e95045e52ca076cd1701ce38b40288ddf0eca0dfc1b6876104a23a44364823901da1b4c30286b714d602f40bd491d84863a1c2158d32922f10cc121490b801e0954128807923ad0b6e1bb836905b524264018b3892071d7c3b087b49203003c046953c91ff3f3478281591e31056e007815b005d23f600592ac8d57003ca8e86aa91f7548c5cf48a19672193c5dc4803961e06a459747f9961e068c550475d868a4f7200bc7190d31003e00b800f0ff22592007c591001e39622fbc6f70ad62f7a17ec7bb05f917b62c4879487cf15242a885a087cb0ef43cd400f87ca003c1ca83b907a20d4c3ae43e58bda17dc3ae880312ca0f944b6800f072a4eac00b83e7093a090c70988a091f31ecc87445b7876a16da47ac34123d123be2bd85de91db0edc8d44653a2ae423c12f90ca8bdb003ca14875c87cb200c4b285ed1322003c1ca875d27560f942fb8979127a24a466188e50fe641f47dd812512ba162caa745f7814a005c1f2848a8b8b1e8c90145b786824ff200ec3b121c1003e00e85f707ca23b400b85c50b6e194c00e875d001e0f9421e80f5014a43a429083970f4653a49d5896d114325e4499868d13711d76401875c8ca719e468a401d91da005c1f28d1511da007432388030486001432988ed114211ac8c5858b0a49007600b83e52765003e476801707ca003c00e8099276523b6476800f003a549a476c8031a3d228600b83e52ab920761bf8d2a9013107c21b8f649007005c3fc45c9812a11ba21dc42b04850d6e8d188928273) (ReplayFast.packedGroup 6 0xe0a57dc77301ad2bd615294188b87170c33d4a6ba9f601d233bc4210ced299e2b386f9245a214a515c5e50bc61de250fc3490e69209e073806e861b00b4217882682a3002c003815086030c34180810a943b2c9497e8b1c9433065c44c8fae89bb15fc26e45d3806a174a4edc32f25f126a61dd946c8a9f1e7c2a741c3838626a24ecc3952419275e1df8a6a91eb0ed447a49c98b0641f21bfc37106fd19863308ccc938f01446ea423d847a48fa4d9c331243107a60dc81e8935f1d7c6ca49a58eb23e0a1aec35d1d79265e1cb8d5a9323065c89c42cb822e0b2a4bac95113210de61bc8a2a92df0e346f2496985164f924aec3bd12b907862f181e08593014416441b1836250024a2c3ab19d524f61a88cc6925f0ef44a2437f86fe24f2495c3b50bad243e2c685c5872e0ee42e24653854e1bc22e2c7a3143a17122e3c79f07b510b63d089b284ef0e7433a941c83db24ac0f68211921e194a0f6c211125606fc0e081ed04ee0d94a29892e84ef171c006801f125e4d241db842d134907b6108892b04ee02bc4a681ed125d09de0df81c106ca0e544978277017a2532487c39d135d0846495890f0422342a4a6ccfd12a625fa487c2111a1e243ca2685c6921f243c32980ae921f0e742e3c953128108461ca95490b8e084436a952c84230e54aa485c70cd619b4323800512d20f5c4b7894d076a24e4a48896f0b72172c383897528e6243c108494d91be233c4a6856d0ede0e3ca4889348b8f0e544cb80af0b8d25a60e081c30ec20ee41c145c791d2006c144896883db09640df800d038206f447689a5072a22f4067824f24e2104c22c8483037e06f42e381ed1ba2032470045c79bbe032473540af8b8e16e40e081bd049e02bcaa449c58a46484a329c9970ca5270614c92448ca7343c4828571242617042dc81bf037a148c32949bda6961c22482c9051281268e29185a2932f268c4cb875f1377345417649a3872e0f5c1dc940f076a25d42e585c10e66171c35b89a322b224e24dbc32d05324faa4d7c66b2a9126b61ce8af4934b0edc68a4961934a25840d38924933f10144cf49ab8a3a484a4d3c39b0e152696a6187af1a19268e49789690d1a25d24d0c4930485264e1a18a6692a7254c482c905034224924bdc5892861254ea92896f132624e4199897b12b21c7c4a989998ad61bdc28093d692f725bc4bd896f0716264c49c83a106662664092892503221d641e18cfd12a60c3c37b8351119a234c4ea893522d220bc415829928e620ec17b82c112ea08c412d892b230624ba4ccc9992a5e25824ccc96f0a3e26642b68d029333147c1a8899312720ccc4b7893513820a64a21810d030d264e1a5952492f715ac4a9491f8a3a168a488c299264d24362bd878a8cf317042dc81bf037a194e31882128803241467f895285db0bb41a6952485df100417789a5203d0bbe17a82ef20e9100684d82ef20490bb620083b5076e0bb44d783b913b62664492890d0ece25ec2dc85cb0e0e265c1c881bf037a43348488d2704be2bec3b542ed921a1d9c4bd8401076e0ed41dc85c10b72172c399870712220bb44d683310e3643bc1e6915a85db24442dc85cb121a1d9c176870712f61004108c5cb07720ed42e08733037e1c6c8ad8653079a1b4c10842ed85da24343b3897b08020edc1da83b90b8e17042dc85cb0d6e1ccc3838679135626ec1428a1e8cf3171c2dc87670cf2247c4c989b70c9a324a48fc1bf0e36194a176c90d0ece25ec20083b5077217042dc85cb0e661c1c86581bf20ee005400f82f505da408c84c835302952436492890d122310041dc8974921b100448683b7125d243648f875b032210041da839f121a2684a628910934353144e4490d926a1d6c20083b5073e24348748401132f0f34a924911934e51644ec490d83222444a2c890c923f10041da88df123e27244de8cc31b62271442b89c6923f10041da839f0b72172c48f899711be516a4cbc9d90e160b4248fc8df0b06064448f8cc31271247e4d0891f13ad24364d081a3121924464eb81a31221007614c801c92f724d437e8952923f08741c68b00921f1be44bd45f58d061b72200c5b90b96243c3b0875f06da4594383891f132e0f5c3d986b90c8a033c209875f0b8e06fc0de8df11c32390411c8ecd2a72100422c8ebf1cfe17e42fa4997921e0db41eb891f22ca16e42e5890f0ebe1c1c2e387b10cf2268c4cb8a190d92191472049a38b72172c3af87070c8a3b324cbc5b90b961d7c38381bd0c9a344c6f882391c81247e8b285b90b96243c3af87070b8e247c7208ee7132e1ec433c89a30d923b324cbd1650b72172c487875f0e0e247c4d3876113563b9c067899713421ecc2b3857b0c5e214c10888cd068e45a48b68998921f243c1cb8d1d069a0f4268ec90f0382070c1cb83830a96001432387810b72172c385490f9a3a347c69583d90726243a693d0cd047241ca487c5b9001a007c2e581bd01e249a43838d27123e243c6968fdd04723fba696cd2d047205ac7994d2d82d63d52693c1bd219a349c8394d2b9a3e0f5a693c2391255347e0e081c31a3e0e0c68f83d1001a005400f80f1068e49a40a5921d12093476002919b1a3a347e1e795249a3b03c41ec83930b72003400f85cb02321c1c49a89c1068e24e44828015003e052c49281271e4a05ac7e94d1b8852))) (q (ReplayFast.packedGroup 6 0x1ebc3d8899b12e225ac2b586f70ed21aeca7a8926934f26fc4d384fd099225544a4849312fe25ac73293ef124e25dc4b8858312ad27864df89a709fa16144a7895512ba1ebc95c495d92e20f741f1895c934f269c4df8cd112d526fe48d8942934f4a0c4f0459f8ae21ebc2cf497f8322249a475c3e307be23aa48dc9bf1236269c94184fd12ee25fc4ad49a793d64a0c28f890692eb1bf4263491b9236269c4ba942113fd25d64d3891b140227e42878974937f246c4a749a7934e13f494149a7934e26fa4f1ce170c6126fea1089709237278c4df8a090992246c50c89ed113e28724dfc91b1432518a4acc50912b1261637f9238923727d45088a91130a278c5048a190992279c2848a050a32246c2c1944b285e28342b089be95231324510c50f048527b628789ec9423278c4b5895512ea2864a25897093eb28644f18a21142227d4a258ae693eb132428789f4943328644f18a91144213f4508897527de288a548cd0f152215c498a4a9189fa2a444aa493992723b52687c9e312d5312e734882c95cf25d45114a1989fa286428f8ae7123606844c24ae793c616144b592a3152325d44b84a1989fa278c4bf8a13143225d49f78a14943313f450c4a1d941225d450d4a1992fe2812500c4c9048527ae0d0892693c71324249894893c313244a48493129d277e28e89ab0b4626be2b887b4909f2224427497f874e25661f183df12b1259638c8ecf292d256638c94970afe3b3a4a9c29f068a252a490c83d25c923ae49c888509b1218e3d892f28993249c264857112b113264bf84c912e115de20288631c25132647584c90b0625da264c577124206442648954924306440b7896491d71e0c2bb81a1133515de4a989af0aee168c3d889428aef25c44d78953250615da264c75907ba0f8c1f0856b0dee13222bbc58711d615dc490875912a606441f183e10b3a1584420883d129e233446f894313be0e3c49b896b120e25dca4685df1261277e4ef8bed141124864a985a30f06266a2bbc9530b4615dc2c0859d0a8a151c4f089530aee16742a385450b02160c2d18921142e10149548e13230a13dc05e814524ed27863d489bb13c523ae4a788eb093625aa4d7c953135e168a4efc75907c60f842b589cd90823a924dfc75903220f8c1f08841107a233446f8dd70e7a1fea4d7c971137e26bc4a992130ac2151c1e187b5139a101470986d3088127363ac819107c60f845028a17061e160ca3c49bf935e254c90985470a8a256c4ddce130f1e4aa24d7c953242615843ac819107c60f842c08841119a375c37b8954934f25d44aa499b92861ea44bb498b8322278c50287a912ae160c50b497f92a6168a4bac3dd07c61bdc2b59239061d25ce0c8896592ae25524b0c7a90b45256690989538a46254c48349578ad6255a4a9c51d09fa256c0d0895912a625dc091894292a716044a991b911c244c24acc51d12b2256c27e858112a606848dc88e112c215844b289df262644c4508496583220f8c1f08c4b12e125862c0819112721d644b8495d8dee15ac26049598a3a25642c0895a92b3221427e895312b5255e1ee83e307c21d6437b93790a81254e1f183df02521362263c4c70a62132a4a8c58f1b7d10c60eb862b043110961108367054a09448cc803b0045106e2129117083644b2212c431084a44024a6ca1d1625250614f89ea92730f841f1883c926b0eec8fc49338cba03c2497c333066a0cc4573492d80b246ba492c5710f01248e01c9331023524761c49334921f159ca058cc292170eec1a391f88f0b0ed43f1950103ee0ddc388878504f12416351866b0db924062c3933e904f10dc413400d801a28622e2c00d0b8923ce006890e8fd300343f448e9801a2a42465c00d133504ee006813a8d5300343544899801a28020ddc00d037510b6006842c90cb0034485477f801a2402355c00d0d55000e00680028ef3003472f4733801a25d2383c00d13151ab600689728d3700344b24679801a385232dc00d12b9191600686ac8b9b00344ab45cb801a25422e0c00d125d02fe00680be88a3003422845b9801a26ba200c00d12650bb6006865a8423003434d41ed801a24b20e0c00d124506fe006891c837b003444c4123801a1dfa08cc00d024503c600685cc8047003401140c9809e4b6a057c6bb0d8a42e200fc3b122dd006e14089d2802b269c3bc400d91d2003410882ed002a343c10882ed12c223cca92834b139a0d444df8299065615c407a942f014a27843f8897e802b08441768904801b00544a682ed10ca006c117920908b254941a9834d0cf2104c2dc85cb0e0e003400f8119037a10043228fdb01923ffa00ac8e9128206fc0e081bd05da0e5412880af1c660bb41ca80af124a26ec42c81bd045e03c406285c1037e003400a801f0b960d1c1a68733029604641e681ed219e418483d8fef204e3d5401988ca924b06f417681c1072a09440df837507ae1b5410948e992a623a41e181bf037a249468789051a2615c4107835112720cac49a942f01ea0a644ac80a50fe123a6474896112a5344e0df81bd296a2412432c1c1037a21941764d0d843a39c22a9c3730aa61e6a685c39111261944a094d0387324e3a67fd3c1226133f686a842921c933ae19c89d494e7075c5394ccd83f25012663c719292e142c9be41df83be260a649c3170626) (q (ReplayFast.packedGroup 6 0x85c10785e726ed34ee109861123a934ce4298c0e82974abc008814a98d346cc634825082974cc40a54d2f80ae085a696c5ef01e134ae2d893a09a4f065c8ee4d1f8ace15945824d1daa121ada68ac55b1c26033a644cd7901e1321e40f8c928f2b153c44c80f10d3a1e524fec52113f91ca63578728990b322464383eb1909344e2c68b469a1f162c8e586a309d24cfa675c5cb08164cfa674d2af014532ae1cc8caa889f10142274cb98ae61c1a4ebc58d13ad23ae2c688ea9917159c5c44c758ac62e02636c5e70c6131a601d927080ff148403f447988f24b2262fc6fd147d305e1c58a509807065c762429385262922575c3511aad28b674f8a2c95cb0cf4a3a4a558d461f12497c92f14a901fe202807e925f24bc5724ae78a4218bc98f4ae5867a0ce45724a918dee31d252ac92f15d60cec62f4a23997231b437b8c68943b15149ed4a1b896213ea50cc6f70989106e96384548833106c20c46f189621bc250bd2c709f51d760a2875c942b0d440e9946e93eb050c4fa4a118d4e4d8a506c5630aca300a299c59100e255e429989f987724732299c9f90b2201c4abc8a1114a214cc51f8a09869e2822299ca0d13f2294c1d9857d0b2255e4038935106a62904661871b05320cc4470883305f2079c50a94f30a65285637e8a48942327e45298a11147e1644abc8071069e29541ca93ab22c629041b783711986237c46781d3111e55cc8b04a13893a090a508c9f914a616440389579072a4eac507c90f148128364fc8a3894134594874836f06e22aaa502c3f7212d280e37e8b1c9403243c59249f98b2255e403881a713f2128c59149ffa56a1d9c4fdc59111f127e60d389f927962c924fcc1a710b22c9c1ca93ab162a330c46f88cf0ace214c589916306e2126458d866d286527d609f802293e31bdc19a880a93db1bf44f5ccc30e360cc49bf407f80fe050c2274911865e24424f4c71b24f6330a170c4830db50b6e16d943d05c127860e9918d04a61dcc69e45c38b6a170a4ecc45104d126fe01e81e48f8f143c37e87568393143c37e861f141d071e0e381c90f8d26f6338865f01e1266e65e871b1915263e674871b194126363418900931716d49ae49898a4651424c0c98112aa258c52589890ade535c4e287b1172212845d94989930225544b18a4b173a262429184951721262624d8cd11765258e5c189631495261e199861a90d718aca86465590d619524c0c981176122a694f88a89303292c0d38b1e911b1e9c5a3444b889622323e3c7c7111925fe1df8cae92ef552c5db49738132476a4acc6a712b21b7a4b8c76323d525ae1d383a5182d22b64de891290d722b443543dd87ba4b3a0f4c3dd03d11f261ee87c890d70f74435488d87ba22323e3c3dd0f8d1f0e1ee87c292c7069458f495d8e221a0c485495592aa2ac24adc61f0ea925664ec820b11d9255e3d494d692ab292c0cf8b1e92930ef44a1c7a51b0924ee087900092730d3454149378676299a2dbc6f919d5016e2db805b11e924c62b693d6884b0bb42124927814a22f2483d3cf2346330a216c39d0859188e630866b1c6e1c042e587330c461b5a3cdc92d0dad0b1e0e282c68d2f1bcc4a0463b877a1c943ce45b9896234da2a9c7610f36154c1b285b90abe18ec8df454f8d2e153a475c72d13ad1326202844d1c1d0f8e2c783e287bb0f74264896287bb0f742868954910f1e3c0dd45778f121e2c38886830aed210610e801e8b8b04944e445418c321d521f1c7990f3a1a8c3de43e191260a048bf43dd8992258c4ab83dc87bf1a0c05e93be87bb13244b183dd0af61d6c1f183e11302250c1ef89270322150443e895d12a90f7e1cb84c912c60f742bd875b07c60f841ef87ad12d6249c0c8883f11ca068c4778cc3120e24c4a75893a87bf25fc1cb84c912c60f742bd875b07c60f8441f88e507be249c0d189071e2e1c6c49d43df8ff6249a1eec84112b613244b183dd07c60f7c1f089770b1a249c0c8857d1302250c1dc85c5110e25c43d1879912aa068c48388eb0a8221f426094150dfa24da475cea109d23aca443c4c912c6249c2be89728b8b13244b185610ace17144b84841924e2564420888712ed21064c08943077206444ac84c912c615e44a483e307c223ac092813512760d2445989710eb224e44208711119a4ff4429893691d726044a189590992258c2bc894911d61d644b887a311663acc0c08dca930313244b181a9124d25d62c785c492b313244b189578ac625524a4c9071292249a4a7c10f12e9252626481a312c5246e29485a2899326fc4aa894f0992246c2b5894912ae1ebc4ac8a1492af246c2b092a4929326fc48d8561262625542b5856914462784501491b923625244cd89bf0f5e25544a7891b0992255c4f48a150a1e262c4c3495792aa1404443494989922524952894f12b6168c27e8957110f25fc44349578ade26344bf85710b4613f44df8957140627fc4f987590e2224e42c0898092af15bc4c6897f0ae2168c27e849312aa26245118957131d26264df89f31cca1c4450d87591312160449c498d937e253c50b89fb0926399450949578b02255a49cc3e307be24e24acc9f1131a0ecc4ac49e78b0e167a4f0c7af29ad269e30f874e910f1d6c1f183df07c215fc38c8886929f26fc2c2891b134e278443c887d22d2234c4a789552572) (ReplayFast.packedGroup 6 0x1fb446c838b0ece2f543ac8a9f10a248bc19583a303222ae4550821d297a0ccc4218083154e0ef407780a5253a0d7434181251aae06742c08ab095ef2bdc6f34e258ad2248257bcab315ee38769708aa295ef379c70e8e25153d2b667168ad915ed38b6143828515a938a62b4931b0485389655a94fd11c6206c55094231a19388630c843e909b21346164e1d95723874a618ab69c3b1e8455b4e1983a60d348b286892ae6558a485c7111215385e4199092922b2454a3949a5874a064414c89a49c2b24b42464e11954e2abc37b880a98b313f462c4e0d868e4b02704c719156136a628e857683db1c040f649218eb612bc49046d98f3e1b626ccc501254109ce28e8d9e83f308840fc82730bde06f26bfc39d0ce217943c04d7b873a19c45394cf1919e1da437b8aae978b0e646bd4a678e3e299a34ec79f0a9e36a42d8869c95330ef43ce8a9906511c96392845103da3662474cb5d021e2e6a34ec69d11d124de8d183d28a0f141c49b4a2b99e235fa4ecc03917891b662a786a5168e27642a1866314561b626f2c287167533c6678818e907f51f441f4cf19bca33c20ffc29f077a0d0c44781bf0e5607fc8f44951877a25426fac2271be935ee0e98d7a9c0b35bc10c4cf19c0a33c249bc719126d3816702818e93b7276c58a4e0583460c0c7028b1f0a0e473c0d18b27164a1c6449b8a5b162538162b28dff03462c9c5888df711be233c7028b1310a6276c592892b162938160d18b270e324f9c39a814f162a38060958335069a40a26ffc1a3163d37f6ab886de9bf702f43539355041209ea660c64f198107660ec82188f0b0d1c3c246b38d421aca60fcbd30ca2307a6fac3bb24b50c0e181954c9be302d405c80228403014410045f58c8e17d2689c79f1a2537b60d18b26911b16344464de9817a488a181d2e10605376e1db822128ad0c0e1818d7f9bb62ab2181cde9031e35fc1814241843a0a141204d7f9cca35fa6f4c18f060637960d18e651955378e1c889069bbf0a1400f43039bbe0c0c5564ddf8606376e0d18b1a8cf74d0c33d4303860633c46bfc497156933c60d18cab892e2c8a181c303244d1c8e0d18b1086071c8c0c783030f5a0f642eb8371108a16440b88ab90bae0ed43d68a9f03222a9c66188df1b8e524455248458f5a0e5c3358251041a1b82391c18f0606068c3d683d90bae0ed41958b15164e330c38d851711c21f343a98b1d0dfa524458943038e460c0c4228cf08e4732ac181c3032496063a181c845031e0c0c3914cf18b2205c455c8aa7156e55145574723908a16440b88575153e2adc4498651119a00143f69169157215ec1d8858b0922090ca7a87fb0d061c4468a8e131bc635fa181ccab034616441da8171164e2c942bd83b1112619449f388cd000a2c4c248916906761be4121858b0f161e2420286830e222c74340811d1a2a45746bf8723021e3fd46788303079e0e0a655c1a31bb521166ef8de5153e15f455b8aaf15722a9c8b6890f0dee143450388e5154a21144058647021a0cac6554de59bbe063c1ca8591076a4f9c1e8832b0aea2a7c299857d075e2adc5578aa51572143497e8a6709222334388858b04861fb48b494f50d0634544a38e131afe00346f1c555014a501c50b4ddf8346063c6b48ddb964e2c545928b1d293e37562bd89f09ba3193c9e24dcf872e4c326e5ce370e02172c36e4dc787621d6ca2c427184e245746784dc586e2175a6e1c21d050a45126e0c6f7166935560438b0e8e47162c2028d5486ef0c8c1928377054a0a9c0ff81fd05da1c8a6dfd3010f652f56325864f15b50956325864f17a9078e0de89bd04aa094c112881f03c603c2102c20509e936f6948937695f30ec455e45158a2e145457c4db98f4650da6d9cba1093a2e326d7c19727a527a61d689e8857b00d415e44578f3e115a09dd2cb027525663d889589a370e64a414d0d850a34324a7c513129d24163cf89048273140c09c43138626474a4c9c22109a117761dd89928ba717742e94c89a6b608841db8faf072a322211ec7590479269619c89a4933f175468d447f885e11fa103c437040d1cbe2108ee48c1b35fc397860d133d2f861d183a7074a2f8269bc79f0a9e0e6c6d481bf0a8a1dec33181ed113234da6d6c6f7170136a61cd81bf0ef9369632593e295b30a0456c4d9daa622e226ccc39b0e061dea6cac3331986457c616c38918590f861c583e08f2b06f48c64723837a095222bd1cb0e461e52115c457045536462c592108d3f47248ea869f091504ee948813a840308841004d8d8c5e10926bcc58b239235e422a4d898c1213d26c3c6d5043135f644a91329af34724aa14d69872a53726a3c1d31a5a391a397c405274a1cba68ed36726b235a2397c4050b1635fc6a393031a391c9e3b182ed13950c16393872f060935de4fa89fc9aeb18ac0784d458c72181436786b69a5b08946a24673872a524a212c353042d07ee1108673252a07ec69680be84030804212815b070531a6110839518d110961538203084935b637e8c0e99130b241274305860a32226b4c9bd04a935962f192249ab70ddc085881e9ab345a41d887889aaf16346e74d55a682384a6a7c1d328d5081610284f69a9b074c16d4d3fa39234fa6a5c4392aad351e202934c95eb051c57a4d43a3aa31b269fcdc118db085c636820e9a7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe743af8387067204bc424884b10f61f3432486af175217140f18bb08b8b15a437e850118ca1d5c08686190696388c2e281848c93163c1de8d570f3a2ec4262c711272101ee03d8bb8843f0ce448e407ba5c22ef403d8b20825f0ce430d407b81e601ec5ba8b4f121222841c483330c36211c42487ed102652f42498083172603bc0528fbb176202162028521087901ee1d2890911422d3c04280832876204c424891d06560ce45b1839b053e54fc0cc807b271d021610e83a5025e2d8c19c80851b422472097c28b12a60e6c14f834517622ea42c085690a0212bc10f8813025e380c358421f874a1fbc07780a5016e02ec0ce94ad042b045408b8022825f204c43d86b11b1e1312042c0850112163c10e828b12be0ef41d28339123a211c424884b0fda205c10f88130f9a1ac40e280ef0696029494e826b0d061a2c0f38d570f3a08545d887110c3216043a8819d07ba04bc02787c88c6f28543ca42a786964942040c22301010a961b8836f06a22aaa0f1c72d028a0d2c4a58325054a07f40de872d077a0e741a58d1d129607f415381e2888f0d4484e421f888e1a1c324821f0c6d218e08a802283ff07fc14f82251555171609e81412616321c10b44d38eae134c3a840f3956603cc04e8aad0b8a1834668851d04861254512460d955a183424d8a2490170a2400f45c58b8a2ab236bc57f0e3252a48dd93ce8b8b1b5c40585c50ece1ec4431895926920e4c45c48638dae334427e880b0b8a2554519886325820ed4195857f1c2128ce56983b315f1202e36b93ef156d1b5e36b8aac8f0b1be41c78cfe8de32a7c09a8aa68daf1834a6289810de2531436b92a50ac2260455c8aaf156e27cc37b864b0e221da446987cd238e52aa36bc9810c1a1b5c378c57f155e15a438c8ab70c961bdc3b488cd22d2220c8988df70fba52a455e8abf024a1e1236bc7a9157118368ff8a32813b03cc559809d0c1a17143d885852546168c1ec832b09fa1b5c5618b051606160c37b880b1c1a2bba36bc6d70f62168c2c292a30b42218c1da836f192e151c07b94910d02047493181bd283213b427586f11c1e172c0eb862b1a751b5e3d8858525462adca488a9f0dae23348b494731c1a2a9a306c60d156603cc04e94c5159a2b1c5564acd8f62498c952854510c60dbc1da80f7029e06f4085949102392b1e3d8949111732b1c55b460d81e602742e2ce651571027604e8ab4848315c43d785a0813b2ab41208add01e62acca6292e1013a192c5668ae329fa23943f989a10f06161428e8405135618342a280a50b8a13da04ec09d154615b454f94fd19e2237a04ec7830b0a2c2c2498aff0a3a101404e89ab17aa1bf42a292cb15d213d49f388b897ab10143e289aa840b0e44550409d8b0a1334209851d080a26ac3e2854525224b2c18892a9040a1c1445c908b013a44ba56ec0f31566090455692e1156a53145ea8ab715ba192c3c188bb1c1200025ead4c50f060c4456ecab7153e1e0c5588add27ce053c39a8aa7026a1c8482486c320492b762c1856d15ee49e456e86f919fd2bde1c78aa495ab45ac7dd4ad386b62a82563ca9f07662ac491586d6848303cc5598241090a2ae2120cab301e62ab45638ab90f52531438792e9155e1bdc551856d156a2a845ea8240958f531455b4a19895e28624e6c4af139903ce0798aa88ee30fac287877118450d6e1ad949681e703cc6f34ac187d63eda36bc56d1126214c56945af874e16ba079c0f31559086e27e921281e72acc10d86d701e5250e18791bb29511b5e1ae8ab9074e513455b856d155e1bdc18788cd11a645a443e949715621b5c28e84fd04860fac26084c70a6e04348b6878b154e1a0c57a894710291b5e1ae8ab9289a2adc1d38aaf061e23348b494971562234c3e6887d0dee1b5c1e492631b3e090c28783eb0ea6131c38d810d154e2bd440ac1bd01ed1b5e6cf82430a1e0fac850435d8f4a4c54a3186a323964d5c3e286df017647c2079c21b01e62aca07ec65101fa224a079ce1d06ba4fbc55c951901e62ada07eccc911a903ce3ad83a3153e2a840c885830ca2087414083e11126227446688d50fda45a440b883b102a44c4a4a943b0e26020c07980a5139209ac02780fc86bb4fbc3d2931528c6250c35191cb26ae0ef43e280bb09d247c48aa8d010cfe1b5a10dcab304360d7254cd2cb096d236ea4b88db1b31086e10d8de694fb44c438c850911c21f344d3421b956a086c554484d935614742a285471376168a41fc1910b021404257883e84372134556821b0ece1ed41c58bed119a45a4325856d254a151c53e8acf074e525c56389df134129f61c583a51572525c2df94fd15621a0c55180bd14f9086e2c4838b17da236442888cd102e192c2b6876723062a8c14383a30c3616dc1958333154e498c00280f7037a2a9415283991a06074c4478a831bb2086c5be8a98909b2aa455b8aad284238741ce8571242613f442686f307462a7c55c81910b0653f446f849310f6090c4ef8aaf156215a425784c108b63892426d21309fa2a7c55c858329fa238424991b90486277c5578e091562136c34c8aa7154a074c14f834305b917ae42694bc86bb379c5568af71c3a0d7455a856d0ece2f543468e2d15aa17ac5604e2d8d1a1d9c5ea856d071616fc54f435d95b22ad4554856d1b4a235440a88cd102e) (ReplayFast.packedGroup 6 0xf0c03d84c50b1a15cc3af844d0db2300c399c0bb0efe11ba36cc58d0ae61d7c34ec44d0e12300c206869a898b0e941e1807b176216042628b75026a357c38f891d108e220ca548ba8898b198c1e19577098a2d8c1cd829f127a0d141de869d1c3e02dc01182152a6913165a783bd17620e941458db5078604bc423884b102e1f3436c929d0d06163c262879c8db355dc052869d869603bc46586d90d391c9630382168cc7163c05e86628db30d2c1b383bd0ae60c8c35994b88d83104c03446b38cba19bc22846b18efe4d1234ec58f089a0ef42b9875f25f612244438991064a017c34dc77f23b11a663378cb88cc71ad497d45eb878655d22a9c1572aed153e1c485ea844751ac1118214856701ec0f1825b01e62d8c590866b0566372c630437789b648047dd42b38f3e2ef41598b751abe1c6c3fd88e10f9a19ac1bb86f30e061c043a885cb290d0dde33594f885670a7c1a2866b111e1c0c38087330b9649f212dc1e300f60acc1568c6b120a2c840c88c47070e2dd45a78bbd0532099438d8583108e525458083cb11c2096c70b42b380f6078c15980f2858f1c649bf8df685672c8419c8b4f05662ea4335834b25da2e4c1f590d885671e7c5de858306720e1c1ce866b06960acc0a2818b030a13f4290810d17262ea41f586fd0d32131c388888106ee1f44163868885671e7c5de8bb10e3237dc47087cd2721078e079807b03c60acc2a785528c6f0614276818c8aa72c845ba855316c60e6c6af871b0ff6238441987cd06a218dc14b832c8c6f0e8417d9093024a079c2a0c18b042e13f42a045539b062ef22a7c553167109a62a78269168e150c08c4553855a31ac2a98b751642173e38d83a7070e06442c187fb1602237c473882910a20f2c96c8a708aa72c841568c6b04fb2dd45de82991a261e7c2a7826917622d1c3f88543014a09f4359836902310ace079807b0566078a22bc34b03ee5434107862b05e60792159c2b31642160c22b8b631752137c5d88719226212bc28088e12372135c05e86a72745137e1a2829f028a1f8a22bc2b3055a115c5d88145069607dca868185041e18ac4df445786722c8438c913111c21f346a9950d1726186497742b38db22ef20f1cb4f00f60acc59c8b7503c62ef46af871b185a211c8b487fb16410cb607b80f5016e54fa159cb2101e601ec0f182b301e62ef41968b62878f02dc10a432d97520d142c183c7176205141a2832c878f37dc38c88e1237252a4092832d830a03dc07a9263016e1a6a159cb39177a160c3ad821d05020e1c0c883a3067230b48b988471092212c5d891691076204c43d87cd028a1e2c34181ff17262ea4287856907d61f1c37e84cb0c320accaa0823e81631e7c2c791cb01624d5c24586130aa508961c4821d16ea0cb41128bb10f3e36141b283118f3e1a8c22b8e690cc61dea112c191053204d438f8581198a1fc44188835014a1a8c3df8889091614f426f41e396422d3c651822516c62ce40f18b751abe2ea45d88c2d109e136a0f1c79f03c508966518c471b6a06443cf890916ea0a0410e832d053248bc4238e491075078e3948d3682a7153c3cf869d02a61cac392407b91f62e1497081e31832078c03d87830b9e1ee460d864b17ba1e0c14382250622430a0f1c07b0b9e03cc31b8bb9078e078a227c351089d0f1e5dd856d1b4a23348b487fb07c21c6c5ba41e38f061ee433e8c310b06430c14583c9078e078c61c834b06a215b42df8c27184a1b049ff463780f6173c31b8bb88c9302ec01146378b0618da227c44f022a346a31bcbbb169e0e2c93c45cf970a01ec07992e11772173c1ce86490f061eec5ee8783050e089431b834b25e22fc231bd09d067218dc5f34649969e53f447388510c911abe34685830d0f508c00f4649969e0a1c3c187bb044a192419583510c360e1c5b14649a13a0ce45b186379a8e51ea2e7cb211772160c6da8b4f12122284143868d043a111e930801f01064672112c68d050e432203dc07b1709078610c8447041d076e1128da280f703cc03d81db03c22ee43258bba83c307845de43e183ee19044c9834b0c6d07865dc918303c20f843de90c3050e2f721f0c7bd17ba0a1c60d856d07160f846238d4128550f861a58bdd18360e8c2e0889d0bc62a0c5f341e1977607841438b4e83c30e942b6838b28560cac5f688d910a21ef45a7889d16c62a0c0f089870b822dd20edc07b0cfa30c40ed8ced0f7230ec14590c283b7076c5dc41e3879243aa0edc07b0d2201ec618867d01e61ef476c8ed703b6311c2e78c6b07c2078c610896918b9173e1a88d5f21d50f866408c2518d60f8462041e3870e0a1c9178849119e2fb461c94591949076e7cf80c5069643ac19c90eb079217042e781e303b641bc01581cf10020c9c249806e83c732046128c41043a124c685806f00564ed203dcbb900f6078c5de4637817202d4536802283c7460c0f1444f844218da223c60b24c647520ffc521089d078e07981e316ea0ccc5a7828703fe2d8c1ce8351088e35344f0808b24c61a6a0ffcb75169e0e1c09788471092212c41788290f9a2ea45908cc517620ccc37e89b7021a07fc0c385c5827e050c40a41ff89fa14847ce875683c70ef45a7858f03c6482c2e08799176238dc3888b6317520e1c097944f171d078e0f18b63068a07fa0f1cb4f050e)) (q (ReplayFast.packedGroup 6 0x2f22261c6b116810fc63d3939880530fc401484c28d63489c35886fb0e9227fa239c47307b11e562c8943e8ea314840c646b1a44e1bec5a9826916220e4c35894dd16851ac61a788b316aa330c47091b9034e28f45a88b4b09b6125c24e8b4d1692090c2b98a8b0d62148405d80b7042a063237dcb1103522d1237ac28b15a11bbe594828b16a10f6e1cd83da8d5f1cd48a0466b8d1a08746ef42ab8dde0aaa32bce8b041d195638c899a853b19a414e4645970e125c5bf46158e3e29fa2e7c50d1701172e19a8e4a8ab7293c5288a3b126e23ba0b8d1930cea05c4a38422d8ab608b225dc3330975154e1408de48a7f1dfc07744bb8e3e266222bc7210fba42342d44363967e1f74596432f8c66195217ec2c105860714086821918b20632170c1f721d253a41b48353076e363469e827885b70a641d493a7277108d614c838d109208d44149364856b331441b9388846b1d6442388491076233c11a42b1931612da157c38f0eb20ad211fc13d25e908f610e864d0eb208fc157823d0f7108fe3ac94db0562406411f427d813a2f1a02bc057091507e67ae816b1fe502762138433086a3da2044d36b21e101ee79d816b1fbd0076044809d29220274044801d00f6055c0f4c39d03a60d344f082db012207a4150811a83d30d34555837122c9022604e8089003a0e746bd80bd250222f432281f901ed022604e82e103d22d8c3d6801d18c201ec0ab885924b20474044807b003a2ef49888b750e3612ec7fb41e996c60b8403d81e904fa2ef20f4cbb9169e2c8434681e885c3007404e839d29b909f600e8db9013909ee05e864504f502762a9807b803a01ec335832f00f602749e5801d00f619ac13e8dfb13590b161c3871b26ca46aca4a42a582820a92159c13d22f10a9609e81bc84fb2e1415988fa83af18bc170843e82e30b4c190407b803a06fc03d809d02e20f641a78edc82e301ec04e8171003a0a948b14171803a0e7403d809d29d22ee400e817100f6027407b827d239a1a240eb81c506e60d4c048808b073a4eac5a78b210d1a1e0ca7e88df11c220a48dc87cd16ea0bf42a28543058a31dc63d84db18fe27d44fe8d3f18e213ec30f83eb234e0fdc88842c58e364b6416242fd8e3600741ce87810de60b1417e8d9113ea15540c589fd09fa269c63842fd98fe508ca7042c585320cc416294cf0ea509f600e839d2756092c1a981e080f705c43c1801d05fa01ea0b8c17104fa00741b18457197e1eb41ec84bb9b8a211222bc90500390d8e03d94bf17790cbe04a8d8084fb00740df801d078601ec5de8b9f0f3e0acc62d8543168d06fe04a86751b0105c62b9801d012a19d49a2401d837e00749828b85003a06fc98281710736171c5de94032aee364c3808703164209f41978bb084fb160c0b8839b037e00743348ba9074e364c37987190a02525c13e88e109761f3409287530e9e0cac30c8e0503090cbe5458edb0b96251c3bf429d8afe09f64908445146d09a63d694c6837f05c400e81bf0f5a52420dfc1bf170902c61bb80a50161078e134861504f502c635180b0837f55dc0ab81e282e305c40df93cb003906fe0df890884cb02d4a83422586ce195a0dfc171003a4f2c5b18b85044a06fc6358b751642173c5de4225844a06fc00e878318d62c8413e8b4e844b06fc00e8b851a4a089459041bf96c606fc0b8801d08ae2d3a0dfc171003a4aec0df425b98061dfa0dfc25902ae06fa0f1c1e311f506fe47d825b170905c60b88265003a55dc98283970f5a373c5de8b63075a1d6c079838d26921c6c5a7821d037e2c82132cb75003a24acabb41bf853206441b18944803b2ee40df8265072e53a400e4265803a06fc1a988b3177a2ce45a78285043a1abc5904195814a0dda00ec01d037e296c0b881bf003a0d344598195177a2acc5ba83350e362d3c142868d140a426a00ed2e1003a05c2044c32f0ea100760df8089297e2d8c0ca85730ebe113400e858b18061e6200ed403177a00740a78b0d0e6a389c81282850d8607a45ee401d871a2b245708af10b060072044d2e1011107a61d994f516ea4eec4704195837e064e1cb94dc81131eec55981bf0f2a2f445f38bdd180a3074736868d0c9e08741c6839729ba2fc419782991b621c6c13288df11c2238c4d988111b8e20cc37a86fb297a14fc0c9819505f2022414e81e88f2b2acc3dd81bf072e53743ca8c25184230ec6138db10e36238441989448f2b06fc1cb94dd03221eec5a78b63177a1e545ba47bb987e06fa223c21d050a111a0dfc1bf17091ee614291d0858f142c163479981ee498c3bf47959b8e4ec23a8c33b18c51c961ac87d28bd7504447141bf977206fc1e18908837f17ac0df465d873633ea2c6c44d0ea1137e284895a898b0ef440b888304da079ca9d8d9b23d106fe0df8b2087bf1c443ae41bf878601ec1458db5074a13142c69577177a160c0df83df11ce21441e5865d09be357a32ec3a5043e2d8a1efc3df0f1506fe5de828b1b6a2ec43ca839b177a15cc1e187bb237e1df48b9865d037e0cac6af82030e4a17723cacbb1051630cc5b1477b8b06339a2c6c4c5078601ec2b9828b0ebe16345de8b4f0b061a3410e801f014a11342c5875198061ac62c593bf0e1204ec20686b08b1b13141458bbd17622d3c2c1868d043a177c00f88e1033646e488d8ba8898b) (q (ReplayFast.packedGroup 6 0x2c941ef930509322c6a1efc00f03d32c8c2518a3882a715ec59340b1961e003e0d181a902a62aa40a980b1001e16440f4890884cb48b4ab641e983522e241c882ad0d2201fc5c081a90a0a23dc1a887590afa064437b93cf095e273446688d3110621f426d918909822dac086845b030a548c0cac8cb01ed054e1568889256a02c605881a917161644484800f17120e4415687b702a601fc6d68cfe82a7164448481a9001e2e241c8957702a6237c467876f07a6191c90d8b8682a751cc89887fb16d60f7c5c140b1855a2224007834f08e627ea007c1e9053a06a45c081e9053a09940d4800f02a602c45b5400f832a07a42c8829d04ca06a447b9577170e125ca91800f16d6078ea7886b3077a0d1411f8798801f15cc34c829d11ee0e6c1bb80a50b1e113438480ef091a003c9cf85cd0c1e221c35487070efa485c3c98d06832b07a414e826503520e6c22b815316d606540f1445783d20a740d488f7170e125c331952284cb0a740d488f70b2255dc15687c917060d441df86b52642099466682150c6d0a7615688b30f460d3ca07817084ff04d422b41e983d206a45c583b30b2255dc2be81910b9e2e043ca87d1124244c446f88e110f646e426d911b16d604941a28185053a043413f95228fa306a415687c925c223da3cac1a903d22e045c58591121255dc1cd875f0afa2e1c3e8913111c2238c8dc881b09b6446c5b5812503360d140c28d0d0f2a1ac23e8c1a90fa223da0f4c2ad03d2222652d817083d3239c49b948d0d620874134857d03d22ebc4448baa83d324dca4686b104d223cc473839b128a37dc47088e32372206c0f484db128f53745bb41e9843a0ebc2be82850d1a007c0cd826d0b52079c388872111ea07a24a2c39b29ba03d40ca8b7a926f23cc0d38a53226223848dc8a4909b64f9c52048f3855a296c03f48e783462a841cd82ad069e2cfc93286b100fe37dc47091b9166a136c454d4dd165915765c483d3170d134659e8a19166908b609a8a40844f157411640b586a20a7c0fb86411c9e502401180b5044e13423cbc0bd1151078e352879f03c61e5a2bbc3b30aed22e62868b3491531ad49ab48a18dee2dc244ecd552a262f2a3cac29f1c9e1e5410a46918b2225fc3484795833237d216bca1b0e09095e16b8256857b174c8e282bc8dd31ba436d46f181ea03dc05c877e8d3316c42d986988d5f133439a8af30b22149c583914089ab189c31680f083d32dc488d8b7a82e301fc26184cd113a1e540c7817103d22ae438c84d527ce053c39a86f10012413226ac18f072616443d989f70d5d07a644e8a9e82e322743ca818f099a16440f48ab90a0a1c6426a859100e2063c0b88aae8d5f2ae489888e50fe616440388aa728463eea0b8cab5157244c4471881b11c246e42bc859109b6446c553819b092e0ed46868aad02e22a820f4c89d0f2a063c2668591159e141438c81e909ab1eb49f385270d5d07a6565818f072653742bc8acf0762525c47091b9158a446c09287190a0a12bc26b84cd0b22149c038818f0e6a45040f48abb050a135244ec795031e0e4ca6e81a3031e13340a78735164e2c5438c8e008f2b063c1dc9165031d123e2b38ab685731d842c7848e80ff0ae403f87950e921f4e58f81a315611e5603f82b909862c7c0d187951562458c5d983b9176e23bc46f88cf14121f4c70c8bb48f2b2c7c0d18ab10f2a2c7c0d181a714962ac41a7857d11662cdc5d98bb7043a222614286878d1a1a1a440c6cd1b4e1d3a03fc88100fd156e2ad8b268933126451c488188b20c0c2488733810a090a2adcb0f164a2c746f18b1480ff0ae4261807f11121d24980855b010a36ca2adc9fb0e66069c2998a4f1102156c529488980fe0ae4261954d03460c0c9808ab911124c149f38ab7154e2abc50389070c8e358c102488983464c0455c85ab29fa238c40d8a13060616ac0d18ab919f2029468694650ff121065bb849d16d909de141929c80ff0ae4261827700fe2c6c3a4859126021ccc47c407f96362224740807f0486127e24f8a3880ff162c299807f19f21a0c0528b2714722c3c2bd8283108122261a78591256a38ac59188818ae6284c299852119f213242028e7d268a3514220484f8a42213a399c44d151615cc399858c909f1d4407b80f5106b1fa40c548298106200a13bc2b9098609dca4f8303260a2c941c9930d164e4f9c54f857b163a27c458a42efa08a0bba13bd54d04ee4f9c5928a9f162a145c58e93011baa2c9a13bc3030b2215cc4798b2310521fe413b837102e120a610e8b270af60c0c142868d003e02942c64803843a0a1445483d285730ae43e481a9163d1f265c182b985723bf404283028f774ba407e42b98f9206a45c184c30f920ebc3dd8591035223dcabb8a8b07b6322c5c4946517020ae440186f72ada23348b48829106a2e2a414c82907b700241ed484580f2008a3e4c7c9163d171e1cd85c68f93164447b87c92aed20d64868683128e1dfc07b4829859e1a8c8e58d0f189644fa408c56316391f4e2b38bb48f7723dc3e981a9163e1f4c0d487bb16451fc6a5180748fa72e1c3e8cb830f7716443dd818f0f932a2c3cc43c781760f1a3ddc49711f507861a881d303c11ee63468840857313f46cf82b88db3158c5d5458d8b161d7c2b986d90b191bee37d828705022f4a37dcbfd050a) (ReplayFast.packedGroup 6 0xbbe37e89eb12ea2c9a16fc01f001e2c4c1cb8b5d0ae653744ba82b485b71a3422342b596d22d7c5b0827f16ad0ace37e85650eb251fc62b42338a76064444988d510da234c41588cd0ca20e443ac83ab06620a64a2f94cb107612e41198468854f1bf419882b4853b1bf49e8426f8ca23302136c14522f1096e05e82a683ff2614449417f8dfe4bf491b84ca803f23dc12d81ff003e05fc5bf8565162e06440078b59165e0e3414e826f171236743ac86f9119a234c46b887d017a2d141d7821d10760a645b58ddd04da20fc5c0426f803e096c0ff8b17165e003c5ac829d0f3e02f46c28b4506ca0ef41888b6b026a09b212dc01f1716007c597829d017a2d1410e81ff016e05fc58b857d0322003c5ac838d16022dac07b834b014200ec10c862f1df907fe00f864502ff007c58b857d0322003c5ac8b2f071a0a74052817f017602f45a283af043a07fc2c786a3267e0b6c6458b890eb2214c46687ed1076067414b8299024a2daca87834b077a18ec31786e9063d07fe00f817f162e003c5ac859117161e6495d8c8b17121edc487878510a61be45b5826d11a60acc57a887d1702173c3408521021a3e84121842b099505fe00f8c75003e0a740528b170afa02f45a28b2f170e0a1410e83af127e003c5ac8595093a090c0bf87ef103223040ce826b253a362c09281e7009e1a0c34586bf099209b47dd8b6b03e60d2c407832507ba3ae20bfc0bd168a2c5c43d88cf0aba15cc042826d026a2dac1a58b81089a31940868185119611ba09ac191026a05fa0a9c6410de1007e47b81a905be096c506800f16262c3c14e80a5003e02f458883a30502087419c85b7185a2c94423879f102e09bc3418ed11df9007e12d800f16262c3c14e80a502a62c9c1778b110502087400f86831b2a30cc58a826d028a07fc77e42ef817a0a7216fc25b19562c6a12dc25b11ed0b3e5bc92fd16e1096e0d482cf02a6096c59342cf859e164448483890352003c134829d014a0ce405e8b1107460a0491788471092205c467929d18ae1a0c59282db8cd21e7c36e425b859e164448483890352003c134829d014a02ec22680bd16220a0410e801f0d060ce4619922f04da21242c58d15119e25342b9825b1db50b3e2c8890903522c8c0078269053a029405e8b111b2e06a41d1828b07120ce409788471096205c3e6929d0d7e280c3ab429d81ea23da0c4ccc5106e0622134c26916b10a360908197266d09b658f81a9170509a60d48b1284cb293c24b8a4683c70a343dc418986621c7c26f417f87520a642bc83310a0a1c7c16d82fb0a7a46da09bc331053227a2098c34b2a01031e28280c6822b1c6438f8b7a81df283c52840c78662299a034cbb717862dec37f83310e3e0992030c4ff0aa100a62a986ee801f003c01485631022068c5574029801e00a40309499053a31d2030c00f0ac60182014c029001e158c03082ad00fe1ac400785930ac614c42979499102231d459a8baf04d208746fb86d90e322384142868d2372334c00f406183522c72014c00f291a158c58e81a918e9003e00780b1031d003e0148061077a32bc0078b23142602c400785911212116c358845700c22c8c0148069164a200c04180ef0f7a0ef42e08d6b0c5a120c21f4069801e02c422b80611646125ca9181e300510186014800f01620ab422d807f00d216444848b1500c204542e38b25018e2c7208ac06100520ab422d807f099a045416786a323964554680867f0db90456030802908ae0d441cd8caf06de0cb2030c00f1646284c00780b1055a116c591802900fe133424b952306a201840c5818d022a055402e805508e1018600780b10b222424156845b0d6201fc22b8069162a2c8c58e80c7164a125ca9186fb00c200a2063c71f0dee09941998b1680c315cc1cd8761099a163c226837900c205fc16f85cd11a2031ca784061889a163c2b9839b030a045403084870e12221c177406188121a6a014c061068a003c05882ad08b601fc0348b270d6200a41d88df711c246e438c82430af213342c88b1d0a4a12bc2d484d7024a10540c4810d11b50186058845b001e2c5459386b10b2224246ca8b168053003c0588b27055a116c03f80690052018458e82ad08b61ac403f8df711c246e438c80b100d215e425784d707f65482030c34508ae0ab422d86b10762003c058807f0af21644484821d16461bec2ef868d092e007c4719523014a206c077826d011a232c0f3818500c20852034c4cd2a6d00a6156845b00fe15e400780b12a220f4c47091b911be2c9c58a872108ae104c3ad84cd0d62164448480c502ae1cd458e84af0b5204dc09880290ab60f6ca91402990f6204c0048fa31dd200a441e80690892117422f87d7287625f43e143d3801e02c4156845b00fe5444471881b11c246e446f88cf164e2c5439086b107621644484821d08ae2c8c37d868d1a1a0f4c24b826d014a2c94a9180ef0ae6020c58e865d0b52191c175854f162d116e9708457816223da1efc71b0ea902c605882ad111102c63a489ff001e02c41348b2481634c0400783df055a523403f845b08ae02c222dc4cd2a55115e1c994dd001e2c8c156948d0d620a1403f821d069e003c2bc81570d0e133439a80c50b222fdc38f90b51ea614946a58413215a01bc02487d524520ffc89e92630be2475483c43df801e)))) (q (q (ReplayFast.packedGroup 6 0x8dc00f856300c222e459e86fd071e4bf44698497093a20ac43e87cd16662cc41a982ef109e03dc5968b3711964b4c268423780c207a400f8397046e007c03088b90dfa27ac454423780c2007ca068b3e83d3003c5954133834e28ea077cb0f00c303bc58e81a700c22924077c2fd03d208ec077806102660acc11b81a70dfe14840078681003e365c89f87a70ab60d24132423780c208ec11b413381de0bf4290823b001e1a040f48061003e08dc09986ff25fa23348b48a390afa143489f87a70aee294a17ec23b00c22604007868103d20bf411b82b30dfe039c0758f5085fb158c00f800f026608dc51c87851cca294a0f4c1e9034e08ec007868103d201840078133071a064400f81b3046e1bfc97e88d310561f341a982fd062228f414283af047a4262188c3530e1e53a4a6682ef14810bf62c88e2a83d301840f4423b803e4f2c11d42b3801e04ca132c145031508ee03081b3094601840d98061047603bc2be801f072e0d4ca7488b3147a0994529821d050a53f473c88e1014a066c8dc8cf92236292a11dc061147103be286824301de01840d3849e81df08ec03080ef05650b861da82e081df007c0078a39147e294462b88cd1cca45a452980ef0766525c3fd8349076a292c38882e1828a0c8c1b393aa8567291424e8a4e8477090c00f806104761eb4982809f0566069ca898ac116350ace00f8e65001e007c51f87ad072e294c62f89eb2926290211dc061142606ca11bcb25034e29420d9cb23034e293a0bfc17f291e08ec54e417fa0ce08dc85841339626069c51f4061803e018427e80f501ee0d4c099413581ee03d4099c835031901860bf801f1cca04cc1c8801f02fe0ee4030835307a20d9c4a581350df2315c469882b0f9a0bbc42788408267007c0bf8e65003e01840998353109e06ca119c6fd175906ce5098bbe82ff007c099806129320d4c159817f028a0ed4a6e8d67030a0d9c08683230e2206cc11986f918ae233446991690f9a1fec3a78baf06222e62119cbc3175a2e5c3fd86fd11be238443d87cd098e10a43a741b3803e0d4c0bf83b500c20514a6e836706461c441c282b302660cb20bfc133003e0acc1708233071a0d4ca4c800f0d02018437c876d119a234c3f6916910561f3407b80f5014a01e41778b7116f653d44e48683024a359c0c28243021a00e40bf80a10856162c05e933f1ea206cc8e4825f1e7d0bbe198829905f90b8609982ee8567007c1a9813305660184007855b028a0ed4a6e82e106ce0c8c388894d164e2c44466857b1ab10cb60078b67063f2d7c5b480db279d0c46214817e85df003c5b3839116be2da44838b56856704cc4fd801e84672f0c5d689ed16f104ce00f93cb026506ce5aa8b4313da2d2a099c01f281a007c1cb81350266007c5e08bab0dfa27ac4a341338266018209ac061001e2d9424e808516b504ce24e873280c3007c09a8e6500c104465da8bad054e2de2030c00f003e04cc09a806102220c442be856508b20acc37c80f501ee029403c80a1007206cc5d38785175d06ce44988d310fa23343f688d7032206cc16f8233176e2dcc4e4834929590ace2b28bb5175a2f0c37e875b2262237c472887b107d044600f813502660184007856506222c940888e65056504460888c0a85670fa444988cd22d22c7c59384af292e0d7c15942df8eb21bdc41f4135826601840078135195606442be82ef092e0b7a177c49717550b7e2b28bbf036612bc5d941b3912623343ac939b03fd04ce00f93cb003e01840078133026a06cc24b8bb283670e5c24b8bab054e251a09ac49716c904ce65580608223303c69980c7119a2fbc8b493990f4e30446fb82e117b10186007801f026a0b7c188949900c22c745d68ba7018e1e145b883f1175d0186007801f026a0b7c1888061163e2ed462b88cd0fda45a40888b7306924e641da93ab0f4e0d9c5db94231c0d04464878bb700d31e9c8744061801e007c09a82df06221ae4a4c80c500c201a41a493990f4e04445e182ef1749044625785790dfa0ecc898871917be237c470811110f646e4260911b09ae04cc5444069854e52645bc87851cca01a2030c4af0dfa5264062801f0786055c007894d164a234c03080c7036621f43e68111162a1fdc2609399237a1e9c90a87e1164d0c46a4c8b6716262d7c5b08391279e1bdc67f88cd16d2220c3d384db27322d5a16fc13505be2eac5d692e101ee20a45a542df826a0b7c5d98bb501ee4b84041880316990b7e00f8135001e0b7c18882a7063e0d244fd832d177e2e84177c061021a0bba196d4dd069243a4a6686fd065a018408680f7030a020c465880316910cb6a6e834921d253343b083b50d022e8c5a98285089a1e642c780f7001604f411f81850f1e0a34862846b0d7642fa18fcb7916ee4b8407b882916850c4658f8b1d16362c9403080c7021a2c541a482ef81ee232c0c242df962615f4a4c8b6716ba2d7c5b08391279e1bdc46688d319fe1fb4441887d16d2136c50c8b57021a0d243318185098604940a0813d075e0674052853e826b007c9e582ef05be007c1cb94dd06222dc45d38331053204d49228b4b23be2eba188d40d0dfa0c445db89eb16e50c4637e857d095e0a9c5bb8b7b22621c6453e88e116da46e43e684d70e9e0fec71042ef85be007c1cb8b1d163615cc17794dd1629) (q (ReplayFast.packedGroup 6 0xbba058c0a703c5007e37384b6801f2a6415b4009801e06a40d78009153d003e0c98009031e007caa680b106b60be4188800e816302c40d18139164e007caa6890f162a37a41db81390b220d1c19040b182722ae454f83b30af6007c4878c57154e23348b4878912ba53d200fc567003e068caa680b1003e05c439181a302722c9c1d880ef0ece164462b86f90a0e145c46687d322d22434341844d1c1e047458e8681257e24ea00fc17115460c2caa682f915ee5194550821d153e007c2d582df0fa6064417c813915720ec43ac890f18ae2a9c46683b50fda45a441d94f5052e1a0c9df80a5068e381a00fc139157215ec2b3801e831f00240c7401fa816177a004c009003d07a626084610ed1069e3ac92fd0dfe51fa0c9c19323fa031400f4193834e064c09c81fb260a1eb407781e921d228920c9c193034f294400483e88327069c0fd844703260be4181800f072e4994195857300121d7c1ad94dd056a1f4c224c0bd0b161a7215ac449154e270454f4193834e064c004817106b60ad40d18b150346145c50189ea856b00249138193056a00240b8835b05f211245538a9f15461f740c881bf11be371c3fc44498346276a223d54d003f14cc00f41fb8b2207ec52141a7888e04e40d38b26888f111c09c8a52888f002409c8ded1571080e2269288840308841dd8971042208841dd89712352080c10082ed04a10ad617c8009156a2adc55888ef037e16344718aa1014a206c68641fb801255da09cc139056a23dc09cc13903f6198c17c435b86b62a920fdc447027239940fd860d2852007a0fdc13903f6007caa64305868e5334a6e41fb872a0ee454a86b511da19840fd4139a97e0c140ab817102720d6e0d18b1282730d6c09c83051cca11246ff81a30a2e0cec62b86f911a61f343ab86190c3e2c64202843e8893068c5914139860a0d6c09c81a316390d6e1ad8304888f055caa64305888e0c14aa682f9012a03dcaa6444793f20c1600f8e652a9a1fe41f4830501ee020c4018aa28803182c19243f1822a25da0ffc3eb03fd0fa61ad8ab687b708743df43d38e321c7c648432d87d6090a181c0950cea0e748cc42df86060b7c17c800903460cb42b380b185f200242c89577162602c40b8432d8b220d6c982957685bf0b7c18181a3065a141c593435b83462c92196c30305f2068c15a930516490c0e17c800906060ad4982848f06162a94058c0b106230254644430b82e22a92181c00905f2133415a830b260a1e9c1818ab686170c2c00482f9056a4c142478ab90f0a2a7a185c2b505f24c140048ab686070ab42c88681160e149c37c913e85f30c2c0f482df9cca0ad20f4c30b00120c0c3e982df001203bc17c81e9056a2adc55c8aad07661e141ad8aa50ff2376c0b8430b85be002418542f980120be416f830b81de16ac24b8aac85f3002418187d300120ad42eb83b5297e1eb407786ae85bf00240778a9e856b00240c7427f8ca6196a134c0190615031e351858f080218ec0ed86db0c52196a061c7cd1b5501fe5d281bf1785002600f807f05f203dc04a8009120a030c42c809101160cb41ee80c7162e2e0c5c482b516fe09fc13442b595d6007a13fcc5711a6235c43e82de818f06a400f8b1f164a0f6c28280c713622c54388895080130be400f80f70122022c19683dd25c2025407a80a500122c6c5a48ba5173a0ebca4b88e50fe6548c7dd935116dd002617c801f00fe03dc048808b065a0f7497083d304fe130c188800926a21d2415a40098aca007c5c58b8316b237dc00488df11ca188c43d8b8905bf0b7c5c0431196261d2458b427f803e01fc17c862f04fe36348e69551087d09fe00f807f05f203d405292e101ee0244045832d07ba15941e9827f0c5e16445c58b45170637f46fb868311be538443d831116d509fe5938b17279609fa1e9c01f07a606a41edcaeb16250f4e1f481a9164e2c7c1afc017163909fe500827e85f3007c03f82f910b2519477e430b86a2085468d42f98486007c03f946509222e9458d81a916fe4d441a990e916de53240048ba3121e2d7213fcb1726a22c5209bc0810c9101fe03f801f061616444fc88f880ff007c18594bf26a20d7c1e98b7717820eac38d8cc311c220cc3e683db00fe2d9414c8331026e0be409281e706a6150203fd4bf178201fc13f8baa87b752fc5e0935116ee330c47088330e360eac9ad948d06562d9414c82f903ce02f445e43d386be0f4c1ed8497003e0c2c0df94bf26a22d245b78ba529fa0a6438d8331026e238492281250f9a2e741a98d67171a28a469f89e50ea90f6e00f830b07a606fc9a8849707b50f762598d7687b707845ae43d3803e50a4185435f9646007c0df849716350c461a5831117010cb607b926303790c46632810d030a0a9407b430b8616548c1888497170d0c460d48b230616125ca91430ba8ca007a00bc501002d0c162d58b2285fb1e0c32a42ef8ad62862170c56b28bd06ce0d98bb8856715fc88d412f870e04ba155c51515f908ee05d9440846f15f43bd41e99a3e03ca0b8c2ad02e101fe156807e82670424155408181160202077c157145501a62c58a1680c30c2c182401f80c22cd4099823701de018400f800f16562cf497e88cd22d207a40348b3e83d30ecca4b94730ff62cdc596871106920b82099c0ef00c204cc03081e91676) (ReplayFast.packedGroup 6 0x5c03f8b6100360ce44b584cf0a462e9c5c893ef1766072410f401b80fe005c5b0833912d60e245db8bb5163e160c37c819100362d340638b73160208d411882c4818f0d2c07a864103ee03dc107803b1be1006e140827c802f01fc061801700120074235801b0012349419c940307122eec5908b750eb21be46628299046a14e4418401b80120074235801b00122eec59083a512d209e45dc401b801200740048d4900120ce45dd8ba900362d3a00bc0c3001211ac5de857f002e2ea2061c07f018e03f40a983390b1206244c494210d02044458c894d06fe030a088c3a512d2087c0888bad10961f340d3418980fe031c07e86b9045e068c58d8b1d0c9e14040c4852309262c620d1c0fd284201fc06380fd02a60e9410f884b0f9a25a434081a3034e04420d1c9691759062644f867d0d020dfc89b41538b120a2c5af850102a62624a108b5b16ce187c32686f71d2e12ec46988d516ae1f343e783bd1101054e35c822f16ba193c0a9852308b5054e5af889f16ce19f4340906c81fb01fc06380fd051630cc19c8b27074a087c42587cd175e140437e8757034618645cc8523088503f6063807f05160e245b48b13074e525c8b988e111c60ccc8dc881b16ae2d7c15981250336343412d8b40818f01fc07e80c702a60624a108bbe831316243d29463262a4a8c4d184fd0ac2470c5928bad172e0a7443c882f198a25245bc4153818e0ce4117818916460e9410d84fd0a4611c45d58b95095e274c0ff802902a62e8210dc0c70df21d9c19c847117561a04280834b21bd062619c897b0f4a518c98a84fd0ac2214c4d888d90e221c7c4288695185a2d0a07ec07f018e03f40c4821b164e15fc1af421b84364fbc5e1421b8b0230cc00b828125c22d2a07ec07f01fa031a0c4c3e9178103f607e8b270b5e2c7207ec389074a03f40c492e116a9062619c828113a62eba07ec581074a1be419c871919fe538c2b0821a818f031c2c480fd16ce4a8c5b240fd8eb20e245b28b1312f64c54a6a81910b022d042b08b5d16be273422f80fc818f031c5b393ef16c9031e1c48b6916261c6418f407f8312031c23783cb00fe2ed45db8b37163e0e9413e828723062d3213ec33913a62e9a0c4c00900fe06245dd8189018e11bc03f8b3d164a1a045d68111034e231c428812f07c22d4a0d3c6fd0a020ce40d18b8f0eae2e5c38886190a460d2c13e4189818e1ae403f81890f7a002459c8ba9062212ec1438b7507c22d3a0c4c1a708de031c03f8188854f2cd425d8b2c831306244a68b0f163a236425d8851162a04bc1f08b1083131624153818904850d7669088c0854f16041d286f90672148c2ce856110a616dc46688d30fda1f3407a80a5033a1b2c26941898df20ce4284861f03121d5c46088c7119e214497e930f059e04bc5cd81531695030e46985090185069e1e58b3f018e11bc59383a506722ebc15389d3050e2d52063c3cb018e00245d88bb706ba2eca063c00900fe031c5dd80c7079601fc5df835d1785031e23783cb00fe00240d38bb916722ef40048b210012519469a8853119a20bc6628b75077a0f8c0638711172614244d84471975612ec5bb41a788e22cfc59d8b0f166a53540c885810ad612bc28081a7166511c62388b2706ba2c8a238c33908e20d745d584bb13322ddc38883bd069603d407b823f012204da238c58103222ebca32856b095e14040d38ba488df01fc5b38b6100122d8c5958b1307161d645af86f70ad64f3c18188d311ae111443e846f107e2d72237c56f0b910f2e03f83cb08d600245d883a7292e237c4678009167200245dd885328ca34d2235c00916c50f2e03f83cb16c21e0c38c8b6716260e2c18f43cb80fe0f2c2358339070e1a0458f8ba7176a1bdc2b589150eda2dcc46987cd08de13f42918757172218641a58cfc88d75194235446f81ee0a948bc446b874e525c46f88cf0afe005c4a68bad1736111e2b6878487d315fc00b8baa80ff111c1f4807f001200742b88b65037e271422ecb5d08b7124c5ad407f88b611745e08bb700fe2d54153cb27175e0a9c1f08b7a80ff002400e85710ece04bc42489c5242621ec27e8baf00fe2e642b4829c88bb0024a10801c88b7002400e857108ba116c4e28b9088b711745d992e10c3e11ac22d868d169911ae30f833918162f6c3e3944f025d116e19c94f511c21f3422d445d80120ce41d3801d0ae21c642bf9497002e23843e68bab09be2714121445b8f8e2e9a1f4c3e91655115e00484cf00390fa61e58009003a508459f43cb8796160c1f48b3487972f3c2bf83ca888f00249f7801c87d3005c59b43cb979e005c5e6437f86fe2f9437b8be886ff1be46b6435b9ea203347e2427d9afa22548728745228d0276121827d013a10dc215910281130024340808881cb0024656833918e1015e8e4805723a9034e07280d31df50c8606a80e701d63bd2170cc4f187a310c1708c548623002469c41ff8ad607fa185c6ed0d421cc2181c58103221d642b589cc846b0e3c1e589d50a6a08d213cc6a5077e07dc1a589352a3a09e4395886b06fd0be60fb9252856b140415a830e85bf140415ad23705dd07ee0048cb483c7002463d41af986a19343258c2e8353170c25b406d882601b20d1c5091b55064e38c8614831f00248fa41718c9a192c6144139895e14042a440ef8a02))) (q (ReplayFast.packedGroup 6 0x20400e80f701ea024405d8023001a0f7425689cb083612dc1a987bd041a008220dc4b3030615d420d44b7896650646ad836704a112b607b8091010203d405d802307ba02f4a32801d1a56092c1a591d5240e084a255c3671c1512a61c5942a894b15ac10d44a3885628ba004c0092621127e0048e26803b002400e40f3801203ca24ec0090d09126600493f6892f00249b544918012500a247c0091cd911ce0048c9e88df0024252445f80122a6a22dc00919b9111e0048bba8833002454743e98012146a1f1c00909590f8600484aa879700245ba43898012318a1afc00919490d6e0048ca6866f0024606432180122c2218fc00919390bb60048ce285cb00245d842cf80122c82165c00917e10b160048be6853b002463f41b5801206d2144c00915650a1e0048a6884b7002459c422380122e1210fc009173d086e0048ba883d300245264115801212a206fc0091771015e004875916ea086c43e805716e604545b581e90f4a2c540c885810b462dc445094d509fa15ac18784af01be2dba0f4c11516d6015c5b98b7b0b5e2dc208ac00900ae2dd43d88e6519a2002439a8b73022a3ba45bd857f0eb2086c43e8b7509fa4a94a6b856116de2dc445084af03d2037e57688cc80af00245ba805701be505c5b540df8012015c5ba93150012015c06f8b6d04361f345ba8b7b043e13f428f88a1154e0cf412d8756843f002402b921316e9037e00489ab16e9015e0048b750a8a151c2b088a104462dac6eb88cd22d2015c5b6851d080a4aa47098a550e221a0c3538b7b17c21e1a02bc00904462dac5ba88a116e215bc5b78547099a086c3e6887d0a1e312406f8b7b0f4a25ec35191cb0e52015c707871109e613a43a78753207e421c30e82e481bf00245ba88a116e215bc5b7850f01be087a111c00916ea22845b8856f16de086c43e8cd10a3a147c5b68aa7189205b4111421f80122dd410d87cd0eae1d3c195833d0e222a9c28f82870a8a4aa410f8b6c850f0024a178b7484fb147c941425b96e2037c5b7800916ea15bc2d78b73162a0684a178aa681bf18645b8830f11aa21b446691690ad6143c45083a7043621f41f584c10a6e1e2ca4a86830e86275436d86470ee2020c06f80f71481088e0048b7504361f343d88e6516f62dc4450850f0ad61d5c30c86df0dc21a0c3238769119a45a4a7a8b14843f002410d887d16ea50bc28f856f031a2dbc0868c488437234c10d8b790446087c5b542238012086c5bc88d316ea088c5bd87a9090a535c596889316dd088e10d822316ee2c5446988e129fa2d0c1db9165059e2d5a111c00916ea2c542c3821b16f2234c47087b11cca16845bd8561114253d42fa8768843f0c3c5b8421b80122dd4a628b6b0ae2484c10d851f154e068458a421b8012086ca618b7484372c540048b750f422dec3d78b6b16e615fc08a949511c61f3c47087cd23721eac5bb84fd0ae206940d08a41154e030c291839b16da2dc430f84df14fa12bc1e486f309ae1e041fd864709261b344c68b6e8403017421f41d5843e094a035c20126c6284410d8395044246344c9806b0c0a35940d9825303aa083431881f706ce4a5c35580f704b602fc320822284b7277c0a2957680d708049b18a1104360e54110918d04b603dca86806b0bfa088c28e844284471a0c4c086b50445096e10093631422086c1ca899309061ad43da8418849f2e1c11ac1a1164508c608e8293202108a608e8af50a51088e00480f3044608a453a81a114b108a611481a1066e299452f8a630a161be438c8930845329745438a85088e2a02111c00901e606ac0cf91ff17fe2f8c5fc8c01261e468c4484201932602f49b18201072a0e6412481f70426083c508822306960cac30c800901e608a40d58a508453002411880f30df208a411a81ab149d08d600480f30c9606ac5234231947e2d7424d8b648453002407983850ed6234c3e6875709fa146428589810d6a367c3da85a31725088e5c38b7f0936290a108cb8903422c92100c99300f24d8c11083bb044608041288a730076084404d85ef1be108063238667000a0802111d363132607dc11080bd00224ccc938886503aa087e9a785e30425086e11093932331081e28e8c7283ff53bc86a41c988fa1e720d9c5e3269d069e1a2818a83471d8c3b280f08313074c1cc918d044608a2047c08f0361050e1cc835126160b2c49e862505460bb2047c353239a43a41dc836f06e2023c0e98aab22c2361c3d941218012329c1988c82822300245de408fa6a247341dc9429022243a43d98121031203140d98353011e4ccc0a98521151a0632047d1cd06e250a49a88353072a4a540479193028627d40c594fb0a42350a0c4c0c5036603f4144818f0e6a039c7a94121a39a0ee408880c5036650a407e828906e24d441ca824f03aa04840c787351f6603647a9412186a63e9406281b3283604843a881538942090a088c0e126a250a41a994c902220624985814302a60314945800926d6034e069835a831347341b8942921d20d4c1ca80c50daa4f0c12881d502864a2c190414386a6004c0a18a0a82a70d4ca64868082230024062898101fa2dd45908c9516c503f60048b4e818f11ec964407f805a1754103401b80122e1400bc009002e2ec400b807f003650845b08bb5163e0e944b4827d17660a044bd8b4c8037) (q (ReplayFast.packedGroup 6 0x2cac17088e10f9a0b2a170c58302462a842ef87fb292e2ca4388871b166e1d7459642cb85962cc4077825b01860a9c59f812315420b8428f8b370e320f1426f42e181de096c2679518859703bc1c38b2b04b60f0c06182a7167e0d5c35c81231542148c4ef8b37292e238459a91b90566136c09281a716590a9e12d87a90f42546459740ef82462a8412d80c3054e2cfc2c487a90f422cbc59e82cb1662148c4c4859d16662cd466588d311b221f442880ef0f2e2ca2077c0c304b61e8459e87a9165e048c55089870c3604bc596832b1656254c0c68b37021a03ba165c0c304b61e8459e87a9165e048c550861f166a143c18786f70ad62334469888310fa1f343a787570e220cac19c833316562cb44a983bd166e4ff42c084af024a130420a84d8854f0a9c59982cb07662cc418886b902462a8459a856907d60b8459b949714fa236c47086f30dfa1bdc08691b916562cf426d839b19322cb2170c25b02462a8428f82e085970a9c59985830f061ae40918aa104b6030c2918b3506be277c3d78b3d24f24b8459442a782462a8412d856f285e0a9c1658b310a462cd41afc0c307662cdca4b88e12372237c46781231542096c26d93cf05662cb459e81250f5e062c5978345002d0b2e1d9825b0ade048c550942f166e525c47091b90e32160c28480bd166a0d7c92342a781860ecc12d856f02462a84a178b37292e23843e691b911be233c38c87830d720a9c2c39291259622eca28898926ee113427e8b31019e2cd44d3861f09be136c9e786fd0de63b041958b2d167a2cac2af92f712810a9e1d9825b0ade048c550942f166e525c47091b90e32160c15380a505962cc42848901166a0d7e1fd931c85970ecca4b88e50fe63eec5968583033a04940918aa104b6148c8bc42a79226096a061c2cb165e048c550825b054e0d7c59b80c306c7069451d42a7854e0d7e12d81231542147c2d1825a854f0b2c59781231542096c59b835f14762cd41ba8b2d054e136c59e91b9284223841b1437584b6268c598834501ea0dd41e48f63084210dc86d892d21cd0dd67aa8421086e42bc49690ba86bf0b2c1adc1a5165d0b2e09190e91541048e0d08b2f053a0d6c59f812316762cc412d87a90b124ae4165412383422cbc12d835b167e1ea42d181a1165e096c1ad8b3f02462cf44f9871109fa147459b8b350b0204a46f58885110621ec45f82ef02da52aa1adc25b06b60d7c28e8b37166a0dce094913106d74234159435f84b60d6c0d08b2f053a160c1d985a30f5e2cf41af8b370252142c89888e111ca46e43f984dd033a0fec052918486bf096c59d85851356514459a856116661bdc3258769119a45a46d4435b83422cbc14e8b3b07662cc430f835f167a0d6c59b8a7d198e1be419a8b2b27ce2cb21afc1a1165e531412d435b84b62cd40d08b2f053a2cec59880cf0b06509c37b856b165a0d7c599856f06b6191c3b488cd22d2177c0cf8b29089228ea1afc56b0dee192c1f5876911a64f9c43e894f16550d6e11b825a8623161c12d42e196762cc412d94510597124c599429d84b60a7455082cb27de2cf2165cb3504b61ec44d18b310a1e399459f82cb069e4b02165cb350dee15ac3b3825b16561a043c2913f0a3e2cda14ec25b0f62055c1658b3d053a399459f429d8b060a72165c85704b50a7659a8aa10ece1bdca13829c858b16143d892b8853b2cb43c88b2b023a1a04a734287967a192c5994269a4f61fea09dc44d0b0e491c09d848c84ab16c477542378ade52e20ffcb330c9a2e8a0fdc2551796193460441f9983e301a0efcb3b1ba22e8205fc81d10c21064143864f08bd02e60cb80b903be02fa0f0c12902562fca0efc00702b502e60ef819706d637c405c802f29ba00e43bf8e8f243a03ca0adc02f02b60df41b580050c8e09442d641df86d653a20e1c4430139063e7f4816b1e9906267a981612049050e0fc80e582ea05b4787408b8312074c0a19447011651ac43140898f6e0c4202bc399070625b40ef80910955006e02b808901ca006a090c0f524c609a409b40e5a4c6063a044c081038617146b3858b00ae519400e81850aea022407a80f7017602440de8215001a12cc24b868101ca1ce43db828d00d2114c218889881cb3e8421d911e8113070c2e28d6728ca015c00e87bd0242125c34083110112447c1e480e511f60fac0fd4121838617140c28081042a113c6a781e080af04842e281c3030a0074a3280810242070c2ba839507a2359c1dc83d90f66162c1ba837324ca4d4408680f501ee02ec04881bd042a0a3425984970d0211ec23e8069250a11ac02b833120fe07fc84c82e104be43b202bc01d00ae0d7a090c39503860f441dc801d26a25194090835f05960d6c2398d350f0a498c1c4818f84d22052090c0c503860f0c1ca83d107724d440c78735003a0f643d986b908360cc407a80a501762054090826905890486198823704d2048414e8ad522d9106e117909b052a208c43a83e121ae10ac7b041c386a2070c1a9801a88171b2436186cb22850f7610686da838717142c59465003a03dc07a83dd012202f405d8815001a12cc205818328322bd42ba837b1b5e01a4229847d250a070c36d820d096d070e333824b0386084a205c0f501760f7440a84b3001a519400e818708aa106c2058726895b033c60143dda8ca) (ReplayFast.packedGroup 6 0x15e26c8773003a1e8411481bf0496103c1ba80f30c8e001412394c50102113c1ce875f00ae028c08084090046040c96380f4820303cc00285870362498c30c8023023a55840808d2705ba157c1cf832b088a0e1c1dc83c503222e045c18b8b0b023892051c24300c3124c1c34057803a1dcc3d08647000a19c4a628081089e0e743af811d0146046cab091870542015c16e80f5017a01a403083c08453007422792a5049602041ce877304520b8ca8f8983026e0a8a114c75f089e00743d087730496103c1ba8647000a091c32f94c5073a123c07a9213045226ac18d848b137908a612185290452031c1aa892f066d123e09b80f48917101c26a81b086eb19c400e94c5010206fca26844f073a2714a17849f2986508493182430ee6008ca8f801706ea124c633437584862e045c18b1706ea2e2a207c01d298a5134227848f0646484a151c773073a0b8c15189bd081e1844245448f837e0074a2694c5091d0c6e15485ef275a0c6c39a44d9a986007224fc9c52426060c262448f849e03ca0d6c01d03591086227857103590f567fa816b1ebd0dae37b86f918f9064e0c98a4a869f19940e081a327a90aae155852d0d02047424b800920010cdea778f570842434212ccae5145906c621f836b048506b603881b103d21d9cabc825b069e141c459821d022209640d6868d1302127c39a857f101602946fc425983d255e41a788b30222096c283821d050606c41da83d51302037c6fb87190afe1a34470880b09b246e405381e7066e270c09282b2836307a412c81b101fa55e44598111091e4f9c250c25b0ece0f2c0d6868d1b62238c40d82770942126c052824319f2087a0d8c34f0361096612c9579069e141eaad80fc89bf0eb426f450583a6520227fc96f0df2230a26fc3350e36172ca7188c10a5e3972221ca3f010e2d721ddc02701e50026144800908d502761dd820b263e0272220c1a114710276105809c87db0fb490f43bb84160eec22188048777082c220824304160fb217cc3bb05f1096e062825b00e2023e00d808f03d10f561cb83d489b70874142882489b30ec42f5878c89a31eac44d447388e62d9202bc00d00ad06b606f84d109b2111c26d80f3260a06b226ec3cb0e36044226dc4d909b60d4c0d844db888e136406f94c90361136622384d101be136400e93cb1449136600e8a5689a7007403844d182ae01c4265c01d088d13267f386c51fd1123624680f287db0fb4a4e427d80021aec13e44c58432521410744c38df208ca25ccfd302c23c4a259c1611e1d12ae2a69058891b04740bc44738df21bf467240b3834602ca238c52302690da61a383b707a20da44d4445f8da61eca22ad0b70d7642e2227c5710039112e97e821a81bb15bc22687c0806300c4231842b01ba545221bc16b02c23f5221acf1502b23ca2091cb8117162dac0918b88886718946ba44318f8a4a92217c29314f24042216c9110795106e3328ceb0381021e04380c2883319bc49944158686511a206c39f085a2f821f6c3ed086610747bb43ed886e10d48904387870e2c6a1b5c36b085220221f5c40d081214a21e3c7eb24390b1e5c18b45058e2e2a1e2cbfb198e30021dcc1a1163e331c5934389963603cc1c3c1a116fd0df60148cde86eb1bf453e436b86d610ac20a8f7686d73da421090f686c7151c9bd435f802e288a1adc54726dd0c8e28f830f970e00a45d94303860606845c3819f149e0c3c9f38b77024e1ebc3d48bab177e2f04188c51302450c3e00e8dbe86070684a488b86846b0d1c1914029805208d455a40299646055c01442fd8a460a1a077c36b292d01de28084af12c900a606f80290ae2484c27e802901be16041d2942100ee2d9455a8bab1782148c2578719292e2e5446f88e110f646e426d82b309ae2ddc09283fb068a161c0778ba10e120f1c0c240ef895e15a41f588db0982043434b4077899a0f0c1568017156900a65df80df156a0bf4195833316ee2eac1e184cd002e02d45a88967071616041d284af0a0215ac37b830f0b5e0c0c46688d317821fb443e82ef09820434a23818d030a03bc0148523024a08745ca8943033a13141f583ed0e2a1c7403b863508950bf61e184cd002e16041d28471068a0a7c5d5830f0b5e26644668bc10e221fb41de8323024a5092170cb65021e2eaa165c57113710a9e1538cd51e910a9e406842f0846427a14ec2fd07a632f2143c5a3135e167213ec6c9218d048e19a812284cb1bdc2b593d682471c6c1d686f70b96358439288be81872c3c12d80c301de28ec0918b3f0f520d6a091c0c302462a8412d8b35053a2cec1538b2f0f5e2cf437b856b04ca2cb4a3988df11c2233c8dc876909b60a1c13e8b3684cb2cd4061825b054e2cbc3d78b3d0ad6048c550834905962cac3c28b370a3e0992165c2a727ce2cba153c0ef06c50a760778a3b053a0d6a077cb3504b6030c0778b3b0f562cf43d28b3f053a2cbc0918aa1122a0c3c2d78b2d119a2cdc0a291690a3e50bc3fd8711143903be0918aa104b6030c0778357054e2cfc2c182cb165e1ebc59e838f165652341a78b290bbe23848dc82e1166e2cd42fb82b3021a52b2170c0c304b60b2c59787af167a03bc1538b3f0b06048c550838f1656523459485df11be233c2c2851f28a22ccc325856d1b821da2165c0c301de0a9c59f8357070e))))) (q (q (q (ReplayFast.packedGroup 6 0x1be03785150fb1057e18d83fc819712f40af83e8808310d4020804320ae133406583211e560c9c828874b20ba4dd444f8b7c8643032c021905720be1d1439e905120c24174909877506a21a02065c04320ae142c94180f28083010c82b850b0a020c84795804320ae142c21b80cb20aa414c016804120be1d148289061013a413c07380470d8207a43ec801d01ea21cc241848107c21ae423b4041808610d479584cd00820c9c0c544358086415c26690590e821d1c3a6905f20ba414499d8212864f414c0209013008a032c82a860902ae010c82b834b061a478482e40418196415498c832701964154829802d2632055c021905702fa010407386c10fae46f4453905d23de083a065c04320ae032c211404181fe0104023904f063a0552193c0cb20aa414c016860902ae010c82b818d01ce47b4105905d209e229c023885f0fbe1b02121c04901ce090c91e806e8637490c1f042018dca0804416431981ce07a2065d053005a01240ab80cb10be1f7c0364201835a1c2a065c04320ae229c82e802d0092055c03687d524520c6482f906107fa090c2fd84cd270d010e06581b11e560c6c0659059008610d4227851d0a46120c8298fc30b761164079816b02c23f5c80982012525010e795844f019641641938fc301a2414c01683e110ee1f7c02143279e561484227831b0a3a148c0659059064e413c2889055275e14648299013005a146c22c899e864f3cac02380cb20b217e422790530baa00b420988a5064e145a290c0cb04310c6e829851120aa3cac01680cb20b20c6c45188a5237a0c9c90a84590a42055c41345219e56146c80984eb0a4d146e0b080f28a3317cc241905a86370c6c28890550196416482985d5089e120c2a6905b0be6104a18dcf2b1f86034418d451181960fec0d8444f819641640768f2a81973cac2889055009205cc829802d089e148c06585a70c06413c10590510a320fd442f87df02ea01b228cc45902ea03ca28bc0e71aa1032e288905502e6414c016804901ce032c6a8444f81ce4184288905502e6414c01680491aa21cbc0f487d520b60074914844f20be17fc1fe451590e60ffa0fad17503e9144621c8f2b0876414a287c01d0f7a4182286cb1b034a291a26dd49711be233c28393ce871b0a641c684da82cb059481e81611f1505960bb81651e4d1426732811085bf0b7c9e745078722030a282cb81065a2e246d6856b09fa13342578529098221e443e916911a614245c58505170215ac6d684af098221e48b4887d11a614245c582230f4a141c3258b868a13525c1ab876c8a0b088c28284fd0a3e2e045c1832d0ad212bc2848b890a0e191c3258b87254a1a8c3e2879b26ad1426a1082228a0f2e046d68e1b098114162d182228957147c00b44a397022c740d28a48893f127c5108b1c893f288452481a517011256523832d14c1124e24981a51b5a2e22249ca490dee2942247ca2306fe069453c446fa226102c8994413882618821ffc41308dd0fa620983e887c7104c1f143e188260f821f9c41307e50fd620983f480df104c03743fd88260ffa121c41307f9018e031824287df0fbc121448b892a090a22fc519048510de28482428847108c121441f883e090a20ec41d0485105e20b824283f714040fd41bf837e06ca21ad06909550e9e21b8434817f191c05f4077874e01da045c34b011511563698dbc84ff114413f4453869a1412227c78f08bd106e2c5841a885310a49ce444183561102222c02d094503be1d380ee802f0f0c00b442b82ae063a0d9c6cf0365109e2108706881f512c00e42cb859606b211ec4212ac9071e1c8823c836f06dc0e341a383462652206c7a50bd90a9e15382428817109c12144098a22090a1e2cb65139e30aa1dcc0e71ded005600a91be85fb1ae4abc82fd04861ed4a6b8493148d0bf652e95790b0e110451386b905f90e7e02a94a486fb07a48b185a486eb08841ca83b707050bbe81b824308563c9a032c065048507ee2fb82ef0dee15ac1ab887d286907e60fd81f8866f2b6437a431b81ea07a2151c40b05461152163cf4b0d7e3d3a151c6bf0d8a42f20bcc7e902f10a860d884830dbd091e3048229818e10420dfc605260e0e744de86e70ef9063e9398441148504de30b860b0361040619b824281cb0614079892f11fd02be00e87af07b1015e02b809101ed007e96380c7003d01a606394ec80530a74014898e80c30df465b405781ee0074a26844f073a015c49291bf0f4201a407a80bd00c227144d580af036235fc072860525961adc38581d31a5903960d88619037e03cc00e94c5289a093c00e844f073a46fc3d089250de6531408d86c901ca040208dc18f0d763d3c0b58fea815f06fc227801d138a03cc4d59213298a513421c8483061e102c057818e80c306fc08d806101e50486063852880c3090c00e94c5037e51340304101803a0404163411b803a113c07a80bb073a015c492944d285e0484a7d841100ea06c2040c24300c30184127406981ea0074227839d00ae2494040944d0ebe02ec09b800d02064b1c0d88069138a0854535406980d20074227839d00ae249405d800d0ebe04dc08192c70362161c2af845324260474294870109a9040620683b880d303d4227801d285e015c2c3875f017604dc3f4800d0206300c963806908a604740d886070e0d) (q (ReplayFast.packedGroup 6 0x88c03882e50976086a038c0750012088c19982cf00e2037c1d084fd043612944ee891504ca0a04088871113ae03f203ac00904460ccc03a81e9011e029c1a880f701ea11ac049807913ea061c08684a52915029e0048223059e087c4d2835108d5023e03a813503d101d60628073801255e2038c00904460ccc326800904460a2c1d084a50951002603980a70012029c2358075297e01c407e808f018602a41a981b48153399403a40a7a60201d603983cb00e203f41d481110eb601d4198833508d60a240d6808f088e030c2838491059e08742c1947311be23943df87f3014e0ba40f49423139101d61678073079601d414c846b035a111c1ac81110b0645b446f88cf279e086a053c8e50fe6238c40d83610752029c12d828305e2067203ac11100e60f2c03880fd075201d42239245003a0b9425081e880eb04442c181910eb601cc1e5807101fa0ea426e916d11be238441982fb03c60a2404780c30a0e0f6a038c07101620442038c07307960b3c1d58a5b08d60a6403880ab0152234c3e6882b119a20bc19886f9198a0b0416182e5038a2234a8b8075051205bc0f1875705ee18640f3821280eb01c405580a911a620ac03983cb14b611ac14c82c3021a0b040e2849111b21d6416783ab1086023c0618a7106a642643a88075043102c603983cb00e202a464682ce815701c41db807307960d5c1ac8385071e141c1e8846b011e0cac14482cf06fa078c8c1826880e3111c00e839729d201c2054c0ab01864d6c195808f051201cc1e580a910b2044426e83ad059e078ca39858311c2239441987f303e206740f38926815302ac0618c970ece1ecc047918300e101ce1678073125600740f484990f4604442c180df072e096c96e80b101f901ce05480fd06d2036c03982ce81530ed41a380a92342030a054c347088e02a41da81b522ca11aa0dac0df050a111c326822f059e0ebc24882ad038e42544c5870d1889036e22380a901be0b3c24882e707860a2404783490186193406d80c506d24fb407e846b075e0a1410e81c7055e3d0c40c80f5036a02943fa929d04d645d43458e5281b7111c05481e90932036c07e83050939036e1da837d08d607a404780c3043a0b3c05383af01d602a406f864d069212441da81c7055e237c3f78819118253f413b81110d06163c6ab879d05ca1c4437c85810ea6067427e8cce81573a5c10d40a9876a0b3c055836901fa35a406193e7015211ac10f834729ba0f641b387a70222112c46687ed22d237dca7a8e071d560b92055c1e9015608bc12d40ab8a12030c0f482cf015603f414180a7036d02ae16783b506fa030c06d8767089a1a9c05582e51c260aac0a282f881b7087c44980db119a1a9c8b4890b0ff506de06180fd043a399408882cf0766160c248875b076a141c10d93cf119a1fb48b48817107606743fd826b052e378206dc0fd115602a40f440ab9cca044416783b506d20df4495846b088e12943c240a9859e3994088801d088e224c06d93e708d60ed4167849101fa399408883b1043a007422386510ada08bc28387590e26224c38b88cd0b7e1fb48b4883b0d1e0a5c14d83471c0e02ac0548261036e342a176c51309bd078e1e58127059d0026269828908d6002419b849705da0c7c0f184a5066a517219bc42d088d0c9e08e9000840b081414440198032002c4b9420581e60814a6b42db80b2091a102c7a915720c9c07a80f30f522ae419380f7012a2a7c1d985830f622ad43d780a5017a2ac419b82050c9a19ac5714205956e160c10282db15450cde56d84db15ad0c9e54f80f3250613f43d78ab71302382489888df119e0c9c9238901014a1a0ca708aa7076a2abc9e7916515ed0c9e89888e1237215fc1fd84d7095e2aba190d4dd029d0c6e2b780f501ee01543bf8587089a065c9cb4319a53634a218acad9066e2b7a186c0e90d9211120afc5fb0d86057a185cb81065a2dfa165c409065a3d9a13cc039250649c2134c11109ba09a2036c27900d903c6078842483ef11540fb904484872e1c0d28b2284033dc4a948f7e83e754a47be41ed83da0b2a0bbcd01234d04c610b80f1900a06c2065c50d16fd01b617c813106161f8a022c71f0e3232a2021c47508163d12020c0451e56010c82b8177008101167958043008e413c022809d20a101167958047209e012482a8617008a404c02190570e961d1482e91fb20bd0106829804108b201b4021905701e2417c39e905d0e8a4144795802d0196031400e86c10fb221cc1f186b90d020d3428740cb80da07a40738f2a808301b479580f306323cac82981f3202600b4036804320ae03c482f873d20ba1d148288041018a007436087db1116032ca0f8fd680db010c82b80f120be1cf482e874520a2080482a905300da03cc0f9824305aa133c34042438086061a0f9cf2b005a010c82b80f120be1d14828804102fa3f5c25e80e707d247dc360406d9e560c6c82c9053005a010c82b80f120be1d148288459041601b482787d70faa18048de917507e603240f984bd20260b9c7eb817d01fe081c74d420180860fec21e40f19e5603c482a8041048503c618d90590c0e0104795804320ae271c6e99053005a0c34036905d0fb61794372888b01e20fa425e8b7d04021c2c7eb889f0ae20e6c16a937525aa13c4107864306290c6e02186190385) (ReplayFast.packedGroup 6 0x5a488041e99f02105c7b941c7838e3dbc20b8f7c83bf02b489441c7884605a487e41afa212449c0568f8881bf139c29540a38c960842029d263235d007623981508013178c315862d019e002406f801d1742122c52780530816118421d804b04363e147cf859901ea498c1234053801218ac31685e70bc61794051815100a62ad410d81df038e05cc831909f035e43420efc35116ca077c7968f65057e107478381831ecd077e23a817320c643d415f81831ff1014e31685e3001218ac00e8ba10916293c05180cf0bce16d40ef820b043606dc07a80f700a605cc0b581611ff21fa4816405382ae2e8424580df1a223cb47b28f451e6e08e420e8053262e3d9c7b685990b2e11f42af8f65083a3d9c02986030a52493c26684e31e36100c1008869101e03220efc62d0bca178c004862b014605442f3821b038e05cc0ba90d0838f3cb47a28f57035f0f2411c82bb078a219c5b240a3801218ac316801d1742122c52780df0bc617940d78475038e2ad407a80b7125a147c0519108838f18b431585e50bc6002400e8ba1035e11d40e391092562058481a41c78c5a18ac004801d1742122c52780f502ae18b431585e50bc6179c004801d174206bc23a848b149e037c05e8483125a071c0b8804320ca077c11c825d242650b484180711af1071e31680090c5600745d0848b149e03dc958862b0012037c316892d003a2e842458a4f0176033c0e380c70ae216642399491049d071e6dd8039243906be2458a4f01be033c6888f6f1ed63dcc2328ef101ea01e449680a3156a117c7b38599018d028e06f942f0a3e15c40e38472803b18ac004822301bd002600d85e3046e18b44d0800911f600240f4862d0bc6007405180f301ea086c241892d0a3e05c402186c31f31007600481e9003a18b44d085e30bca193436480c316fe0e24a7c84ab008500260f4801d0c5a268406785e70bc6179431581f70012087c11986c90d7606bc51086f7219a42cc71f90a7218a1664a948479215508ce1198867047e147c09a423f81e6047447490091a2e2a42119c34d068e0d4c07b80f5023a03cc03c80b5255e028210fc1e90c5a26842f385e30c5616cc2d8868925c212148b291cd0d6e0474079811b11d21b24361900683ef18b44d0821f03d218b44d085e30c5616c42da82330e6207dc48d823f04fa4b8422a423f974a1c645ce41f7846643a41a98c6d01ea20140fb821c84671ea4874891a83d318b40f489a102a6291a0f4c62d02a607a4111c5e3046d007631689a102a6178c2f28223003a07a416882371525007631689a1046608fc00e845a847f088c2f282d1046618b44d08ba28467088c2f182370011088e31681530446132c0f442238c5a26840a985e3044608dc52342238bc608dc31689a1044608cc5c4805718520a149708c4c84670a2c06180571745088e2f182370c5a26842f28223271a2e8a111c5e3046e18b44d08b7f24c6178c11b862d1342179431582230f6a30240d080f319ae03d402180a5016e147c66c91af06ee08740a88c9b0f261e3c37e834b047e31e40f580228447178c11b89a10bca15c411e921309560e2210ec21b0d921aec852843b1e9d086e10d952902e63daa10dd0f908763de20ffc483036107ce5c181a1163d07c61c3864f0185078e21d903083bf3e1c21d9106838f52bc1a89455042906de0db8089aa5202220dbcf81087644020dac51f04d906b621d8f8e834f441c87d84231ed906761a88016832b08cc5b3419183223de47c284171ed506460c89105084643e20c8c169015a448a0b8c43b08ea441200ac5bd0b62129c00a416f80b202dc23d8215051905460a890fd02e63dba0a8c43b03e5044637b82ec808b01144c740fd99ee054405040db83be030c32781fe81632e240b880b1185502d605a816b02b23c8a05ac4b31fa102c6326826f174102ae0878b1280e301c408e80f308ea05ac21d8ffa80e701cc886843b1f1901ce20584751ee501c600d856f00e203cc039844100e601c49f3808fa4e6290a039c01b27ce15bc03880f300ea16640398387011e0cb4053cb1d03422e02047d101011305cc7b94073803615bc03a84fd27ce01c40798421053e158427484eb06860c949fe805f06ca0dc407b80f5240a01e4011953f15ea223c0e9810d0de609443238211070e1da4469887d00e606847148b1c80eb150c2a28075003615bc03880f3011213d41a192df24aa05e407b40898036168c9f385430e5a4c64143927f0da60fb203ac01b27ce15bc038834301e60e1c22f8075065a2c740d0830a80eb40bc0b190d280e70c2c2638b808087010c850843b1e9101c600d851f028a069a00dc071018601cc00d808880e30024abc807508d601c41e58089016a01d423580710796022407e808f043e498c05380a9816e03d2053c215032a0d140c2408f801201d423581ad04461eec2234089801255da03ac089014e037c03883cb001201d407e88eb059e023cabc40758012088c14083a3015201d40f440a98012088c00e8447094a16da044c2ad0012088c039801d015203f4140808881530024abb8071079601cc167808f028a044405488cd22d253d434182f8815301cc00e844b088d029e03980090446007422392a7059d023e15680090446005c0d0828880e301c40048447003a55e203ac1a5059d01c600495770012))) (q (ReplayFast.packedGroup 6 0xb0c137860b04a608740ac42539d62105468d81d3029e0b943448fca82b3469400e40d3886e1b540d8825301a64cf436a80d304a6124c0c0813081a710dc129815901e6124c16b837d06e21b540d8832b030a034c971868105e20d141f8432b900a060c10b40d389261b544c08647000a0df41b88361062a13f4067818501a60cac1a2873507e20bc2195c32b092626041be837106c2123c1e082570afe27ba069c18507a60d1451180d287a71cd41e982f081a706c4069842b0451034e0698a42885706c4309833d87820bc216bc15901e610dc249837d0daa0b5c40292630822546c75380f685af10dc36a81b082b310dc368837d0daa0d8412983a3062a10ac2558463067a2e240ac8cb10dee11a42f492e305ad0566215843706c20df4129831507461b5436884ab067a2e2423184fd0c8e0562234c46900ce54a48954469a1fa107c88941598ada029c37b8e93065a234c46a887d10da131c260810d0a760564234433d88c613f40d08487163a155427d8711067a099410844638c8e001406780c701e90566257815908c611ba257c463205a107c81844ab916a094a254cf1b00ce3c82215c43706c210aa24fc16b02b23c9221bc437038e127c0d8446f9ffa107c7fc4437886e09440e3445da1461b0c888422980b208a221bc253062a191c06781c7000a03d405d822884a7094c1b083591a560b0c33e8afb08de08fc23984c308b9094e25584a904a6178c8d382c31a5611941d9849d086e2602129c4a90956094a256d08304be441a255c49f038512a636a81c2886f0f04065843709460cb488544a7900a084a252c57f1bde1feca4a8bd6851f28f41478b448777061c1dd44a1916e434224fc6d504a20b0a202c6d5234d09d613a8285850a3d9ca948f7487c707e40d080b0831f063c6f340ad815a3e1a0b4c16922490f0638c825682d3069c0b48f7a859f524c1da9166850b05cc21d90f484af294c59381a51715094e25182810196127ca24832d220508ae06584a3065a1a0424f848f221105fe129817e840712f416741af87520664142820282fb0f8c9b688f0822f01f4202817c80fb05f430483a1036a0b0c004877906a20fb41a7818d0316152c1b886d3022e13cc4fa83af045601f435685b90782095a0bec3a1295e0e841d4846507da13dc27a82f902fa2df421e81af008603ac09a823283330b1c0cc9196893b0ea4161826f1b1111be237891700ce442224cc681144609b61368f890876442224bc3a10385124e1d0834f07da0b1c17c81c30daa178c6958d9f0c6108ce2498233094510de21b8a21174d006e8e0801a84b7096c00d449198a2006a13cc2790035006600c801a86370c6c00d448b93ce006a103c20700350b16162801a846f08dc00d4485a706006a240d46700351036206801a88f3255c00d447789a2006a06ec0dd003511c6238801a886310c400d4475a94e006a235c91f00350d8e1b1801a88cb50b400d435b86b6006a143c287003504ee09d801a86470c8c00d445b92c2006a227ce0d003509ce139801a8897213400d42418482006a224c9c50035111e4c4801a8883476c00d443599a2006a219c59f003510b64ef801a884b240400d4423a48e006a210d451003510764d5801a88274fbc00d440993e6006a201d4d70035100695c801a87cf0f9c00d43fd890a006a168c2d100350fce489801a87db50bc00d43e9a582006a1f0d42100350f6e430801a87a34c4c00d43cba9aa006a1e2d46300350ece44f801a8763265c00d43afa4aa006a1d6d18500350eae951801a8753161400d43a38b2e006a1d0c51f00350e3e28e801a8713161c00d43858a46006a1bec7ab00350dc63d2801a86d3162400d43658f42006a1b0c7b100350d663d7801a86af1ea400d434f8b46006a19bc5a100350cc62ce801a863f166c00d43158b32006a17cc57100350b1e2b7801a80df01bc55a4251894e015c695423b8036033c2c3856f017a1124456406f803603cc07b823b01e6094407a81b10906081407b80bd05f20b1c1858459018a01bc294430ba506006a182c0f305f7006c2b7823b23b1094607b801b01e615bc90980f5017a006c079856f29ae08ec2948439297224042f182511a890be635c80f3012a0c52178c2f10876019c7ca42f1a22a03b47b842ed803615bc33794b885d3006c226858723b608dcab58c3704aa4372172c34d0f6902fe0c980be85c7484c00d4289a54a006a0e3c1c70512291a167c037278d0b0e004863085830e4c17142bb876a459c9d542af90e60452096c12d04250aae03c953e85430a8407a429b889a162c1a74297aa523c72146cf2902c63d8a01ec20f042e00f4629423b8ade11342c3823b135612b43bf42899342071c5274285832e008a141d4490503090c52741b5836a006a0bfc17f018509f61a58277801209bc200863084eb11d420e840b1ec908ae12386d5045610ca137c009234d09b623a840b1edd09ae35f85f307c64d8420942698012278a130c18f01e5097636d8ba084b7148c28e8ab10a4603cca6a93ef15722abc2668205156e16bc55442518da61e840d982752359091e0049376817f02fc33e8000847f0e4c1a6916503a6558c06b93fa84671bdc531422386220564176421f843e05d40b68f02843f3d0c0b58fe083ef00ac6a841c782a6122c5d041af838e06ba0f4c1e90846) (q (ReplayFast.packedGroup 6 0x31e1c2803508c20342027c06700a6201493182372696104436d82a30b7a16c45d0827b018e1184196908904c6450a01ac38500ce10ec06783a1018a191c002814308b20b1c07b80f5006a014c4028059269610449638f4b1e7a1dfc7c885f10c26097c08386c305e212a408a82f5009e07d4437403581ee050c22c8385087654a40ab817102a205e478480350ba612fc42d87e501f2060478e80fb02260ab415f82671e5d03e678480f501ee11640ab81851eb2015415e80f90efd05e61c2817102a2050c21d952903063d640d885e30806101439f810282e306c40a180f7012a1f9c2014143870a034c033843b0742050c7cb416981ea0e1402580d108c205a40d88483046e09720b4c385074200ac0a1c053036d046e019802b036e00ac019860905864b7c36e402b80660c5406780f500561824958892d074208a411b80f3023a4872015c033048e0344025804d005654a40b98f6d0c66091c7b686931e6e182c10582c31eae0df41b083c900e31a0451181508057013412380d1018a046c87d8f650056418c179820918a64204117807080570314015823907021b1c3ff908110420a5410584a08237013412380d10bb210ec2308f7b02360df41b0868102a2288c1e48f5907ba039479781dd006e22bc458885d0f960fe437e81d0823703dc068826f05862e8408185f10c1653ec9ec80931e72054462981b90dc60394197404d809a54a421d8f46809b3d140b9909e8097012c15181ff01e9012e01986b902b20b0c304821c80670e1408e838500960654026814300de05a407a80a50d921aec36280411e063424682811b1e96087c2ed80330416120c79a8f471e8a1184478885510be45d43e592d7118a07341c681ce82d30e1403780c505c23c040bc8f06828703d403780c5023a050c0b486c905c23c342e8816b04d607fc788416b88c23c1a0b4cf031e961b14170414385e6083462980570d0205a423986c9043d01361c2819500de012c02682f3023a050c0b88c5300ae1b240b54171870a0134179811d028603d407b8195036201e41c2806f0096120c151816b00ae079417680a082d70b843408473061a3ffa0a1c04d070a0654037804b018a05ac10f820d0992050a026c385032a01bc025804d035a01040b8819105c23fb40d386808323176c01580f5018a046c2418191009235443eb91bd23c6073432783f502d63f8a0d6c04d02e20e140ca806f00960e3c0b586c9035a0f6c18741ad818a1a042228ffe809b0e140ca804b071e047402686c908e60f6c5b286fd00c101361c2819500de012c020804d08e6069e1ed824e809b00ac07a80c50236120c0c880491aa21f5c8de91e3009a201c7f1419182d63f920bec02b07021ff40fb417988c205f20b4c3d502da3c4a0a1c4451fc5012e1c2811d01aa03dc0c88169032a05e4025838501ea050c05a807906aa50e402a80230612041c0d383150f6a0e8c48181c90abd069e7cf816b201905a60ca838f070a05a407a80b507ce0c6c03c814f0ce602820cac1d701e906461c7838511fa02d20bcc38f070a03540b880b511fa03d406a8171016a015407b807900ae1d7c02580230142041c06e4171870a047206ac38501a905a61c2806f071e04740a180b5079e0c8206ac25b00dd034610d80d501a2019c0d640d581a205a406a817108163e1418a8f9e82d310ec69140d581a20b8c958823700960b6c0b88f231df2066c06a816882e310ec068416981ea1252068c2371ed605c40bc910f256205a47b58179221e24b47e480d102e24ac48198053033628e20b4c3a102d203ca0bcc0ed1ed505a681981611ed5040e100843b02e643fa072cf471ef208e4797407ba25a03b47c04075956203945b940718d861b1a021c043038609d4031c6090585010e0e1835b069e1b54242804301e60d8422f828500a60b8c053838705960cb40b5816100e23fec674902e80870d6c1a786d5090a0d8420783c504ea014c021807d036a09b424c837f032a1be41b588a1122a2d7a021c34f0da60ea423b8b7d0bca1c1437384f900ba0d84340807d01e60ab406986b905c6151c9ab8075296203dc05b8ce9255e3a2c0bc80a1041a08bc22f807b00863cc421d90648087010c062806303961ffc400882110ba0a44256825f226a201c7c3406380c600dc7b340ad854e040c06981910d7a02b208cc2f90231056630282c2815b05a40d384170159028e1c380a3049d040e0f4910d03be3e32072c12b024e2c7a00ec0f701ea01e402b81b101ca028401d801d0742129a00ec52900d20072072c07900ae4642063c46100ce42da00ec2f90ebe031a001c0f50006036c00e80d3043500760018315019e007496380db000901a61e380f2803b000c05b801d0016549a00ec315019e156405d8068800702dc05d831501a6033c00681590046000c0728103258e06c4161821d048a0854a51801c848b0e8c08181b104de4882072c0d30176056400180b7004600341d18315019e09141248121090e06c42aa93730216074c106836f23420392124c4b70a510916069800d07460c5406783a1030a09143448249054606c440292c709de0424178879d06520112124c3a304d247343da4245841a03dc1248245062a034c06782a303624b1c0848383079a0c3a0acc00b1029000e05d800d016e0c5406980cf0006008c08392c70362) (ReplayFast.packedGroup 6 0x1dc1c283e10502054c0d883850742201401e401389de004c375403d801e08cc02e803d068a54ea01ec963007a01b202ec681222610ec7c9403d845a28e2012c9a101950066137815919e5003e02e8025070a01dc007836906ae0cdc16381c6801f003c6b4808b00ba00640128385010a01dc17481c6801f02141f88735001e1864056835300ba006401e84411a5e4a2a01ec08b06a6017400c8025070a01dc72a803d21d2034c9e1403d8cfa036c000400f810a009439a805d07e200641c28077015a506c01e8ec31d82071c1c480dd089a003c220403d804a0e14042892d022600f2056c05d003200941c28077038e04ec11b408b85f20d64144405d86a600941c28019010a01dc1ec80af06ae03c422a80e5000500661db807700320d6464b941508060ec200cc08b004a0e14067805d007a0edc042807722c608dc323800501ba04cc1ba80190561022ea8683b7004a0e1403b82c302b2182c8ca94e880bb00f401283850de2004c11d403d804a00a403b8025070a071a012c1c300ee00f402e802506920aec305843d0585009601e805d010a43a41a98135031a062c185808b015a02fca148024815b021420480eb07e23d4c06c80cd1f663f1c01c9270811704d403b81590159017603b843d04dd00f6042845b00ba287c39a818d03160c749a893e7007901760bc848b010a01dc1a9818b0616017433e935b26a2009202ec08506a6062c02e818d01fe04d44c0815527564f9c15d839524be0824070808b02fd0556042815482f3182403b82c2815b0a9c05680eb149d021624b8077010a0e84232849c817f0d641b08409017d00961c2802500ba055407f818c804b11c41c28025075905ce5288087174503f67938001202a05f40c440fb8a52010a00dc0fd00ae4c1c00d86d300ee181407d840f02e300cc29440fd85f2006c36984748037015c98382f90c0a0b0c0b88457070a0e3c01980f3047a109c00d82d506861c041d180f701ea01e405080fd001648746f941718c0a0b0c17c841d0c0a015c98383db02e2109c00d863f06ca05cc0bbc389050d05ce1cd805705f20e8c07b80f506f20aaa0b8c057260e1814161803308ad05be0508ee123cd05a629484eb0361050e1338033038505061b886a31da101f62b68569152d01de03b862f070a070a03bc07704ea01dc03e8141069e24b412383ae828301dc0e1412786c21b7a03ec3a103860e8421a8493046e11dc573804300fa08aa03bc3a1070a05040a1836302d2049c209849100ed05a61c491cb0d46184c6b84077870a0fec1d0802900ee26020a1c141070a049c1fd83a10052104c4c0836106e201de06584a304ae15fc03b8504824f05041d0802913020e141e5840306c20f04093844d058e0e2411b82f10cb2199433683190cf105061d08029082626041c281b1009a03ac0a0836106e20f040819375046605420a0c385036d049e12380e4822b0f044b141138806091c21240fb83da006a07ccf7301da445a072c44d0712385421240c7aa523c1a049c1e11942049c60a406180c205cc21d902c81171404524407b89862d7c37b8b6680e30e24243406d895203b40f14061852e3c6a01ac07b006a05cc7cb4035883e01ea015c6db000500a6014806107d20e141d0802b00a600d407b80f5009a040403c83c900da040c30387350e6e1b941b483cb06e20f845a3815105fe288c10781eb03a60282036c11301c901861c283a10056014c01a802902ee0b0c026810102060f2439f8151036e528c1d1824100d9012e79b8173210100d6014803500960e1415083a3062a03d407b80cf018e06c404988cb02de0612025c3850742014c014803507d203dc07a804d020201e41e4804b030a01840fe946b064a0894038805706fa35bc240407180a6013408083c901ee0fa435c82e702ae03145be815114460ab4045833f1dc220e422c82ae80c30854209807080970e141d08053009a00a408083c9006a03dc0a080f500f204f401182a51196040402683e90d720b9c0628413171201c40ab82ad03d60cfc961883901a2208443982950ca2045201ac029070a00ac13e8009028204f426280f701ea00ec422402b80520e841c2813080530e841c2818106a60184014827d068a00aa014c06106a60e141d08351005200ae0d88805025a012c191402980c20d4c1c280350742014c0ac81770586040c128802b009633cc0144061870a00d41d080c700a60d4403040e58e22103414e40c781ea06c4150848301a61b6a030c061005606da030c0d3036d00d61a980f7006a08dc1a88266806b03dc04a80f5030200d41c283a1046e018406381b109060c8ca24845c818f014c13e817705860674081825500db0f8414e4061846e0e141d0806100a61b3c2124061870a0e8425381b0809f01846478cbb06ee2ff201ac035046e0e141d08035009e06c4036803506a205a2036c0c7070a54a401a83a1009e03e402686c9174210ec0628f5907d20f2465883ef00da3cbc072817a80db031c1c29529006a0e8402780f9009a1b245d083e908763d641e48cb301ee03d403c803b01f63c740368c8505d6082479c406d870a54a401a83a1009e031c07a80f700f203e402686c917420fa421d8f59079232cc01d80fb00da08246268f3904be3dec089c247036d03ee65880a500aa008c5fc813d06ee321207cc38501a1)))) (q (q (ReplayFast.packedGroup 6 0x1442108401001a498c16380f70efe041c02594b9012a101c017804d03824b1420c820700ba019c05381f30422127c16f40538e621ed40298213042e04b41e682c880a74724aa8823480a3000c0258407058e0e2421094b924c600bc07b877f009a10640e080f5087202f420080dd05720db402887b529ba2322026c763096a0372025c389000603d405e926301ee1dfc04a844d080201c416394b9087e1b4496288dd0c720aa426a40438c7a4d4a015cd190141009633e875f0352157a00ec05719b608f2006c0d50007000c07a8059019e010c009800d058e00bc090400d801a000c07a848300860074012828901a600aa012c00d0086004c18a8169006d003600180f5019e010c00682db062a0092006c00300a603d402c82fb008603dc009800d13b201a2012c00300864ac401b4003809606c4161802504a2000c1ed8013010201ba001c0250086012c0d8815900e61f140018336804b012c01281b0809706c400980fb036e0d84025804d05f60e1a026c0130609012e07a80f700261164079804b041604040ba816302da01843f480c71e11012e009845901e606dc36a80d1009a1b4c062808900c2225c0b1816102020834230804b1e5a24a47b64089836e1b5406880f501ee1fa4044801308b203cc0ba816d02d5022602181b7024a004c22c80f306c20df436a83710da6186427e810102360d0c053808904221d5c1ae81228113004c212843101e60d84033407380260ea407d4067814e1bdc1084037806e03b40338f72806f01cc02080a31f2e01cc0448f811ee6001c052803109d23e8c14683a70416083408e8f411e660ab4064803719e902960518073000e03cc1638089014a3e02051c0730062028c00381b701be018c21d8e850a3618241638237089a1b3c14d8e14814b037c19b40a3887603e204cc00f040901fe01c9559013100c6201803080bf1b2c071842880630d3c0188f29087640e2018d039000e03cc03f8439208600c436590268063175479480311f56017c1d3407fa04e06c403f8f292076012481c830d01d2057c823904b0c5e00f400d8a4e80ff409c1c486b91b92373436486c3208e412c0d98605260e0be41ce81bb05860c7c0df904d0872157c7949039207611f401685ff0cee3f0202fc34f1e52001c03f901d026e017c20180f302ea0474491902b01ea0d0c05e91d480ff40e403f9026813b294c0cf8b268137093c0f880570145021e0438a40811b0e2c58f808b8e321b5c0fd815d1ac102160cf8a4881071c645934079814e2e0c5c58373162d01762839519171101060038528805f065c017877f02b500fe1c48241023e013c1e6803f017600340de8361001e0e24120804100ab08fc08e4041872a003c08583bb28320b042ab932b02e100fe1ca804f06c2003c0798389048201e404d93331caa00e401d935b18d200d4695900b11da010401f89b506f617a4041404f87b2013c1b3836f07ad013e1a7800f0712090403c805507260e540f786811dc20284005805d009e053202ec38904821a04007806d01e50156007807900aa02844ec805d07ad020e160806d80f6127c25c405d801e0ed495783a701e5015664b8e55017606f41eb83b5051215141c480548053024c0144055869e0904007811f069a0474085814f009f11ac275807b02a1010605c8c1306e900fe05c83b7182602ca01ec389268611b40d84035836607fa014c735008a3c9a012c1590849005e003830a8027001c0e18007008602a407a8013030e005c10a80590879005e00380430026061c012810d001e005c22482f917122e045ac813917050096003804306b611941a7800f00ee26ec2164013800e010c05480f5026a03dc00780770fd2027402a801307da081c249813f022e27d417c81bd05e61a040128a2301623e6c83591372232422c80480470bc211fa012c68100f6001c03b80db018644dc88c9009097a2eac14590be8027001c09a804301ee03d43f480a50106003c03b834b06a20834009836907660cc421e868106be15840ce848317124b845a2804f1b86009436180411fda42cc10190a6804b403c88e913b040641c200cc6c90d864532009c007001e01dc0bb4007801e01dc1d08385000e0604012801301ee03d41f0807900aa04c4137800900c61314081804d020200ec1e48023027a0a72009c00f0742258c012802906ca01dc00380130782060409282810946095c07782b32372238489884a519c22faa009c077070a009400c8063002500661b28018804b001c0c08385074201dc01480250262056403181130005009603b8007070a0604012826f00c61fc408181010e7e0542012c00f00ee001c1c280cf074206c4402803f2566493c14080dd004900a61b18029070a01dc1c4848702b200d2014c007070a4ac4010400780520e14003807702b2018c21281c6802709bc081800f07420452003c1b1000e0e1400780770506004c1c283a1001e01dc93184112696094415183228027001c1c28077001e0a0c16383850742476411b8805011a498c4bc812c800f01dc1c28029038e033c1d0803d000e100c211842527161e3c45d80dd0182056a003c03d001e00a403b8385038e033c1d0861300260e24201841101ba066400380591b6e110404c83f3077235cc14093810f1e066c8c982fc807b003c1d0802912c60e1419e800f0052) (q (ReplayFast.packedGroup 6 0xae0028003005e002c5378a4f14ba53f447087cd14f60c2c27e800704b251241ef400b8f06003c0168207019e000c0028389089a0c2c0158441056e4a2c1fb848300160e7a015c389000a000c22682c7091204ec5fa84e107d64d146948097005500be1c4800500061e0c1638a4f089a0c2c017802d040e033ca24803109122fd403184e909d635cc7608db70e364fca018c44d058e02e406e92c9001500be001830b000e023a00bc0030786005c0c7402d8006064c000401585f20052015c2c7035d00a61a382ce804b003c02d401f800e061a00ec0050859006e00394ae8033001c0c540058006001420980191302006c1f48361089e02641a6801f25da191c5bc8b5712322dc200dc00300ee063a00cc01d00ee00a400d84130d02009400e800500ee04745b582c501e62de45b888a100322d5a00dc025000a006c5b5834d07d100a62279272804b007403b9274803f01041a7401d80060014520801b800601dc227818e800b000c002836107d2104c08f8077069a0474217800506c20fa4209811f069a01ec07590cc8033043c0758fec800b006400281ab07120064199841300ee03cc21083cb09fa2ae438d8aaf04ca2ada002c38900060064199841300ee00140798a3508420f2c27e8ab90e3609945184005800601dc00d80030032104c00281a114c5001600c833305ce029c289800504c900660018a4300ee0074554819f00322c7200ec00300ee006e1e582608033104c0cf8b890dee088c6004009801200c2009c003019500360018086801712c41c784250362181422684850362106c1614001800202640078075001304ac0948b148003003c0a780990e6a40941c480eb000211641638f2700120ffc4388877237a1f7c81b802d11e248546a8901506624104023804908720824842400988be14a481e40018006003c0a78735204a0f0c00090410d96293c1b081270d4e40dc02f8fa9009e00447df869f2792406a000c735001e053c00580090001002e31782ee8003000c007814f0e6a293c0188359204a1b0c364904903660002004c0e71e4d001616680038016000c1c4800507560504009800d01e6002400c836100f1006600180050282004c00680f301ea03dc02780788013000c0a083c303422c74108808d164d00161c4800b000a006407a801b07ca120c2e080090361006e00c80f5001600141f0800d003634ac80580350e6e33ca00dc00d001600141f0801901ea03dc027834f000600cc009814f0e1e03cc931801b016a27640e986891ad652dc69d8b7d00ce454a00dc013013603ca00cc01b01ea02f407b800b000a0f843b0800d24c6004c0048019029e23f4949814d020e05bc1de8197020a1054021868103b609fa00cc0030036189c00480f701ea002c002800d0712004c00c83bd003a0cc41dd843d0a9604744ec8483053e18ec0d1401d877a00241f0800d0712000c21c803d008a0d0c9fe878f22ba114200cc0f7001600141ab83e10026003407980190072024433e83e30169006607a80bd0006498c00d862723aa03dc05b800b000a0d5c1f08013001a03cc050801908720eec086811d28f60b5400e900b0e6e05940f98211014e1c7c15a8b6a803b002c00283e1001a0d5c00980f300ce07cc04d80a70a0644da00cc00324c603d405b8023032e006c0068389001600141f080f7014202f431391d506ae1d8400980f3087a00f418a804503b6119ca3d84d5096a042c2af82d508fa093c033809b003242fa00dc0f5017a02dc07b800b000a1d8400692630036007400f813723a9007e07a80b701ee003400f834315060764050401f800600341f080f701ea02dc00d80bd0ec2004c079811d008a050c90e867d049a18f41838218803b03d405e80f7001a000c9318013029e23f4949814d020e05bc1898317082a0c040cb804300661232005c27300050016009800d01e6001407a80f7016e002c00e89d9014223f41d3401d8006003407b80f5016e006c05e82890a960f9c1b1834f002603cc931801d023a00cc1d3824d0c7a324c0a7401d9506074c1a18d3b239201c200dc003042600ec01581428017003400280f501ee013c05e84d905120d3c00980f3000610e400487c5007a4b2c38280670136454a002c0f5017a02dc07b80290f6a015c17c875f07120a1c009800d01e6000c00289d90142002c47e921d003a08f4380801f036209c400d8d3109a900760068013071203dc02b89d901e603d405b80a111fa487400582f915f6009423d801d0bc606c2002c7b500ae1d7c1c480030066191c3bb82670c7a001401785e3087219ea017c0130432084c18383548053004c00683590052053c0178d690cf900be00180130052053c9f3800d00660d1c246402986b20034001801301ea00a4017867d006a00f401f843900aa0eea017c013001a03cc02293e70e6a0fc40174045801a000c009811d00660eea017c0010d920622014d2e106b2004c00680f30006498c062802f29461a0457d930927ce024c014804523aa406c0ba804720520b4c07e402f80260034079802f06062c8a01fc0f5016e03dc009800d01e6498c151867d01ae092c1268091005e260c01f82dc805f0474036400d80060e2493182c7005e1084103840101ee1dfc07a80bd009610e420394b90c7a01340e0841900a2041c084800d07a2014a006c0030712) (ReplayFast.packedGroup 5 0x7e00291ff0015006e24d800a8033001433e4017834a002a008c005164500360cf800b8006002c008800f01e6003428980850031003600280030022006c1ac80170016003c079800d148e293c03e801f0c96292437b876911a61f342e58a4127ce1a04149802303f60e3c52540238006004400d8359001e29e4193401f8006004400d835914a1006e1c480030016004400780f3003610cc00f93e714820cd40118513069a438a011c0031491006e1c480110482004400d93e7003f000c0088a790d02003c118401b802e0e3c008800d0f0600b200bc0050006002c0e3400d800600340058011001e0274079400d80220d5c0068673000a000c0058011001e03cc204800d0e5a292c2858711297e0d5c52780c3103a19f404f801709fe3ef49f38442802f000c002800b013e19f440e81731f79003600180050022102438894bf06ae002c00780f3002e030c40e867d14a2000c005809f148e224c7de88d3001a1f3419a8cef1491005e1fe80118006290c0118389000a0f0c0148003000a293c0058a470786001c1d98a511996236442888d310562334417856d002e004451c83a5003628fc4b483390df216dc09780c3051e0efc0358a4105323314a2e94cb12c604340e28187024a21fc17b871103ce07547e5401b800a000c1e18a39074a293c0058a47000e0ecc5288ccb11a621f42b68017094608cc00f8a4112a6292c8c4810d0035007e0028003149e002c5238ccb11b221440088333130e247451e8bc50185004600280030786001c527800b148e027c01583b3002e294466588d910a2007c51f80110946290425d898712c628f422582210e1e27440698d5c803f00140018a4f0016291c1e18019000e00ac1d98a511996236442888cd105e15b41d2809f0b6e04bc147932113a201ac3888279003e4fa4520402b871200141e18029800e0a1a00cc00314710046001800b0786027c1cc933300220a7c1a284a3240a0064937881f024a05146818a4b01de095a011c00300160f0c13040178006305a005c0170006002c52184790712000c12080230132292c0178d690186000c0148a9706e6298a014c0050006142c38c8a4f072213fc04593e714ed008e0028003149e0c2c1c780cf289200a41ac8023000a0e3c1a3827727ce000c00782930055008e1c4838f028e052427584ed09ca0664011800306b2003c6b480310526044c0154031800a0d1c1da8393053e17748c08227258a1212015c003001e29e4340811d200500a60018005071e003c3c8803709da047414990050586182c014400b801600ac23c802f8006294a015c0031485002e1c48003005e002c0158447011d))) (q (ReplayFast.packedGroup 4 0x10458a8b2506222c72004c00f000600140ab8027061600b42458008800b003c9f38005001e0d1c0068b1d0a26000c00a8ff11e0a00d41c7800f16262c7c37e81391fea2c9400994bf01063fda00ac00d0155001600793e7001a0cec5894003801a00140078b1d27ce0034007800306b20d5c0868041164a044458a4009803200fc014400582ae0472001c157023a001400a8003001e0d040ab918723ca002200ac01d05b2003c0028157230e4a4c01080430806005ca5f801500024c240124021801e31bc49c86730cad0076007800502ae0b44229918700864a4c2018017801a00bc01880191f4e3bcc0b38fb4800b005c16a827305b200143818032800b528c0028020802f09cc00b800f02ae0074011802b000a182c47a8ce9006d008e39d84ed006d00761a6800e802f00d422f8f8c802753ec340914f072e0d6408c400187e20002007c157004500360068039002e004c005801d040e003c0794013813200f4003830b0036004a01cc00d0076003c01c401d88960072001c0031301010e001807e8083000c04e4005800a0b0a01fc00501b500f6001808e802b001400a403b800a2ad2005c153001500e60058005048500d6032800a806700142624031800a07e2017c89d001500b6001814a805700141374029933a002a011d2730015) (q (ReplayFast.packedGroup 1 0x40068a9f000e0c2c58d40018012055c00f8001071e002a000c0050006003c0ab8001029e0d5c1d34009801e000c0138125091600241fe800d000a) (ReplayFast.packedGroup 0 0x680110036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38420 : (runProg 6 (evenMask 217) (s38420,get4 s38420 0) p38420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7275,(R u1 Z3 1)⟩,⟨Z979,Z4616,Z979,Z979⟩,⟨Z1789,(R Z5267 u79 79),Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z6412 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z244,Z3715,(R Z7588 u98 98),Z244⟩,⟨Z1203,Z4850,Z1203,Z1203⟩,⟨(R u103 Z2021 103),Z5645,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2786,(R Z6562 u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R (R Z7740 u64 64) u98 98),(R u65 Z440 65)⟩,⟨Z1388,Z5020,Z1388,Z1388⟩,⟨(R u60 Z2245 60),(R Z5978 u68 68),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2979,(R Z6750 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z601,(R Z4219 u79 79),Z601,Z601⟩,⟨(R u93 Z1498 93),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z6170,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,(R (R Z6855 u64 64) u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7336 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z4719,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1825 40),Z5426,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2651 u20 20),(R Z6448 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z298 u78 78),Z3793,(R (R Z7645 u88 88) u98 98),(R Z298 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z4906 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2049 40),Z5694,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2820,(R Z6599 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4119,Z7776,(R (R Z510 u78 78) u106 106)⟩,⟨Z1408,(R (R (R Z5068 u14 14) u78 78) u79 79),Z1408,Z1408⟩,⟨Z2277,(R Z6010 u68 68),Z2277,Z2277⟩,⟨Z3018,(R Z6773 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z783 16),Z4350,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1554 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6230 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3293,(R (R Z6882 u64 64) u68 68),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z7386,Z88⟩,⟨Z1119,(R (R Z4756 u14 14) u78 78),Z1119,Z1119⟩,⟨(R (R Z1869 u68 68) u104 104),Z5516,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2720 113),(R Z6484 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3859,(R Z7680 u88 88),(R u103 Z345 103)⟩,⟨Z1329,(R Z4926 u79 79),Z1329,Z1329⟩,⟨Z2157,Z5748,Z2157,Z2157⟩,⟨Z2847,Z6666,Z2847,Z2847⟩⟩,⟨⟨Z546,(R (R Z4146 u14 14) u78 78),(R Z7832 u64 64),Z546⟩,⟨Z1440,(R (R Z5102 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6058,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3060 60),(R (R Z6817 u64 64) u68 68),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4442 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u79 79),(R (R Z5189 u14 14) u78 78),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2514 113),Z6280,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,(R Z7067 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3642,(R (R Z7511 u64 64) u88 88),(R Z139 u68 68)⟩,⟨Z1158,(R (R Z4777 u79 79) u106 106),Z1158,Z1158⟩,⟨(R u40 Z1936 40),Z5588,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2770,Z6524,Z2770,Z2770⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z3883,Z7716,(R u40 (R u16 Z368 16) 40)⟩,⟨Z1357,Z4974,Z1357,Z1357⟩,⟨Z2217,(R Z5843 u106 106),Z2217,Z2217⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6698 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4170 u14 14) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1477 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6118,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6837 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,Z4530,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5234 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6374,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R Z7227 u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7284,(R u65 Z20 65)⟩,⟨(R u84 Z1019 84),(R Z4659 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1798 103),(R Z5283 u79 79),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),Z6424,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z266,Z3722,Z7618,Z266⟩,⟨Z1211,Z4859,Z1211,Z1211⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5656 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2792,Z6576,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4052 u14 14) u78 78),(R Z7751 u98 98),(R u65 Z452 65)⟩,⟨Z1392,(R Z5037 u106 106),Z1392,Z1392⟩,⟨(R u60 Z2250 60),(R (R Z5983 u68 68) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6755 u68 68),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4239 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5146 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),(R Z6186 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),(R Z6866 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,Z7351,(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z4736,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1830 40),Z5455,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2666,(R (R Z6456 u88 88) u98 98),Z2666,Z2666⟩⟩,⟨⟨Z314,Z3801,(R Z7653 u88 88),Z314⟩,⟨(R u93 Z1299 93),(R (R Z4910 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 (R Z2054 u39 39) 40),Z5704,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨(R u103 Z2827 103),Z6636,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z519,(R (R (R Z4124 u14 14) u78 78) u79 79),(R Z7781 u64 64),Z519⟩,⟨Z1412,(R (R Z5088 u14 14) u78 78),Z1412,Z1412⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6018 u68 68),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3042,(R (R Z6778 u64 64) u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z787 16),Z4364,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z6244,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3300,Z6930,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7393,(R u1 Z92 1)⟩,⟨Z1138,(R (R (R Z4761 u14 14) u78 78) u106 106),Z1138,Z1138⟩,⟨(R u45 Z1880 45),Z5528,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2737,(R (R Z6491 u64 64) u88 88),Z2737,Z2737⟩⟩,⟨⟨Z356,Z3866,(R (R Z7684 u64 64) u88 88),Z356⟩,⟨Z1335,(R Z4932 u79 79),Z1335,Z1335⟩,⟨Z2161,(R Z5770 u106 106),Z2161,Z2161⟩,⟨(R u40 Z2856 40),Z6674,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z558,(R (R Z4151 u14 14) u78 78),(R Z7841 u64 64),Z558⟩,⟨Z1445,(R (R Z5106 u14 14) u78 78),Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6066,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3067 60),(R (R Z6822 u68 68) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z901,Z4462,Z901,Z901⟩,⟨(R u16 Z1623 16),(R Z5211 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2518 113),(R Z6290 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,(R Z7132 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z163,Z3651,Z7553,Z163⟩,⟨Z1167,Z4808,Z1167,Z1167⟩,⟨Z1949,(R Z5601 u106 106),Z1949,Z1949⟩,⟨Z2774,(R Z6534 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z3978 u14 14) u78 78),Z7725,(R u40 Z372 40)⟩,⟨Z1363,Z4989,Z1363,Z1363⟩,⟨Z2223,Z5859,Z2223,Z2223⟩,⟨(R u113 Z2928 113),(R Z6709 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z574,(R (R Z4174 u14 14) u78 78),Z574,Z574⟩,⟨(R u93 Z1486 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6128,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3179 u64 64),(R (R Z6842 u68 68) u98 98),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z953,Z4567,Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5245 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6384,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3424,(R Z7233 u88 88),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R Z7291 u64 64),(R u65 Z24 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4671 u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1815,(R (R Z5297 u79 79) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6432,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z3737,(R Z7631 u64 64),Z285⟩,⟨(R Z1224 u20 20),Z4872,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2041 40),Z5662,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2810 u39 39),Z6584,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z479,Z4074,(R Z7755 u98 98),Z479⟩,⟨Z1396,(R (R (R Z5059 u14 14) u78 78) u79 79),Z1396,Z1396⟩,⟨Z2257,(R (R Z5990 u68 68) u98 98),Z2257,Z2257⟩,⟨Z2999,(R Z6760 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4252 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R Z6196 u98 98),Z2435,Z2435⟩,⟨Z3245,(R Z6870 u68 68),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R Z7356 u98 98),(R u1 Z42 1)⟩,⟨Z1096,(R Z4744 u106 106),Z1096,Z1096⟩,⟨Z1834,Z5476,Z1834,Z1834⟩,⟨(R Z2675 u124 124),(R Z6468 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z324 u39 39),Z3817,(R Z7668 u88 88),(R Z324 u39 39)⟩,⟨Z1311,(R (R Z4915 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u109 Z2121 109),(R Z5718 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,(R Z6650 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z528,(R (R Z4135 u14 14) u78 78),Z7789,Z528⟩,⟨(R u60 Z1417 60),(R (R Z5092 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),(R (R Z6026 u64 64) u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3046 u124 124),(R Z6799 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z797 16),Z4375,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1568 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),(R Z6254 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3310,(R Z6977 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R Z7501 u88 88),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R (R Z4766 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z5545,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z6500,Z2754,Z2754⟩⟩,⟨⟨(R u40 Z360 40),Z3875,(R Z7688 u98 98),(R u40 Z360 40)⟩,⟨Z1347,Z4952,Z1347,Z1347⟩,⟨Z2198,Z5785,Z2198,Z2198⟩,⟨Z2868,Z6682,Z2868,Z2868⟩⟩,⟨⟨Z562,(R (R Z4156 u14 14) u78 78),Z7846,Z562⟩,⟨(R u84 Z1453 84),(R (R Z5111 u14 14) u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2320 109),Z6082,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6826 u68 68) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z908,Z4475,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5217 u79 79),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6352,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3339,Z7183,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3690,Z7561,(R Z167 u20 20)⟩,⟨Z1190,Z4817,Z1190,Z1190⟩,⟨(R (R Z1973 u98 98) u104 104),Z5612,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2778,(R Z6546 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3994,(R Z7731 u64 64),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1374,Z4997,Z1374,Z1374⟩,⟨Z2232,(R Z5907 u88 88),Z2232,Z2232⟩,⟨Z2942,(R (R Z6721 u68 68) u98 98),Z2942,Z2942⟩⟩,⟨⟨Z579,(R (R Z4183 u14 14) u78 78),Z579,Z579⟩,⟨(R u93 Z1490 93),(R (R (R Z5131 u14 14) u78 78) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6142,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,(R (R Z6846 u68 68) u98 98),Z3183,Z3183⟩⟩,⟨⟨(R Z959 u20 20),Z4583,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1730,(R Z5253 u79 79),Z1730,Z1730⟩,⟨Z2575,Z6392,Z2575,Z2575⟩,⟨Z3463,Z7241,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,Z7323,(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z4714,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1821,(R Z5303 u79 79),Z1821,Z1821⟩,⟨Z2628,Z6440,Z2628,Z2628⟩⟩,⟨⟨(R Z294 u78 78),Z3767,(R Z7640 u88 88),(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),Z4890,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2045 40),Z5671,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u103 Z2816 103),Z6592,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4094 u106 106),(R Z7760 u98 98),(R Z506 u78 78)⟩,⟨Z1404,(R (R (R Z5063 u14 14) u78 78) u79 79),Z1404,Z1404⟩,⟨(R u60 Z2262 60),(R Z6002 u68 68),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3005 60),(R Z6768 u68 68),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4322,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,Z6212,Z2473,Z2473⟩,⟨Z3260,(R Z6874 u68 68),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3583,(R (R Z7361 u64 64) u98 98),(R u65 Z66 65)⟩,⟨Z1108,(R (R (R Z4751 u14 14) u78 78) u79 79),Z1108,Z1108⟩,⟨Z1852,Z5501,Z1852,Z1852⟩,⟨(R u113 Z2708 113),(R Z6476 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z3829,(R Z7674 u88 88),Z332⟩,⟨Z1321,(R (R Z4920 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2145,(R Z5736 u106 106),Z2145,Z2145⟩,⟨Z2840,Z6658,Z2840,Z2840⟩⟩,⟨⟨Z533,(R (R Z4142 u14 14) u78 78),Z7825,Z533⟩,⟨(R u60 Z1426 60),(R (R Z5097 u14 14) u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2305 45),Z6038,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3050 u124 124),(R Z6809 u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4408,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),(R (R Z5183 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3314,Z7017,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R Z7506 u88 88),(R u65 Z127 65)⟩,⟨Z1148,(R Z4771 u79 79),Z1148,Z1148⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨Z2763,Z6514,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z364 16),Z3879,(R (R Z7696 u64 64) u98 98),(R u16 Z364 16)⟩,⟨Z1353,Z4962,Z1353,Z1353⟩,⟨Z2211,Z5805,Z2211,Z2211⟩,⟨(R Z2888 u88 88),(R Z6687 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4166 u14 14) u78 78),(R Z7851 u64 64),(R u16 Z566 16)⟩,⟨(R u29 Z1469 29),(R (R Z5116 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),(R Z6098 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6830 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z923 84),Z4506,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5228 u79 79) u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6362 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3707,(R Z7576 u88 88),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z4836,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2015 103),Z5623,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2782,(R Z6554 u98 98),Z2782,Z2782⟩⟩,⟨⟨Z406,Z4016,(R Z7736 u98 98),Z406⟩,⟨Z1382,(R Z5014 u106 106),Z1382,Z1382⟩,⟨Z2238,(R Z5966 u68 68),Z2238,Z2238⟩,⟨(R u60 Z2959 60),(R Z6743 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4188 u14 14) u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1494 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6154,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R Z6851 u68 68),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z968 84),(R Z4595 u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1737,(R Z5259 u79 79),Z1737,Z1737⟩,⟨(R u49 Z2579 49),(R Z6402 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3471,(R Z7248 u98 98),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z7280,(R u1 Z8 1)⟩,⟨Z980,Z4619,Z980,Z980⟩,⟨(R Z1791 u39 39),(R (R Z5278 u79 79) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),Z6414,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z3716,(R Z7590 u98 98),Z247⟩,⟨Z1204,Z4854,Z1204,Z1204⟩,⟨(R u103 Z2022 103),Z5646,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,(R Z6564 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4048,(R Z7748 u98 98),(R u65 Z441 65)⟩,⟨Z1389,(R Z5022 u106 106),Z1389,Z1389⟩,⟨Z2246,(R Z5980 u68 68),Z2246,Z2246⟩,⟨Z2990,(R (R Z6752 u68 68) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z607,(R Z4220 u79 79),Z607,Z607⟩,⟨(R u93 Z1499 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6178,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,(R Z6863 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R Z7340 u88 88),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z4731,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,Z5427,Z1827,Z1827⟩,⟨Z2660,(R Z6450 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z299 u78 78),Z3794,(R (R Z7646 u88 88) u98 98),(R Z299 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z4907 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2050 40),Z5697,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u103 Z2821 103),(R Z6600 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4120,Z7777,(R (R Z511 u78 78) u106 106)⟩,⟨Z1409,(R (R (R Z5069 u14 14) u78 78) u79 79),Z1409,Z1409⟩,⟨Z2286,(R Z6012 u68 68),Z2286,Z2286⟩,⟨Z3037,(R Z6774 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z784 16),Z4354,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1555 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6238,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3294,(R (R Z6883 u64 64) u68 68),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R Z7387 u64 64),(R u1 Z89 1)⟩,⟨Z1121,(R (R Z4757 u14 14) u78 78),Z1121,Z1121⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),Z5522,(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨(R u113 Z2726 113),(R Z6486 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3860,(R (R Z7681 u64 64) u88 88),(R Z347 u79 79)⟩,⟨Z1330,(R Z4928 u79 79),Z1330,Z1330⟩,⟨Z2158,(R Z5754 u106 106),Z2158,Z2158⟩,⟨(R u40 Z2850 40),Z6668,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z547,(R (R Z4147 u14 14) u78 78),Z7833,Z547⟩,⟨(R u84 Z1441 84),(R (R Z5103 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),Z6060,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3061 60),(R (R Z6818 u68 68) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4444 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z5192 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6282,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,(R Z7083 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z156,Z3644,(R Z7522 u98 98),Z156⟩,⟨Z1160,(R Z4782 u79 79),Z1160,Z1160⟩,⟨(R u40 Z1937 40),Z5593,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2771,Z6528,Z2771,Z2771⟩⟩,⟨⟨(R u40 Z369 40),Z3884,(R Z7717 u64 64),(R u40 Z369 40)⟩,⟨Z1358,Z4977,Z1358,Z1358⟩,⟨Z2218,(R Z5845 u106 106),Z2218,Z2218⟩,⟨(R u49 Z2895 49),Z6704,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4171 u14 14) u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1483 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R Z6122 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6838 u64 64) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z928,Z4531,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5236 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6376,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3385,(R (R Z7228 u88 88) u98 98),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7285,(R u65 Z21 65)⟩,⟨(R u84 Z1024 84),(R Z4666 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1808 103),(R (R Z5292 u79 79) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),Z6426,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3729,Z7624,Z276⟩,⟨Z1216,(R Z4861 u106 106),Z1216,Z1216⟩,⟨(R (R u103 Z2026 103) u104 104),Z5657,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2794,Z6578,Z2794,Z2794⟩⟩,⟨⟨Z455,(R Z4056 u79 79),(R Z7752 u98 98),Z455⟩,⟨Z1393,(R Z5040 u106 106),Z1393,Z1393⟩,⟨(R u60 Z2252 60),(R (R Z5984 u68 68) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6757 u68 68),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4240 u79 79),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5147 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6190,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3235 u64 64),(R Z6867 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R Z7352 u64 64),(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),Z4739,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z1831 40),Z5460,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u84 Z2667 84),(R Z6458 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z317,Z3806,(R Z7657 u88 88),Z317⟩,⟨Z1304,(R (R Z4911 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u40 (R Z2055 u39 39) 40),(R Z5710 u106 106),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨Z2828,Z6638,Z2828,Z2828⟩⟩,⟨⟨Z522,(R (R Z4130 u14 14) u78 78),Z7784,Z522⟩,⟨Z1413,(R (R Z5089 u14 14) u78 78),Z1413,Z1413⟩,⟨(R Z2293 u124 124),(R Z6020 u68 68),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3043,(R (R Z6794 u68 68) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z794 16),Z4366,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),(R Z6246 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3304,(R Z6931 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R Z7394 u64 64),(R u1 Z100 1)⟩,⟨Z1140,(R (R Z4762 u14 14) u78 78),Z1140,Z1140⟩,⟨(R Z1894 u39 39),Z5531,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2748,(R Z6494 u98 98),Z2748,Z2748⟩⟩,⟨⟨(R u40 Z357 40),Z3868,(R Z7685 u88 88),(R u40 Z357 40)⟩,⟨Z1342,(R Z4933 u79 79),Z1342,Z1342⟩,⟨Z2162,(R Z5772 u106 106),Z2162,Z2162⟩,⟨(R u40 Z2859 40),Z6676,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4152 u14 14) u78 78),(R Z7842 u64 64),(R Z559 u79 79)⟩,⟨(R u84 Z1447 84),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2317 109),Z6068,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3068 60),(R (R Z6823 u68 68) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4464,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1628 u64 64),(R Z5213 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),(R Z6291 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,Z7165,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3668,Z7558,(R Z164 u20 20)⟩,⟨Z1169,Z4809,Z1169,Z1169⟩,⟨Z1970,Z5603,Z1970,Z1970⟩,⟨Z2775,(R Z6536 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R (R Z3979 u14 14) u78 78),(R Z7726 u64 64),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1368,Z4991,Z1368,Z1368⟩,⟨Z2224,Z5864,Z2224,Z2224⟩,⟨(R u113 Z2933 113),(R Z6710 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4175 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1487 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R Z6130 u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3180 u64 64),(R (R Z6843 u68 68) u98 98),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z954,Z4568,Z954,Z954⟩,⟨Z1723,(R Z5247 u79 79),Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z6386,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3427,(R Z7234 u88 88),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R Z7308 u88 88),(R u65 Z25 65)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4679,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1818,(R Z5298 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6434,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z3739,(R Z7636 u88 88),Z286⟩,⟨(R Z1226 u20 20),Z4874,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2042 40),Z5666,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2811 u39 39),Z6586,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z483,Z4080,(R Z7756 u98 98),Z483⟩,⟨Z1400,(R (R (R Z5060 u14 14) u78 78) u79 79),Z1400,Z1400⟩,⟨(R u60 Z2258 60),(R (R Z5992 u68 68) u98 98),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3000 60),(R Z6761 u68 68),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4314,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u16 Z2448 16),Z6198,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3246,(R Z6871 u68 68),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R Z7357 u98 98),(R u1 Z43 1)⟩,⟨Z1101,Z4747,Z1101,Z1101⟩,⟨(R u40 Z1835 40),Z5477,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2682 49),(R Z6470 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3818,(R Z7670 u88 88),(R Z325 u39 39)⟩,⟨Z1315,(R (R Z4916 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u109 Z2122 109),Z5719,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),(R Z6651 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z530,(R (R Z4136 u14 14) u78 78),Z7820,Z530⟩,⟨(R u60 Z1420 60),(R (R Z5093 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2299 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),(R (R Z6805 u64 64) u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4382,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u29 Z1569 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),(R Z6256 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3311 u124 124),(R Z6980 u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R Z7502 u88 88) u98 98),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R (R Z4767 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5547,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2755,Z6506,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z361 16),Z3876,(R Z7690 u98 98),(R u16 Z361 16)⟩,⟨Z1348,Z4953,Z1348,Z1348⟩,⟨Z2199,Z5788,Z2199,Z2199⟩,⟨Z2871,Z6683,Z2871,Z2871⟩⟩,⟨⟨(R Z563 u79 79),(R (R (R Z4162 u14 14) u78 78) u106 106),(R Z7847 u64 64),(R Z563 u79 79)⟩,⟨(R u84 Z1456 84),(R (R Z5113 u14 14) u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2321 109),Z6086,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6827 u68 68) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4476,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u88 88),(R Z5218 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),(R Z6354 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3341,Z7185,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3691,(R Z7565 u64 64),(R u1 Z195 1)⟩,⟨Z1192,Z4826,Z1192,Z1192⟩,⟨(R Z1974 u104 104),Z5615,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,(R Z6548 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4006,(R Z7732 u64 64),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1377,Z5001,Z1377,Z1377⟩,⟨Z2235,(R Z5954 u68 68),Z2235,Z2235⟩,⟨Z2946,(R Z6726 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z580,(R (R Z4184 u14 14) u78 78),Z580,Z580⟩,⟨(R u93 Z1491 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),Z6146,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,(R (R (R Z6847 u64 64) u68 68) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z960 u20 20),Z4586,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1734,(R Z5254 u79 79),Z1734,Z1734⟩,⟨(R u49 Z2576 49),Z6394,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3465,Z7243,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3540,Z7330,(R u65 Z29 65)⟩,⟨Z1042,Z4715,Z1042,Z1042⟩,⟨Z1822,(R Z5305 u79 79),Z1822,Z1822⟩,⟨(R u60 Z2633 60),Z6442,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3769,(R Z7641 u88 88),(R Z295 u78 78)⟩,⟨(R u29 Z1260 29),Z4894,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2046 40),Z5678,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2817,Z6594,Z2817,Z2817⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4095 u106 106),(R Z7761 u98 98),(R (R Z507 u78 78) u106 106)⟩,⟨Z1405,(R (R (R Z5064 u14 14) u78 78) u79 79),Z1405,Z1405⟩,⟨Z2264,(R Z6004 u68 68),Z2264,Z2264⟩,⟨(R u60 Z3006 60),(R (R Z6769 u68 68) u98 98),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4330,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),Z6214,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3261,(R Z6875 u68 68),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R Z7369 u64 64),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z4753 u14 14) u78 78),Z1111,Z1111⟩,⟨(R (R Z1865 u98 98) u104 104),Z5502,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2713 113),(R Z6478 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3830,(R (R Z7677 u64 64) u88 88),(R u103 Z333 103)⟩,⟨Z1322,(R Z4922 u79 79),Z1322,Z1322⟩,⟨Z2150,Z5739,Z2150,Z2150⟩,⟨(R u40 Z2843 40),Z6660,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z536,(R (R Z4143 u14 14) u78 78),Z7827,Z536⟩,⟨(R u60 Z1429 60),(R (R Z5098 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2306 45),Z6046,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3054 60),(R Z6811 u68 68),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4418,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6274,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3315 u124 124),Z7029,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R Z7508 u88 88),(R u65 Z128 65)⟩,⟨Z1149,(R Z4772 u79 79),Z1149,Z1149⟩,⟨(R u40 Z1925 40),(R Z5568 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2764,Z6516,Z2764,Z2764⟩⟩,⟨⟨Z365,Z3880,(R Z7704 u64 64),Z365⟩,⟨Z1354,Z4964,Z1354,Z1354⟩,⟨Z2212,Z5807,Z2212,Z2212⟩,⟨(R (R Z2889 u88 88) u104 104),Z6690,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z567,(R (R Z4167 u14 14) u78 78),(R Z7852 u64 64),Z567⟩,⟨(R u29 Z1470 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6102,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6832 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z924 84),Z4510,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5229 u79 79),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z6364 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3355,Z7212,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3708,(R (R Z7577 u64 64) u88 88),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),Z4838,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5633 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2783,(R Z6556 u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),(R Z4024 u106 106),(R Z7737 u98 98),(R u1 Z408 1)⟩,⟨Z1383,Z5015,Z1383,Z1383⟩,⟨Z2241,(R Z5968 u68 68),Z2241,Z2241⟩,⟨(R u60 Z2961 60),(R Z6745 u68 68),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z585,(R Z4202 u79 79),Z585,Z585⟩,⟨(R u93 Z1495 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6156,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3206,(R Z6852 u68 68),Z3206,Z3206⟩⟩,⟨⟨(R u84 Z969 84),Z4599,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,(R Z5262 u79 79),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z6404 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3488,(R Z7250 u98 98),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R Z7282 u64 64),(R u1 Z18 1)⟩,⟨Z988,(R Z4651 u106 106),Z988,Z988⟩,⟨(R u103 Z1796 103),(R Z5280 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),Z6416,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z257,Z3718,Z7603,Z257⟩,⟨Z1205,Z4857,Z1205,Z1205⟩,⟨(R u103 Z2023 103),Z5653,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2789,(R (R Z6566 u64 64) u98 98),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4050 u14 14) u78 78),(R Z7749 u98 98),(R u65 Z446 65)⟩,⟨Z1390,Z5027,Z1390,Z1390⟩,⟨(R u60 Z2248 60),(R (R Z5981 u68 68) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6753 u68 68),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4227 u79 79) u106 106),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1500,(R (R Z5143 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6182,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3232 u64 64),(R Z6864 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3555,(R Z7341 u88 88),Z35⟩,⟨(R u93 Z1077 93),(R (R Z4733 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R u84 Z2661 84),(R Z6452 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z300,Z3799,(R (R Z7648 u88 88) u98 98),Z300⟩,⟨(R u93 Z1292 93),(R (R Z4908 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 (R Z2052 u39 39) 40),Z5700,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z2822,Z6630,Z2822,Z2822⟩⟩,⟨⟨Z512,(R (R (R Z4122 u14 14) u78 78) u79 79),Z7778,Z512⟩,⟨Z1410,(R (R (R Z5071 u14 14) u78 78) u79 79),Z1410,Z1410⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6014 u68 68),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3038,(R Z6776 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z785 16),Z4356,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1556 29),(R (R Z5164 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6240,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3298,(R Z6889 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z7390,(R u1 Z90 1)⟩,⟨Z1127,(R (R Z4758 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨Z2731,(R Z6488 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z353,Z3861,(R Z7682 u88 88),Z353⟩,⟨Z1331,(R (R Z4930 u79 79) u106 106),Z1331,Z1331⟩,⟨Z2159,Z5757,Z2159,Z2159⟩,⟨(R u40 Z2852 40),(R Z6670 u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z548,(R (R Z4148 u14 14) u78 78),Z7835,Z548⟩,⟨Z1442,(R (R Z5104 u14 14) u78 78),Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R Z6062 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3062 60),(R (R (R Z6819 u68 68) u88 88) u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z883,Z4450,Z883,Z883⟩,⟨(R u16 Z1618 16),(R Z5208 u79 79),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2516 113),Z6284,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3320,(R Z7115 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z159,Z3645,(R Z7524 u98 98),Z159⟩,⟨Z1161,(R Z4783 u79 79),Z1161,Z1161⟩,⟨(R u40 Z1940 40),Z5598,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2772,(R Z6530 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z370 16),Z3885,Z7720,(R u16 Z370 16)⟩,⟨Z1359,Z4979,Z1359,Z1359⟩,⟨Z2219,(R Z5848 u106 106),Z2219,Z2219⟩,⟨(R u113 Z2921 113),(R Z6706 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4172 u14 14) u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1484 93),(R (R Z5123 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z6124 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6839 u68 68) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z934,Z4556,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5240 u79 79) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6378,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3417,(R Z7229 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z7286 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1030 84),(R Z4667 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1809 103),(R (R Z5293 u79 79) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),Z6428,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z3733,Z7625,Z277⟩,⟨Z1217,Z4864,Z1217,Z1217⟩,⟨(R (R u103 Z2027 103) u104 104),Z5658,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2796,Z6580,Z2796,Z2796⟩⟩,⟨⟨Z459,Z4062,(R (R Z7753 u64 64) u98 98),Z459⟩,⟨Z1394,Z5042,Z1394,Z1394⟩,⟨(R u60 Z2254 60),(R Z5986 u68 68),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2997 u106 106),(R Z6758 u68 68),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z4247 u79 79),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6192,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,(R (R Z6868 u64 64) u68 68),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R Z7353 u98 98),(R u1 Z39 1)⟩,⟨Z1091,Z4740,Z1091,Z1091⟩,⟨Z1832,Z5469,Z1832,Z1832⟩,⟨(R u84 Z2670 84),(R Z6460 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z321,Z3813,(R Z7658 u88 88),Z321⟩,⟨Z1307,(R (R Z4912 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u40 Z2056 40),Z5712,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u103 Z2829 103),Z6640,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z524,(R (R Z4132 u14 14) u78 78),(R Z7786 u64 64),Z524⟩,⟨Z1414,(R (R Z5090 u14 14) u78 78),Z1414,Z1414⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6022 u68 68),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3044,(R (R Z6796 u68 68) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z795 16),Z4370,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1566 29),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),(R Z6248 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3305,Z6952,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,(R Z7397 u64 64),(R u1 Z101 1)⟩,⟨Z1141,(R (R Z4763 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5533,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2749,(R Z6496 u98 98),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z358 16),Z3873,(R (R Z7686 u64 64) u88 88),(R u16 Z358 16)⟩,⟨Z1343,(R Z4935 u79 79),Z1343,Z1343⟩,⟨Z2189,(R Z5773 u106 106),Z2189,Z2189⟩,⟨(R Z2862 u64 64),Z6680,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4154 u14 14) u78 78),Z7843,(R Z560 u79 79)⟩,⟨(R u84 Z1450 84),(R (R Z5109 u14 14) u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),Z6074,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3072 60),(R (R Z6824 u68 68) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4470,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1639,(R (R Z5215 u79 79) u106 106),Z1639,Z1639⟩,⟨(R u113 Z2521 113),(R Z6292 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,Z7177,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3675,Z7559,(R Z165 u20 20)⟩,⟨Z1170,Z4811,Z1170,Z1170⟩,⟨(R (R Z1971 u98 98) u104 104),Z5606,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2776,(R Z6542 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z3980 u14 14) u78 78),Z7727,(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1369,Z4992,Z1369,Z1369⟩,⟨Z2225,Z5865,Z2225,Z2225⟩,⟨(R u113 Z2934 113),(R Z6712 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4176 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1488 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z6132 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3181 u64 64),(R (R Z6844 u68 68) u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4575,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1726,(R Z5248 u79 79),Z1726,Z1726⟩,⟨(R u113 Z2557 113),Z6388,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,(R Z7235 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z7318,(R u65 Z26 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4687,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u40 Z1819 40),(R Z5299 u79 79),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2616 113),Z6436,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z3756,(R Z7638 u88 88),Z289⟩,⟨(R Z1227 u20 20),(R Z4885 u106 106),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2043 40),Z5668,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2812 u39 39),Z6588,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z488,Z4084,(R Z7757 u98 98),Z488⟩,⟨Z1401,(R (R (R Z5061 u14 14) u78 78) u79 79),Z1401,Z1401⟩,⟨(R u60 Z2259 60),(R Z5994 u68 68),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3002 60),(R (R Z6763 u64 64) u68 68),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4316,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6206,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3258,(R Z6872 u68 68),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R Z7359 u98 98),(R u1 Z44 1)⟩,⟨Z1102,Z4749,Z1102,Z1102⟩,⟨(R u40 Z1836 40),(R Z5490 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2693 49),(R Z6472 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z329,Z3823,(R Z7671 u88 88),Z329⟩,⟨Z1316,(R (R Z4917 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u109 Z2128 109),(R Z5733 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),Z6654,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,(R (R Z4138 u14 14) u78 78),Z7823,Z531⟩,⟨(R u60 Z1423 60),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2301 45),Z6030,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3048 u124 124),(R (R Z6806 u68 68) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4384,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u93 Z1580 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6258,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3312 u124 124),Z6987,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7503 u88 88),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),(R Z4769 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5549,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2757,Z6510,Z2757,Z2757⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z3877,(R Z7694 u98 98),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1349,Z4955,Z1349,Z1349⟩,⟨Z2209,(R Z5798 u106 106),Z2209,Z2209⟩,⟨Z2877,Z6684,Z2877,Z2877⟩⟩,⟨⟨(R Z564 u79 79),(R (R (R Z4163 u14 14) u78 78) u106 106),(R Z7848 u64 64),(R Z564 u79 79)⟩,⟨(R Z1462 u124 124),(R (R Z5114 u14 14) u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),Z6090,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z6828 u64 64) u68 68) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4492,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1655 u80 80),(R Z5220 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),(R Z6356 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,(R Z7187 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3694,(R Z7567 u88 88),(R u1 Z206 1)⟩,⟨Z1193,Z4827,Z1193,Z1193⟩,⟨(R Z1975 u98 98),(R Z5618 u106 106),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2780,(R Z6550 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4012,(R Z7734 u98 98),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1380,Z5002,Z1380,Z1380⟩,⟨Z2236,(R Z5958 u68 68),Z2236,Z2236⟩,⟨(R u60 Z2950 60),(R (R Z6736 u68 68) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4186 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1492 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6148,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3196,(R Z6849 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z962,Z4587,Z962,Z962⟩,⟨Z1735,(R Z5256 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6396,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3469,Z7245,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3545,(R Z7331 u64 64),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z4716,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1823 40),(R Z5306 u79 79),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u60 Z2636 60),Z6444,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z296,Z3773,(R (R Z7642 u64 64) u88 88),Z296⟩,⟨Z1278,Z4899,Z1278,Z1278⟩,⟨(R u40 Z2047 40),(R Z5688 u106 106),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2818,Z6596,Z2818,Z2818⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4108,(R Z7763 u98 98),(R (R Z508 u78 78) u106 106)⟩,⟨Z1406,(R (R (R (R Z5066 u14 14) u78 78) u79 79) u106 106),Z1406,Z1406⟩,⟨Z2273,(R Z6006 u68 68),Z2273,Z2273⟩,⟨(R u60 Z3007 60),(R Z6770 u68 68),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z750,Z4334,Z750,Z750⟩,⟨(R u93 Z1535 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6216,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3263,(R Z6876 u68 68),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7381,(R u65 Z69 65)⟩,⟨Z1114,(R (R Z4754 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),Z5511,(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨(R u113 Z2714 113),(R Z6480 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3854,(R Z7678 u88 88),(R u103 Z336 103)⟩,⟨Z1323,(R Z4923 u79 79),Z1323,Z1323⟩,⟨Z2151,Z5742,Z2151,Z2151⟩,⟨Z2844,Z6662,Z2844,Z2844⟩⟩,⟨⟨Z541,(R (R Z4144 u14 14) u78 78),Z7830,Z541⟩,⟨(R u60 Z1432 60),(R (R Z5100 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2307 45),Z6050,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3055 60),(R Z6812 u68 68),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),Z6276,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3316 u124 124),(R Z7030 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R Z7509 u88 88),(R u65 Z129 65)⟩,⟨Z1154,(R Z4773 u79 79),Z1154,Z1154⟩,⟨(R u40 Z1927 40),Z5579,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2768,Z6518,Z2768,Z2768⟩⟩,⟨⟨(R u40 Z366 40),Z3881,Z7714,(R u40 Z366 40)⟩,⟨Z1355,Z4966,Z1355,Z1355⟩,⟨Z2214,Z5809,Z2214,Z2214⟩,⟨(R (R Z2890 u88 88) u104 104),Z6694,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z568,(R (R Z4168 u14 14) u78 78),Z568,Z568⟩,⟨(R u29 Z1473 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6106,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6834 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z925 84),Z4512,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5230 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6366,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7214 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3710,Z7581,(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z4840,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2019 103),(R Z5637 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2784,(R Z6558 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z420 1),Z4028,(R Z7738 u98 98),(R u1 Z420 1)⟩,⟨Z1384,Z5016,Z1384,Z1384⟩,⟨Z2242,(R Z5974 u68 68),Z2242,Z2242⟩,⟨(R u60 Z2962 60),(R Z6746 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z594,(R Z4209 u79 79),Z594,Z594⟩,⟨(R u93 Z1496 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6158,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,(R Z6853 u68 68),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z970 84),Z4608,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1787 u39 39),(R Z5264 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3489,(R Z7251 u98 98),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7283,(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R Z4654 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z1797 103),(R Z5281 u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2603 113),Z6422,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3719,(R Z7617 u64 64),Z263⟩,⟨Z1210,Z4858,Z1210,Z1210⟩,⟨(R (R u103 Z2024 103) u104 104),Z5654,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2791,(R (R Z6568 u64 64) u98 98),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4051 u14 14) u78 78),(R Z7750 u98 98),(R u65 Z447 65)⟩,⟨Z1391,(R Z5036 u106 106),Z1391,Z1391⟩,⟨Z2249,(R (R Z5982 u68 68) u88 88),Z2249,Z2249⟩,⟨(R Z2994 u124 124),(R (R Z6754 u68 68) u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4231 u79 79),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5144 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6184,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3233 u64 64),(R Z6865 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R (R Z7342 u64 64) u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z4734 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1829 40),Z5449,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u84 Z2664 84),(R (R Z6454 u88 88) u98 98),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z308,Z3800,(R (R Z7649 u88 88) u98 98),Z308⟩,⟨(R u93 Z1293 93),(R (R Z4909 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z5701,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u103 Z2823 103),Z6634,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z518,(R (R (R Z4123 u14 14) u78 78) u79 79),Z7779,Z518⟩,⟨Z1411,(R (R (R Z5072 u14 14) u78 78) u79 79),Z1411,Z1411⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6016 u68 68),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3041,(R Z6777 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z786 16),Z4362,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z6242,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,Z6927,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7391 u64 64),(R u1 Z91 1)⟩,⟨Z1131,(R (R Z4759 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u45 Z1879 45),Z5527,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,(R (R Z6490 u64 64) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z354,Z3864,(R Z7683 u88 88),Z354⟩,⟨Z1333,(R Z4931 u79 79),Z1333,Z1333⟩,⟨Z2160,(R Z5769 u106 106),Z2160,Z2160⟩,⟨Z2853,(R Z6672 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z554,(R (R Z4150 u14 14) u78 78),Z7840,Z554⟩,⟨(R u84 Z1444 84),(R (R Z5105 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2315 109),(R Z6064 u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3066 60),(R (R Z6820 u68 68) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z900,Z4454,Z900,Z900⟩,⟨(R u16 Z1620 16),(R Z5210 u79 79),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,(R Z7116 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3649,Z7547,(R Z162 u20 20)⟩,⟨Z1165,Z4804,Z1165,Z1165⟩,⟨Z1943,Z5599,Z1943,Z1943⟩,⟨Z2773,(R Z6532 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z3886,(R Z7722 u64 64),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1360,Z4980,Z1360,Z1360⟩,⟨Z2220,Z5856,Z2220,Z2220⟩,⟨(R u113 Z2927 113),(R Z6708 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z573,(R (R Z4173 u14 14) u78 78),Z573,Z573⟩,⟨(R u93 Z1485 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6126,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R (R Z6841 u68 68) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z936,(R Z4563 u106 106),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5242 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6382,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3422,(R Z7232 u88 88),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7287,(R u65 Z23 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z4668 u106 106),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u103 Z1810 103),(R (R Z5296 u79 79) u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2613 113),Z6430,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z3735,Z7630,Z283⟩,⟨Z1221,Z4871,Z1221,Z1221⟩,⟨(R (R u103 Z2028 103) u104 104),Z5659,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2802,Z6582,Z2802,Z2802⟩⟩,⟨⟨Z475,Z4070,(R Z7754 u98 98),Z475⟩,⟨Z1395,(R (R (R Z5058 u14 14) u78 78) u79 79),Z1395,Z1395⟩,⟨(R u60 Z2256 60),(R Z5988 u68 68),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6759 u68 68),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z618,(R Z4251 u79 79),Z618,Z618⟩,⟨(R u29 Z1507 29),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6194 u98 98),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3242,(R Z6869 u68 68),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R Z7355 u98 98),(R u1 Z41 1)⟩,⟨Z1095,Z4742,Z1095,Z1095⟩,⟨Z1833,(R Z5474 u106 106),Z1833,Z1833⟩,⟨(R u84 Z2673 84),(R Z6466 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z323 u39 39),Z3816,(R (R Z7659 u64 64) u88 88),(R Z323 u39 39)⟩,⟨Z1309,(R (R (R Z4914 u14 14) u78 78) u106 106),Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z5716,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2830 103),Z6644,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z525,(R (R Z4134 u14 14) u78 78),Z7788,Z525⟩,⟨Z1416,(R (R Z5091 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R Z6024 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,(R Z6797 u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u16 Z796 16),Z4374,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6252,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3306,(R Z6975 u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R Z7489 u88 88),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R (R Z4764 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5544 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z6498,Z2750,Z2750⟩⟩,⟨⟨Z359,Z3874,(R (R Z7687 u64 64) u88 88),Z359⟩,⟨Z1344,(R Z4936 u79 79),Z1344,Z1344⟩,⟨Z2197,Z5781,Z2197,Z2197⟩,⟨Z2867,Z6681,Z2867,Z2867⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4155 u14 14) u78 78),Z7844,(R Z561 u79 79)⟩,⟨Z1451,(R (R Z5110 u14 14) u78 78),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6078,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6825 u68 68) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4474,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1645,(R Z5216 u79 79),Z1645,Z1645⟩,⟨Z2522,Z6350,Z2522,Z2522⟩,⟨Z3335,Z7181,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3689,(R Z7560 u64 64),(R Z166 u20 20)⟩,⟨Z1172,Z4815,Z1172,Z1172⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5610 u106 106),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2777,(R Z6544 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z3984 u79 79),Z7730,(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1370,Z4993,Z1370,Z1370⟩,⟨Z2229,Z5879,Z2229,Z2229⟩,⟨(R u113 Z2939 113),(R (R Z6719 u68 68) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4182 u14 14) u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1489 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6134,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),(R (R Z6845 u68 68) u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4576,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1727,(R (R Z5251 u79 79) u106 106),Z1727,Z1727⟩,⟨(R Z2574 u98 98),Z6390,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3462,(R (R Z7237 u64 64) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R Z7320 u88 88),(R u65 Z27 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4691,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1820,(R Z5302 u79 79),Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z6438,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3763,(R Z7639 u88 88),Z292⟩,⟨Z1254,(R Z4887 u106 106),Z1254,Z1254⟩,⟨(R u40 Z2044 40),Z5670,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2815,Z6590,Z2815,Z2815⟩⟩,⟨⟨Z499,Z4088,(R (R Z7758 u64 64) u98 98),Z499⟩,⟨Z1403,(R (R (R Z5062 u14 14) u78 78) u79 79),Z1403,Z1403⟩,⟨(R u60 Z2261 60),(R Z5996 u68 68),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3004 60),(R Z6766 u68 68),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4318,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2467,Z6210,Z2467,Z2467⟩,⟨Z3259,(R (R Z6873 u64 64) u68 68),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7360 u98 98),(R u1 Z45 1)⟩,⟨Z1107,Z4750,Z1107,Z1107⟩,⟨(R u40 Z1837 40),Z5499,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2705,(R Z6474 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R u103 Z330 103),Z3825,(R Z7673 u88 88),(R u103 Z330 103)⟩,⟨Z1318,(R (R Z4919 u14 14) u78 78),Z1318,Z1318⟩,⟨(R Z2133 u106 106),(R Z5734 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2835,Z6656,Z2835,Z2835⟩⟩,⟨⟨Z532,(R (R Z4139 u14 14) u78 78),Z7824,Z532⟩,⟨Z1425,(R (R Z5096 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u45 Z2302 45),Z6034,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),(R (R Z6808 u68 68) u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4406,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3313 u124 124),(R (R Z7000 u64 64) u98 98),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7505 u88 88),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R Z4770 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),Z5550,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2762,Z6512,Z2762,Z2762⟩⟩,⟨⟨(R u40 Z363 40),Z3878,(R Z7695 u98 98),(R u40 Z363 40)⟩,⟨Z1352,(R Z4959 u106 106),Z1352,Z1352⟩,⟨Z2210,(R Z5800 u106 106),Z2210,Z2210⟩,⟨(R Z2887 u104 104),(R Z6685 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z565,(R (R (R Z4164 u14 14) u78 78) u106 106),Z7849,Z565⟩,⟨(R u29 Z1468 29),(R (R Z5115 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6094,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6829 u68 68) u98 98),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4494,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5224 u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6358,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,(R Z7203 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3696,(R Z7575 u88 88),(R u1 Z207 1)⟩,⟨(R Z1195 u88 88),(R Z4831 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5620,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2781,(R Z6552 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z4013,(R Z7735 u98 98),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1381,Z5008,Z1381,Z1381⟩,⟨Z2237,(R Z5962 u68 68),Z2237,Z2237⟩,⟨(R u60 Z2958 60),(R Z6742 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4187 u14 14) u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1493 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6150,Z2382,Z2382⟩,⟨Z3199,(R Z6850 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u84 Z967 84),Z4588,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1736,(R Z5257 u79 79),Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R Z6398 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3470,Z7246,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7332 u88 88),(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),Z4718,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u40 Z1824 40),(R Z5308 u79 79),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u60 Z2645 60),(R Z6446 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z297 u78 78),Z3774,(R (R Z7643 u88 88) u98 98),(R Z297 u78 78)⟩,⟨(R u93 Z1281 93),(R (R (R Z4904 u14 14) u78 78) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2048 40),Z5693,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u103 Z2819 103),(R Z6598 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z509 u106 106),Z4114,(R (R Z7767 u64 64) u98 98),(R Z509 u106 106)⟩,⟨Z1407,(R (R (R Z5067 u14 14) u78 78) u79 79),Z1407,Z1407⟩,⟨Z2275,(R Z6008 u68 68),Z2275,Z2275⟩,⟨(R u60 Z3009 60),(R Z6772 u68 68),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z782 16),Z4336,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1553,(R (R Z5160 u14 14) u78 78),Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6218,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3292,(R (R Z6877 u64 64) u68 68),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3593,(R Z7382 u64 64),(R (R Z87 u68 68) u98 98)⟩,⟨Z1117,(R (R Z4755 u14 14) u78 78),Z1117,Z1117⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5512,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u113 Z2719 113),(R Z6482 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3858,(R Z7679 u88 88),(R u103 Z342 103)⟩,⟨Z1327,(R Z4925 u79 79),Z1327,Z1327⟩,⟨Z2156,Z5746,Z2156,Z2156⟩,⟨(R u40 Z2846 40),Z6664,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z542,(R (R Z4145 u14 14) u78 78),(R Z7831 u64 64),Z542⟩,⟨(R Z1434 u20 20),(R (R Z5101 u14 14) u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2310 45),(R Z6054 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u60 Z3056 60),(R Z6815 u68 68),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5188 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2513 113),Z6278,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,Z7066,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z7510 u88 88),(R u65 Z130 65)⟩,⟨Z1155,(R Z4775 u79 79),Z1155,Z1155⟩,⟨(R u40 Z1928 40),Z5587,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2769,Z6520,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z367 16),Z3882,Z7715,(R u16 Z367 16)⟩,⟨Z1356,Z4968,Z1356,Z1356⟩,⟨Z2215,(R Z5839 u106 106),Z2215,Z2215⟩,⟨(R (R Z2891 u88 88) u104 104),Z6696,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z569,(R (R Z4169 u14 14) u78 78),Z569,Z569⟩,⟨(R u29 Z1475 29),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),Z6114,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6836 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,(R Z4527 u106 106),Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5233 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6368,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3713,Z7585,(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),Z4848,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2020 103),Z5638,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2785,(R Z6560 u98 98),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z4036,(R Z7739 u98 98),(R u65 Z434 65)⟩,⟨Z1385,Z5019,Z1385,Z1385⟩,⟨Z2243,(R Z5976 u68 68),Z2243,Z2243⟩,⟨Z2965,(R Z6748 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z595,(R Z4210 u79 79),Z595,Z595⟩,⟨(R u93 Z1497 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6162,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3208,(R Z6854 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u84 Z971 84),Z4615,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1788 u39 39),(R Z5266 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),(R Z6410 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3491,(R Z7254 u98 98),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38420 ok38420)
