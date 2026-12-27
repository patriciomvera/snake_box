import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s25487 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963856087936163868) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 810740298346299432) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 8707800042780114944038) (lf 1630279) (lf 1630279)) (lf 7449976939)) (node (node (lf 4899086345) (lf 1135007169977540662) (lf 4899086345) (lf 4899086345)) (node (lf 1071952929991475342) (lf 1135002771931267118) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114897932) (lf 9076870055333542608976) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577880247)) (node (node (lf 5435957261) (lf 864785690750451728) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 7674593206973476683784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1098999269854691476) (lf 3359007)) (node (node (lf 14832345229) (lf 810733701276532764) (lf 14832345229) (lf 14832345229)) (node (lf 4094074909) (lf 7674674275065304383502) (lf 4094074909) (lf 4094074909)) (lf 1876163) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 86867861594142) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 6641611587432091074604) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874311) (lf 8707800052675719594040) (lf 57729796874311) (lf 57729796874311)) (lf 139104127590605)) (node (node (lf 11476770955) (lf 1135017070347386952) (lf 11476770955) (lf 11476770955)) (node (lf 368681) (lf 900819987475267638) (lf 368681) (lf 368681)) (lf 16040730823) (lf 14020088513050675347548)) (node (node (lf 12147925139) (lf 918833285130780688) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 7674737322161552801800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135804116164759) (lf 3424565)) (node (node (lf 1573022) (lf 7895963155152276619294) (lf 1573022) (lf 1573022)) (node (lf 4362592311) (lf 9002947938064399990804) (lf 4362592311) (lf 4362592311)) (lf 7315693637) (lf 3473789))) (node (node (node (lf 10000375941) (lf 963864884029186092) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 9297978762848117375020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 9002902928456405270596) (lf 128106595147913) (lf 128106595147913)) (lf 16040911023)) (node (node (lf 112710479093893) (lf 774704900767711248) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 1135024762163822678) (lf 16308953267) (lf 16308953267)) (lf 53331750395921) (lf 17249050817)) (node (node (lf 100615985488007) (lf 963880277192015888) (lf 100615985488007) (lf 100615985488007)) (node (lf 466985) (lf 1152999579327774732) (lf 466985) (lf 466985)) (lf 1810643) (lf 3293509)) (node (node (lf 99517413499013) (lf 7896017198347805163550) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1153029266813255702) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 98966985670672))) (node (node (node (lf 4765048839) (lf 1135014320159031342) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674252) (lf 7084369475098456277038) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679563) (lf 9076734941847163109446) (lf 1679563) (lf 1679563)) (lf 8389566579)) (node (node (lf 81604190059559036492267526) (lf 918821190502694928) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103916265447589) (lf 972854494452875272) (lf 103916265447589) (lf 103916265447589)) (lf 16443449555) (lf 3326217)) (node (node (lf 153935386148872) (lf 9297915703657241051164) (lf 153935386148872) (lf 153935386148872)) (node (lf 417835) (lf 7674737324360576057356) (lf 417835) (lf 417835)) (lf 14832738461) (lf 3473751)) (node (node (lf 100617059360903) (lf 6420241649148895789096) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 7674737337554715590692) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 138546787147792)))) (node (node (node (node (lf 1204357) (lf 1134992876326379548) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 9297978760649094119464) (lf 7046766629) (lf 7046766629)) (node (lf 14430052551) (lf 140751985229862) (lf 14430052551) (lf 14430052551)) (lf 16040943819)) (node (node (lf 110512261111943) (lf 963875879145463872) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154485289) (lf 819754094670823476) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323533) (lf 1108015265201700972) (lf 130306155323533) (lf 130306155323533)) (lf 16577650871)) (node (node (lf 12013707411) (lf 94564442800144) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 7305739390291907379208) (lf 105015777091751) (lf 105015777091751)) (lf 1761367) (lf 3178789)) (node (node (lf 10551816850382935736334) (lf 900805693824106524) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107741) (lf 8707800029585975410702) (lf 8389107741) (lf 8389107741)) (lf 1892515) (lf 3309943))) (node (node (node (lf 2483101701) (lf 918826688060915747) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468516) (lf 7895990184446622285868) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120437257) (lf 1098997068683182136) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930598604)) (node (node (lf 7453250302387237781643) (lf 112163273048140) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362412049) (lf 1135007169977778230) (lf 4362412049) (lf 4362412049)) (lf 13624729743) (lf 114852565098911132447113276)) (node (node (lf 12147925125) (lf 864791188308672528) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 972891877848776712) (lf 1515577) (lf 1515577)) (lf 1108004270019068054) (lf 3522871)) (node (node (lf 1351843) (lf 6641602572536254922782) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 9076861015148939018260) (lf 4228309023) (lf 4228309023)) (lf 6778560549) (lf 112163272884259))) (node (node (node (lf 13221666949) (lf 1135001675037114412) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 900814489917128748) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906181) (lf 9002947964452679057476) (lf 128107668906181) (lf 128107668906181)) (lf 909393)) (node (node (lf 918820095354028164) (lf 864776894657298448) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638464533) (lf 936838892849070116) (lf 31339638464533) (lf 31339638464533)) (lf 5436416017) (lf 3318163)) (node (node (lf 819742003734659206) (lf 112156629106704) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288703145) (lf 8707529812508821061644) (lf 106115288703145) (lf 106115288703145)) (lf 120960373571738) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 819742000042917918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 9002947939163911618582) (lf 17248559295) (lf 17248559295)) (lf 7449927719) (lf 105564055535632))) (node (node (node (lf 13355786375) (lf 864790088998453300) (lf 13355786375) (lf 13355786375)) (node (lf 3154468903) (lf 9297978763947629002798) (lf 3154468903) (lf 3154468903)) (node (lf 1663115) (lf 9076861042636729712710) (lf 1663115) (lf 1663115)) (lf 139104664576181)) (node (node (lf 10671480971) (lf 774711497837576208) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 972855593964519432) (lf 134702322458773) (lf 134702322458773)) (lf 16443400341) (lf 3244303)) (node (node (lf 1286299) (lf 7527046286976412385308) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 1062968268711362572) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3318163)) (node (node (lf 8486322024707362447522) (lf 7527046293573482151976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940561512800755778) (lf 8781587017975575740452) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 860261) (lf 774708756574732316)))) (node (node (node (node (lf 1204359) (lf 810737553727979550) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 7527172394363048755240) (lf 7046766601) (lf 7046766601)) (node (lf 127007083520135) (lf 7305793459875714990136) (lf 127007083520135) (lf 127007083520135)) (lf 8389501035)) (node (node (lf 900812293645844612) (lf 1135012670153392192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362461225) (lf 900818887963639860) (lf 4362461225) (lf 4362461225)) (node (lf 8707854109071898132676) (lf 9076861061328427384936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913337)) (node (node (lf 7748434236364146507923) (lf 864786790262095888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8707691939896383438856) (lf 100617327796375) (lf 100617327796375)) (lf 12618104422856248672278) (lf 3326245)) (node (node (lf 86441664369572064459407374) (lf 9298077833243826683932) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 1153052356020912142) (lf 16980123837) (lf 16980123837)) (lf 1990851) (lf 3449251))) (node (node (node (lf 4630618117) (lf 1134999476013858856) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 7084360466799689891884) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023240) (lf 8781713129760258621496) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 9298226494919463764140)) (node (node (lf 42333143965709) (lf 117654187327555) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 963875879816708160) (lf 1466419) (lf 1466419)) (lf 114362766901390) (lf 1153060609204125884)) (node (node (lf 5838725143) (lf 100062001020944) (lf 5838725143) (lf 5838725143)) (node (lf 4362543159) (lf 9076734907762302648328) (lf 4362543159) (lf 4362543159)) (lf 14564376776) (lf 3375425)) (node (node (lf 1351717) (lf 774706003769131038) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 7674674279463350894614) (lf 12953575583) (lf 12953575583)) (lf 15638241445) (lf 86865915133968))) (node (node (node (lf 1543577607) (lf 900827139535339566) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 963864884700430380) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 140751985475652) (lf 128107132035209) (lf 128107132035209)) (lf 1657385143260479568)) (node (node (lf 918828892453707908) (lf 85768349646864) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 140750642249755) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1728595) (lf 3449251)) (node (node (lf 963870386419851398) (lf 138546787385360) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532881064) (lf 8707601870102859120652) (lf 105565532881064) (lf 105565532881064)) (lf 6510321693) (lf 3457353)) (node (node (lf 88859811084653856798556166) (lf 900806793335734302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248559289) (lf 6789149506826970382372) (lf 17248559289) (lf 17248559289)) (lf 16040927463) (lf 112163272884240))) (node (node (node (lf 11208417415) (lf 963869287243235380) (lf 11208417415) (lf 11208417415)) (node (lf 7449468943) (lf 9298023799943902789678) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 140751985573968) (lf 44535388872717) (lf 44535388872717)) (lf 16980549813)) (node (node (lf 11745222791) (lf 900812289282998288) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 7674512142180183867400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443449541) (lf 3277079)) (node (node (lf 1286173) (lf 6715398554930970476572) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 9076861010750892507148) (lf 1400987) (lf 1400987)) (lf 1585320401457348688) (lf 3473761)) (node (node (lf 1384489) (lf 7084333443002902364200) (lf 1384489) (lf 1384489)) (node (lf 11953940561512599404548) (lf 9076861023945032040484) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 128108608430249) (lf 810733699330375708)))) (node (node (node (node (lf 1335435) (lf 900806791725080606) (lf 1335435) (lf 1335435)) (node (lf 101716168335497) (lf 9298077839840896450600) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 7674737348549831868472) (lf 1646665) (lf 1646665)) (lf 68726792233005)) (node (node (lf 1138699) (lf 963880277192015939) (lf 1138699) (lf 1138699)) (node (lf 532527) (lf 963869282746941492) (lf 532527) (lf 532527)) (lf 8707854109071898083468) (lf 206716105719864)) (node (node (lf 3557007381) (lf 95663954444304) (lf 3557007381) (lf 3557007381)) (node (lf 135802505322663) (lf 7674728314962298044424) (lf 135802505322663) (lf 135802505322663)) (lf 135804250415303) (lf 3309863)) (node (node (lf 12953313437) (lf 6346436652957855711262) (lf 12953313437) (lf 12953313437)) (node (lf 12684992669) (lf 7674584206371291693076) (lf 12684992669) (lf 12684992669)) (lf 7852597349) (lf 3375485))) (node (node (node (lf 9463472261) (lf 864785690951942188) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 9297969755648862617644) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1153055657374416952) (lf 128107132035271) (lf 128107132035271)) (lf 16040943791)) (node (node (lf 95118293049483) (lf 138546787385411) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 963880277863219272) (lf 12282405043) (lf 12282405043)) (lf 1712209) (lf 17249001663)) (node (node (lf 84023517546408279781031942) (lf 963875879145439248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543157) (lf 1153049057083326472) (lf 4362543157) (lf 4362543157)) (lf 761883) (lf 3522881)) (node (node (lf 95119098552453) (lf 7895990176750040891422) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564855) (lf 9002839852772854530070) (lf 1564855) (lf 1564855)) (lf 16443547845) (lf 94562496643088))) (node (node (node (lf 2617368583) (lf 95663954444323) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 7527082325669036064814) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 972891882009526342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880243)) (node (node (lf 17043571204103) (lf 783713199668314128) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025331) (lf 1108015261108060268) (lf 134702591025331) (lf 134702591025331)) (lf 1728659) (lf 3383707)) (node (node (lf 3825377289) (lf 9297870667660967264284) (lf 3825377289) (lf 3825377289)) (node (lf 1007677) (lf 8707691942095406694412) (lf 1007677) (lf 1007677)) (lf 1810637) (lf 3490125)) (node (node (lf 96218610196615) (lf 9298077834343338311710) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 7674674287159932289060) (lf 581699) (lf 581699)) (lf 16577847527) (lf 10939531280))) (node (node (node (lf 1122313) (lf 1135006073083625524) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 918829987938271278) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 8781713142954398154832) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986798647)) (node (node (lf 1140973581) (lf 1134999473395925008) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 972859992011096072) (lf 31339772698647) (lf 31339772698647)) (lf 16443482261) (lf 3391773)) (node (node (lf 10478164998020038606860) (lf 783712103512260636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 972858892902105102) (lf 4362575917) (lf 4362575917)) (lf 106994141370981130044981282) (lf 3195235)) (node (node (lf 3825541159) (lf 9297942731852075089960) (lf 3825541159) (lf 3825541159)) (node (lf 125907571875973) (lf 1153022670817132582) (lf 125907571875973) (lf 125907571875973)) (lf 1049465172316979368) (lf 900805692213452828))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963877533110681628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 7527091329569755938856) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736542807803314182) (lf 8781587019075087368230) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040960235)) (node (node (lf 40134926016521) (lf 900825483422752832) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664260750) (lf 7084369478396991160372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 9076897076931306881104) (lf 112713566560397) (lf 112713566560397)) (lf 135805995245751)) (node (node (lf 5435957257) (lf 900814488306286608) (lf 5435957257) (lf 5435957257)) (node (lf 93696104703966975552176150) (lf 8560036922513145774088) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1098997070428668052) (lf 3408159)) (node (node (lf 121506572181645) (lf 7527091322972686172188) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107765) (lf 972878684111699982) (lf 8389107765) (lf 8389107765)) (lf 1876131) (lf 3482023))) (node (node (node (lf 1089541) (lf 1134993975838007326) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 6715398563727063498796) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 8781587028970692018232) (lf 44535120453641) (lf 44535120453641)) (lf 139104127590573)) (node (node (lf 13624254603) (lf 963882476215304259) (lf 13624254603) (lf 13624254603)) (node (lf 4362444817) (lf 9298077847537477845046) (lf 4362444817) (lf 4362444817)) (lf 14027382927) (lf 14020088513050675347516)) (node (node (lf 99516339626117) (lf 963869282075574288) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 972886380290555912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135804116066455) (lf 3359031)) (node (node (lf 1573020) (lf 756691605259616286) (lf 1573020) (lf 1573020)) (node (lf 4362592303) (lf 1153035863748902932) (lf 4362592303) (lf 4362592303)) (lf 7315693605) (lf 3506557))) (node (node (node (lf 11074117765) (lf 94568939520044) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7527136367765052981292) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 972891881875308612) (lf 119311039013061) (lf 119311039013061)) (lf 1958063)) (node (node (lf 112711552835717) (lf 783712100156669968) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 828740405016592398) (lf 16308920467) (lf 16308920467)) (lf 5436448785) (lf 17249042624)) (node (node (lf 118208171532423) (lf 109957605818384) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 6051198665889813790732) (lf 106115288719541) (lf 106115288719541)) (lf 1810635) (lf 3342661)) (node (node (lf 125906229502117) (lf 810734800788160542) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 972891878788300822) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274567) (lf 98960543219728))) (node (node (node (lf 9597689991) (lf 819754099167117364) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 7527091332868290822190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 1153035867104346182) (lf 15772262603) (lf 15772262603)) (lf 8389566517)) (node (node (lf 9961448974183116652550) (lf 963857187447488528) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447573) (lf 1152998479547695112) (lf 103916265447573) (lf 103916265447573)) (lf 14564352149) (lf 3522827)) (node (node (lf 237595) (lf 6420241642551826022428) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 8560226075896518934540) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16980353181) (lf 3539287)) (node (node (lf 127005875364007) (lf 6641602578033813061672) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 972891879727824932) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 138551552344080)))) (node (node (node (node (lf 1335429) (lf 1135014318951071772) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 7527136365566029725736) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 1153049059096592422) (lf 15503794375) (lf 15503794375)) (lf 16040943787)) (node (node (lf 110512261111941) (lf 105564055797824) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362461229) (lf 7527136372163099492404) (lf 4362461229) (lf 4362461229)) (node (lf 121509793800333) (lf 140753327816812) (lf 121509793800333) (lf 121509793800333)) (lf 135805189939383)) (node (node (lf 14161191059) (lf 1135001672419213328) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 7674674271766769500168) (lf 101717107859607) (lf 101717107859607)) (lf 65426780905495) (lf 3195173)) (node (node (lf 10551960965571011592206) (lf 9298059818845317169180) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 1153035863346249742) (lf 12953559221) (lf 12953559221)) (lf 1990891) (lf 3375481))) (node (node (node (lf 4630585349) (lf 918826688061136936) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 783720899605282860) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 1108004267937939512) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413930598572)) (node (node (lf 1155085) (lf 1135019264605519939) (lf 1155085) (lf 1155085)) (node (lf 532521) (lf 900825485033406528) (lf 532521) (lf 532521)) (lf 16040681615) (lf 141304224719085)) (node (node (lf 810733704834072708) (lf 900819985864507408) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 8560226073697495678984) (lf 35737953558581) (lf 35737953558581)) (lf 1108004270018969750) (lf 3359035)) (node (node (lf 1368227) (lf 6715389548831227346974) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 1153055654958497812) (lf 4228243487) (lf 4228243487)) (lf 15906709733) (lf 89620666875920))) (node (node (node (lf 13221798021) (lf 1135014320024813612) (lf 13221798021) (lf 13221798021)) (node (lf 7315234829) (lf 7896125292435443646508) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 9076734940747651481668) (lf 128106595131529) (lf 128106595131529)) (lf 893033)) (node (node (lf 918828891447050372) (lf 900805692213133328) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 882806690289319992) (lf 64325255864357) (lf 64325255864357)) (lf 6510223377) (lf 3326211)) (node (node (lf 963857191810515078) (lf 1135019264605519888) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565532897460) (lf 7674521151578461880332) (lf 105565532897460) (lf 105565532897460)) (lf 1810525) (lf 3260743)) (node (node (lf 1368103) (lf 9297978755151535980574) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 1153035863883120662) (lf 12953559225) (lf 12953559225)) (lf 7986798663) (lf 105557613084688))) (node (node (node (lf 10134610055) (lf 918833290969448500) (lf 10134610055) (lf 10134610055)) (node (lf 3154468879) (lf 7527136368864564609070) (lf 3154468879) (lf 3154468879)) (node (lf 15772246155) (lf 1062968273274765392) (lf 15772246155) (lf 15772246155)) (lf 16443662517)) (node (node (lf 11745222795) (lf 783718697226534928) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 1152999579059339272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832836805) (lf 3178773)) (node (node (lf 1302683) (lf 774704904257503260) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 1071975467966119948) (lf 1564851) (lf 1564851)) (lf 1585320401457348688) (lf 3375457)) (node (node (lf 8486285992611741450374) (lf 774711501327269928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953832472922519257092) (lf 9002947946860493013028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 860233) (lf 878296495806578716)))) (node (node (node (node (lf 1335431) (lf 810734798842003486) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 900812290893873192) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 7674728341350577111096) (lf 15503909063) (lf 15503909063)) (lf 8389501005)) (node (node (lf 900812293645844612) (lf 1135012667535679552) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154452497) (lf 7896125296833490157620) (lf 3154452497) (lf 3154452497)) (node (lf 8117504253868195217548) (lf 9076870070726705397868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986815033)) (node (node (lf 1220629) (lf 900815587817930768) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 8781478916191355863048) (lf 135801968418983) (lf 135801968418983)) (lf 12618104422856248573974) (lf 3162407)) (node (node (lf 10671546511) (lf 963856088607408156) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 7674521155976508391444) (lf 12685058221) (lf 12685058221)) (lf 1990819) (lf 3539321))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 7527082324569524437036) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077006856) (lf 9003074058645175894072) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1135037413527748780)) (node (node (lf 42334217707533) (lf 1135024764781297750) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691421747) (lf 9298122889031309770816) (lf 3691421747) (lf 3691421747)) (lf 130855844003982) (lf 1153060608667254972)) (node (node (lf 5838659591) (lf 1135007169977434128) (lf 5838659591) (lf 5838659591)) (node (lf 3825655849) (lf 1153035862943596552) (lf 3825655849) (lf 3825655849)) (lf 778333) (lf 3408193)) (node (node (lf 88255274378863047984037892) (lf 9297933719155262193694) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 972878684648570902) (lf 1581247) (lf 1581247)) (lf 16443613413) (lf 107212987154448))) (node (node (node (lf 2617319431) (lf 918829986596020270) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 9298122878036193493036) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 1153049061109858372) (lf 128107668906121) (lf 128107668906121)) (lf 7986913395)) (node (node (lf 1171471) (lf 1134992876326060048) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 140750642700356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5839151123) (lf 3482023)) (node (node (lf 1543675913) (lf 6346391615862070296604) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 1153011673955860492) (lf 516157) (lf 516157)) (lf 8389369933) (lf 3539273)) (node (node (lf 88859811120682653817520134) (lf 9298059819944828796958) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 7674593222366639472676) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16577798375) (lf 117653515821072))) (node (node (node (lf 13355901063) (lf 98966986031156) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 7896107279136445759534) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 8707908152260916215888) (lf 59928820162573) (lf 59928820162573)) (lf 16443547829)) (node (node (lf 11745353871) (lf 918826688060915728) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 972858892499451912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14564237461) (lf 3424537)) (node (node (lf 10478020865789331144716) (lf 7084333436405832597532) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855787295240175770) (lf 1153051256375050252) (lf 855787295240175770) (lf 855787295240175770)) (lf 193520556818512) (lf 3490145)) (node (node (lf 2751782949) (lf 7379481348182792060968) (lf 2751782949) (lf 2751782949)) (node (lf 13758963909) (lf 1153055656032239652) (lf 13758963909) (lf 13758963909)) (lf 128108474212521) (lf 819740898585133084)))) (node (node (node (node (lf 1597579) (lf 900827138461597726) (lf 1597579) (lf 1597579)) (node (lf 128105521160359) (lf 963862685677174824) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 8560181064089500958776) (lf 44535120453701) (lf 44535120453701)) (lf 139104127639757)) (node (node (lf 1006739467) (lf 109957605818403) (lf 1006739467) (lf 1006739467)) (node (lf 385041) (lf 9298122882434240004148) (lf 385041) (lf 385041)) (lf 14027415751) (lf 206715971502136)) (node (node (lf 10182836931262867980292) (lf 1135002771930857488) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968320663) (lf 972885280778911752) (lf 135801968320663) (lf 135801968320663)) (lf 119311441649815) (lf 3326247)) (node (node (lf 12886196380) (lf 6715371534432717832222) (lf 12886196380) (lf 12886196380)) (node (lf 16980091053) (lf 7674674278363839266836) (lf 16980091053) (lf 16980091053)) (lf 7047258181) (lf 3391869))) (node (node (node (lf 10000343173) (lf 918828887084204067) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 7527091331768779194412) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 7674737355146901635140) (lf 114912455614601) (lf 114912455614601)) (lf 16040943791)) (node (node (lf 112710479093899) (lf 138551552344160) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 1135017065582428232) (lf 12148170899) (lf 12148170899)) (lf 53331750395977) (lf 17181884606)) (node (node (lf 100615985488019) (lf 105559559241744) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 9076861008551869251592) (lf 3825639465) (lf 3825639465)) (lf 778315) (lf 3547567)) (node (node (lf 125905692598437) (lf 783713203023888414) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 1153022669743390742) (lf 12819226783) (lf 12819226783)) (lf 16443547813) (lf 95668450738192))) (node (node (node (lf 4764852231) (lf 95663954616366) (lf 4764852231) (lf 4764852231)) (node (lf 846771849111306380) (lf 7896017207143898185774) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 8560226107782356140102) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16309182643)) (node (node (lf 25840603766799) (lf 810734797835190288) (lf 25840603766799) (lf 25840603766799)) (node (lf 99517816152213) (lf 5239505895649074839560) (lf 99517816152213) (lf 99517816152213)) (lf 16309215443) (lf 3178761)) (node (node (lf 1261038683465875464) (lf 7379454319987958022172) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 516147) (lf 8781478918390379118604) (lf 516147) (lf 516147)) (lf 2072797) (lf 3359063)) (node (node (lf 127005338443943) (lf 963857188119035934) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 8560118002699601379364) (lf 614467) (lf 614467)) (lf 16040911047) (lf 6442999824))) (node (node (node (lf 1140924423) (lf 1135006070465912884) (lf 1140924423) (lf 1140924423)) (node (lf 131403384938639) (lf 9298077843139431333934) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 9003074071839315427408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7986667575)) (node (node (lf 1140973577) (lf 783720896249823248) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508519) (lf 7674584199774221926408) (lf 65424767508519) (lf 65424767508519)) (lf 16443285653) (lf 3440925)) (node (node (lf 10537312397) (lf 9297942725255005323292) (lf 10537312397) (lf 10537312397)) (node (lf 4362575901) (lf 6789077437138304417806) (lf 4362575901) (lf 4362575901)) (lf 1892581) (lf 3309923)) (node (node (lf 2751782921) (lf 7379508369780556333096) (lf 2751782921) (lf 2751782921)) (node (lf 15369609413) (lf 7674728331454972461094) (lf 15369609413) (lf 15369609413)) (lf 1049465172316979368) (lf 900827138327379996))))) (node (node (node (node (node (lf 1106053) (lf 85768349966364) (lf 1106053) (lf 1106053)) (node (lf 3825541157) (lf 7896026211044618059816) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 9002947947960004640806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726091)) (node (node (lf 4899282953) (lf 918839882200645667) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176664227982) (lf 7527091336166825705524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 1153055658985029712) (lf 114912724033677) (lf 114912724033677)) (lf 16577781975)) (node (node (lf 1543675923) (lf 918828887084204048) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 1153012773199069192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1098999269451923604) (lf 3440927)) (node (node (lf 8117414155484147122316) (lf 819740900531290140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 972891878251429902) (lf 4094009373) (lf 4094009373)) (lf 1925351) (lf 3309941))) (node (node (node (lf 872488965) (lf 774711505823563816) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 7084333445201925619756) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 9002947957855609290808) (lf 57729259986953) (lf 57729259986953)) (lf 130307497500845)) (node (node (lf 11476787339) (lf 963882483530252364) (lf 11476787339) (lf 11476787339)) (node (lf 532525) (lf 963870382258569270) (lf 532525) (lf 532525)) (lf 16040730767) (lf 14020088513050675216444)) (node (node (lf 10537312389) (lf 98962489376784) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8560181037701221892104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108004270019068102) (lf 3408183)) (node (node (lf 303139) (lf 9297915704756752678942) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 140751985082388) (lf 4362592287) (lf 4362592287)) (lf 7852564549) (lf 3539325))) (node (node (node (lf 13221601413) (lf 94564442988588) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 7896071249239915102252) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 8560226106682844512324) (lf 128107132035269) (lf 128107132035269)) (lf 909421)) (node (node (lf 112711552966797) (lf 810733698323546128) (lf 112711552966797) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 140747891392526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510223433) (lf 3162371)) (node (node (lf 118209782210711) (lf 1135017065582231568) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974313) (lf 6789068428839538032652) (lf 101717107974313) (lf 101717107974313)) (lf 1728715) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 9297969747952281223198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575609) (lf 8707800033984021921814) (lf 12953575609) (lf 12953575609)) (lf 7047274535) (lf 107214463729680))) (node (node (node (lf 10134560903) (lf 819754092724666420) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 7896026214343152943150) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 1044953874094161990) (lf 13758980235) (lf 13758980235)) (lf 13724936101522781798452)) (node (node (lf 9961448981879765196806) (lf 86867861291024) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101716973625493) (lf 6789041405042750504968) (lf 101716973625493) (lf 101716973625493)) (lf 16443400389) (lf 3178765)) (node (node (lf 253979) (lf 6641602571436743295004) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 8707800028486463782924) (lf 1564861) (lf 1564861)) (lf 6510338135) (lf 3359067)) (node (node (lf 127005338427527) (lf 6715389554328785485864) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 8560226089090658467876) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 711654507528044572)))) (node (node (node (node (lf 1597573) (lf 756691603313459230) (lf 1597573) (lf 1597573)) (node (lf 3825541129) (lf 864783493874843688) (lf 3825541129) (lf 3825541129)) (node (lf 13490512007) (lf 9076861025044543668262) (lf 13490512007) (lf 13490512007)) (lf 1071986469458493610)) (node (node (lf 92368171745412) (lf 105559559266368) (lf 92368171745412) (lf 92368171745412)) (node (lf 3154485265) (lf 864790090944610356) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 1108019663248212084) (lf 130305886822541) (lf 130305886822541)) (lf 1112522164304265398)) (node (node (lf 12013723795) (lf 810743593928343568) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 972878683709046792) (lf 135802102669479) (lf 135802102669479)) (lf 12618104422856248672326) (lf 3260709)) (node (node (lf 10551960982613777399830) (lf 7896125283639350624284) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 140751985033230) (lf 12953559213) (lf 12953559213)) (lf 1925315) (lf 3408249))) (node (node (node (lf 1409392645) (lf 918841537642201128) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 9297942734051098345516) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874249) (lf 8781695115361749106744) (lf 57729796874249) (lf 57729796874249)) (lf 1067481769849749676)) (node (node (lf 15944059559947) (lf 1135019269370642508) (lf 15944059559947) (lf 15944059559947)) (node (lf 335889) (lf 7896125303430559924288) (lf 335889) (lf 335889)) (lf 16040648847) (lf 141304224653533)) (node (node (lf 1237015) (lf 918834384642424848) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 8707800026287440527368) (lf 3825655861) (lf 3825655861)) (lf 1108003719927611542) (lf 3391803)) (node (node (lf 1400995) (lf 7527046288075924013086) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 7674584207470803320854) (lf 12953575607) (lf 12953575607)) (lf 16443580645) (lf 85766403489808))) (node (node (node (lf 1105927) (lf 864786796906020910) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 918828888426643500) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 1153035866970128452) (lf 128107668971721) (lf 128107668971721)) (lf 893009)) (node (node (lf 918828892453707914) (lf 918820090991050768) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987297813) (lf 936849887965347896) (lf 64324987297813) (lf 64324987297813)) (lf 14027432137) (lf 3350935)) (node (node (lf 963870386419851410) (lf 117654187327504) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717040857256) (lf 972859992279531532) (lf 101717040857256) (lf 101717040857256)) (lf 6510321741) (lf 3293511)) (node (node (lf 30239724216359) (lf 7527136360068471586846) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197728441) (lf 140751985098774) (lf 141300197728441) (lf 141300197728441)) (lf 7986798631) (lf 109964249595920))) (node (node (node (lf 11208351879) (lf 918833285130903604) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 7896071250339426730030) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 1071975472529522768) (lf 1679437) (lf 1679437)) (lf 16980549861)) (node (node (lf 96217938911367) (lf 810740295393411088) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 6051198663690790535176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16443482329) (lf 3277077)) (node (node (lf 1269907) (lf 9297933718055750565916) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 140751985016844) (lf 1564843) (lf 1564843)) (lf 1585320401457348688) (lf 3408225)) (node (node (lf 8486322021408760414342) (lf 9297933724652820332584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 9076734923155465437220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 860201) (lf 783712101566103580)))) (node (node (node (node (lf 1597575) (lf 819741998096760862) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 9298059825442386935848) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430036103) (lf 972885284000137272) (lf 14430036103) (lf 14430036103)) (lf 8389500973)) (node (node (lf 109962438189190) (lf 918844280247222339) (lf 109962438189190) (lf 109962438189190)) (node (lf 385065) (lf 918833286473154612) (lf 385065) (lf 385065)) (node (lf 8707854109071898132620) (lf 9076897092324469669996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7852597305)) (node (node (lf 1946329107) (lf 918829986595848208) (lf 1946329107) (lf 1946329107)) (node (lf 135801968418967) (lf 1153022668803866632) (lf 135801968418967) (lf 135801968418967)) (lf 119311441748167) (lf 3211559)) (node (node (lf 12819095703) (lf 9298122869240100470812) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 972859992816402452) (lf 12685058205) (lf 12685058205)) (lf 8929278100447367282850) (lf 3187075))) (node (node (node (lf 4630683653) (lf 810742495423397932) (lf 4630683653) (lf 4630683653)) (node (lf 3154468875) (lf 7896017206044386557996) (lf 3154468875) (lf 3154468875)) (node (lf 119310502125765) (lf 9076861034940148318264) (lf 119310502125765) (lf 119310502125765)) (lf 1957999)) (node (node (lf 42334217805837) (lf 1135024762163740739) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691405331) (lf 1135012667535917120) (lf 3691405331) (lf 3691405331)) (lf 130855843971214) (lf 1139544861982818492)) (node (node (lf 5838921751) (lf 900825483422728208) (lf 5838921751) (lf 5838921751)) (node (lf 466999) (lf 1044953869933412360) (lf 466999) (lf 466999)) (lf 761939) (lf 3440961)) (node (node (lf 88255274414891845003001860) (lf 6641611579735509680158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 8560117995003019984918) (lf 12819292335) (lf 12819292335)) (lf 15906676933) (lf 107213658325008))) (node (node (node (lf 4764803079) (lf 918841538044854318) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 1135001672419639340) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 9076861041537218084932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577896691)) (node (node (lf 17043571204107) (lf 756691601501437968) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973740197) (lf 140750776918086) (lf 101716973740197) (lf 101716973740197)) (lf 1761491) (lf 3514795)) (node (node (lf 3825393685) (lf 7526983236581629083676) (lf 3825393685) (lf 3825393685)) (node (lf 499763) (lf 7674674273965792755724) (lf 499763) (lf 499763)) (lf 6241755165) (lf 3391821)) (node (node (lf 88859811120685952352403462) (lf 7896125284738862252062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 8560036937906308562980) (lf 1597507) (lf 1597507)) (lf 15638257863) (lf 117653516083216))) (node (node (node (lf 13356032135) (lf 98962489499700) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 900815589428756526) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 8781695128555888640080) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513980596)) (node (node (lf 783713206178758790) (lf 963862685005709328) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 6789077433839769534472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16443449493) (lf 3522841)) (node (node (lf 10478164980977407000588) (lf 7527055294175667142684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 9076870017950147264524) (lf 1548349) (lf 1548349)) (lf 193520556802128) (lf 3514795)) (node (node (lf 31338833174565) (lf 7895990182247599030312) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369576645) (lf 7674674288259443916838) (lf 15369576645) (lf 15369576645)) (lf 128108541542600) (lf 864780749122306076)))) (node (node (node (node (lf 1335443) (lf 918821190502998046) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 9298122875837170237480) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 972891881070002232) (lf 57729259987013) (lf 57729259987013)) (lf 139104127639725)) (node (node (lf 80396297311661228071944203) (lf 109964249792584) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4362444841) (lf 1135006070466150452) (lf 4362444841) (lf 4362444841)) (lf 16040730827) (lf 1024123)) (node (node (lf 99516339626131) (lf 864790088797028368) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 8560172030501967134728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135804250415255) (lf 3457325)) (node (node (lf 1294492) (lf 7379454321087469649950) (lf 1294492) (lf 1294492)) (node (lf 16980091037) (lf 972878684514353172) (lf 16980091037) (lf 16980091037)) (lf 7047258149) (lf 3416479))) (node (node (node (lf 11074084997) (lf 918828887084392492) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 7896026213243641315372) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 972886384317087812) (lf 128107668906183) (lf 128107668906183)) (lf 1958119)) (node (node (lf 112711552835723) (lf 711654505045000208) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 963882476886474828) (lf 16308936883) (lf 16308936883)) (lf 5436448841) (lf 17181819070)) (node (node (lf 118208171532435) (lf 1135012667535654928) (lf 118208171532435) (lf 118208171532435)) (node (lf 466997) (lf 7674485122781442850828) (lf 466997) (lf 466997)) (lf 680011) (lf 3178821)) (node (node (lf 99517145063557) (lf 9297942726354516951070) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564847) (lf 7674728322658879438870) (lf 1564847) (lf 1564847)) (lf 15369543845) (lf 95662008287248))) (node (node (node (lf 2617434119) (lf 1135002774548742190) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674276) (lf 810743596881182766) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 8707800060372300988486) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1108019665060905138)) (node (node (lf 25840603750411) (lf 819741997224149008) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573477) (lf 6789032397843495747592) (lf 134702322573477) (lf 134702322573477)) (lf 14430134419) (lf 3211529)) (node (node (lf 153935386165268) (lf 7527028272577902870556) (lf 153935386165268) (lf 153935386165268)) (node (lf 516123) (lf 8707745985290935238668) (lf 516123) (lf 516123)) (lf 1810589) (lf 3408215)) (node (node (lf 100616656707719) (lf 9298122870339612098590) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 1153022670682914852) (lf 680003) (lf 680003)) (lf 16040911015) (lf 13087014928))) (node (node (node (lf 1140924421) (lf 864791188510081078) (lf 1140924421) (lf 1140924421)) (node (lf 855780147877691534) (lf 963865984212058158) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939109294114947084) (lf 9076861048134287851600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13798700558169410289718)) (node (node (lf 5435957263) (lf 810742494416699408) (lf 5435957263) (lf 5435957263)) (node (lf 65424633159703) (lf 1153011673687425032) (lf 65424633159703) (lf 65424633159703)) (lf 1098999269854691524) (lf 3490077)) (node (node (lf 14832345237) (lf 7527082315773431414812) (lf 14832345237) (lf 14832345237)) (node (lf 8389140541) (lf 7674584203072756809742) (lf 8389140541) (lf 8389140541)) (lf 1925349) (lf 3342691)) (node (node (lf 7046766631) (lf 7527082322370501181480) (lf 7046766631) (lf 7046766631)) (node (lf 13758931077) (lf 972886382303821862) (lf 13758931077) (lf 13758931077)) (lf 128108541313192) (lf 918820090991370268))))) (node (node (node (node (node (lf 1138821) (lf 107212853477404) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 819747497601056808) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504384708614) (lf 1153035864956862502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15906726059)) (node (node (lf 79791760605864921497911300) (lf 918839882200670272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959233624260750) (lf 7896026217641687826484) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960662733) (lf 1099005866923688040) (lf 130306960662733) (lf 130306960662733)) (lf 16577781943)) (node (node (lf 10134659219) (lf 963864884028997648) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 7231952413996934955016) (lf 101717107957927) (lf 101717107957927)) (lf 1098999269854576788) (lf 3522847)) (node (node (lf 1302559) (lf 7527136358968959959068) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 8560226076996030562318) (lf 8389107757) (lf 8389107757)) (lf 1892547) (lf 3252619))) (node (node (node (lf 1409359877) (lf 810740302842593320) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 7527055302971760164908) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874309) (lf 1062968271664152632) (lf 57729796874309) (lf 57729796874309)) (lf 139104127393965)) (node (node (lf 13624270987) (lf 112156629106755) (lf 13624270987) (lf 13624270987)) (node (lf 368657) (lf 9298122883533751631926) (lf 368657) (lf 368657)) (lf 16040681671) (lf 14020088513050138345532)) (node (node (lf 12147990677) (lf 1135006070465789968) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 9002902895471056437256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 972895731106496662) (lf 3424567)) (node (node (lf 319523) (lf 6420241643651337650206) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 9003074038853966594068) (lf 4228309039) (lf 4228309039)) (lf 7852564517) (lf 3383707))) (node (node (node (lf 11074183301) (lf 107213927219244) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 864785692898099244) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 8707800059272789360708) (lf 114912455598217) (lf 114912455598217)) (lf 909417)) (node (node (lf 774704907278172292) (lf 819740897712504848) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1482805) (lf 882787998591647766) (lf 1482805) (lf 1482805)) (lf 53331750363153) (lf 3293443)) (node (node (lf 118209782145159) (lf 963882476215304208) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719529) (lf 972858892767887372) (lf 106115288719529) (lf 106115288719529)) (lf 1663131) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 7527091324072197799966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744825) (lf 8781587010278994346006) (lf 141300197744825) (lf 141300197744825)) (lf 7449927751) (lf 100060054863888))) (node (node (node (lf 11208302727) (lf 864790095440904244) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 819750796135940142) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 140751985492038) (lf 1925323) (lf 1925323)) (lf 16980549875)) (node (node (lf 96217938911371) (lf 1134993975837704208) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 7674485120582419595272) (lf 134702591025301) (lf 134702591025301)) (lf 14161584277) (lf 3162383)) (node (node (lf 221195) (lf 6715389547731715719196) (lf 221195) (lf 221195)) (node (lf 1548467) (lf 1153035863212032012) (lf 1548467) (lf 1548467)) (lf 6510338079) (lf 3391835)) (node (node (lf 6715398561535624495238) (lf 7084324435803647606824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 8707800041680603316260) (lf 1613893) (lf 1613893)) (lf 860263) (lf 756694358065217564)))) (node (node (node (node (lf 1138823) (lf 774706001822973982) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 9298023796645367906344) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 1153052357631524902) (lf 127008023060679) (lf 127008023060679)) (lf 1941613)) (node (node (lf 109960357789828) (lf 107215269396544) (lf 109960357789828) (lf 109960357789828)) (node (lf 385069) (lf 7896107282434980642868) (lf 385069) (lf 385069)) (node (lf 130306960629901) (lf 8781713156148537688168) (lf 130306960629901) (lf 130306960629901)) (lf 7986913385)) (node (node (lf 14161207443) (lf 819750793317302288) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 8560117987306438590472) (lf 135802102669463) (lf 135802102669463)) (lf 12617996332616565440534) (lf 3309861)) (node (node (lf 10551960982613777399822) (lf 918820092333621276) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 9076861011850404134926) (lf 12953559197) (lf 12953559197)) (lf 1925283) (lf 3424633))) (node (node (node (lf 2483134469) (lf 107213658783784) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 6715425585324827770924) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101424440460528091144) (lf 1153049060304551992) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1135037413930401964)) (node (node (lf 24740957921293) (lf 117658683703382) (lf 24740957921293) (lf 24740957921293)) (node (lf 532497) (lf 9298077853035035983936) (lf 532497) (lf 532497)) (lf 130855844004038) (lf 1153060609204256956)) (node (node (lf 3691241495) (lf 963870381587218448) (lf 3691241495) (lf 3691241495)) (node (lf 3825655861) (lf 9002947931467330224136) (lf 3825655861) (lf 3825655861)) (lf 14564384969) (lf 3350935)) (node (node (lf 1466531) (lf 7895981169550786134046) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 1153011674626949142) (lf 12953575599) (lf 12953575599)) (lf 15638241477) (lf 107212852920336))) (node (node (node (lf 1006706695) (lf 864786790463569966) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 9298077842039919706156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013001) (lf 1044953873959944260) (lf 119311039013001) (lf 119311039013001)) (lf 860241)) (node (node (lf 7527046286980775231620) (lf 963856087935844368) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 936856485035114564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027423944) (lf 3416479)) (node (node (lf 963870385950048390) (lf 1135024762163740688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897448) (lf 7674584201973245181964) (lf 105565532897448) (lf 105565532897448)) (lf 8389402717) (lf 3342663)) (node (node (lf 88858040197222780681601030) (lf 864777996316704798) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559293) (lf 9076861016248450646038) (lf 17248559293) (lf 17248559293)) (lf 6912794663) (lf 112155286855696))) (node (node (node (lf 13355835527) (lf 918841538447507508) (lf 13355835527) (lf 13355835527)) (node (lf 7449468967) (lf 864786792409727022) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 1108004269548552272) (lf 59928820162629) (lf 59928820162629)) (lf 139104664461493)) (node (node (lf 10671480967) (lf 864783491727163408) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 6124985639985762959368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832836757) (lf 3293461)) (node (node (lf 1269899) (lf 6641611578635998052380) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 8781695091172493295628) (lf 1466539) (lf 1466539)) (lf 193520556818524) (lf 3440993)) (node (node (lf 8486322024707295297670) (lf 6715398561528040243240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940559313576148996) (lf 1153035864822644772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7047028777) (lf 878297595318222876)))) (node (node (node (node (lf 1204363) (lf 864777994370547742) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 7896125290236420390952) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 8560172056890246201400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315497005)) (node (node (lf 109962438189188) (lf 918844288233209928) (lf 109962438189188) (lf 109962438189188)) (node (lf 4362461201) (lf 9298077846437966217268) (lf 4362461201) (lf 4362461201)) (node (lf 8707854107422429315212) (lf 1153056760375722092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 206716105818168)) (node (node (lf 3556941843) (lf 963865983540641808) (lf 3556941843) (lf 3556941843)) (node (lf 105015642742935) (lf 7305793433487435923464) (lf 105015642742935) (lf 105015642742935)) (lf 119311441748119) (lf 3227943)) (node (node (lf 855771350710796430) (lf 1134992876326617116) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091061) (lf 1153003977911222292) (lf 16980091061) (lf 16980091061)) (lf 1876069) (lf 3219847))) (node (node (node (lf 4630814725) (lf 864785697394393132) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 810742497369554988) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 9003083065844430651448) (lf 119311039013063) (lf 119311039013063)) (lf 1958123)) (node (node (lf 81000834017446539126980612) (lf 138549404860512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7717969971) (lf 918844281589432392) (lf 7717969971) (lf 7717969971)) (lf 130855441318030) (lf 17249001711)) (node (node (lf 47832447049751) (lf 918839882200645648) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 140751984984072) (lf 4362543157) (lf 4362543157)) (lf 761931) (lf 3506497)) (node (node (lf 99517413531813) (lf 6715398556030482104350) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 8781478923887937257494) (lf 12819292319) (lf 12819292319)) (lf 15906676901) (lf 94568939094032))) (node (node (node (lf 1543626759) (lf 963865983540813870) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884133) (lf 7084360467899201519662) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 1153051260133146692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662515)) (node (node (lf 25839664226315) (lf 774706000279355408) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716973740181) (lf 17181638779) (lf 101716973740181) (lf 101716973740181)) (lf 1990867) (lf 3547567)) (node (node (lf 3825393673) (lf 711654509474201628) (lf 3825393673) (lf 3825393673)) (node (lf 499739) (lf 972878683977482252) (lf 499739) (lf 499739)) (lf 8389369885) (lf 3457357)) (node (node (lf 100617059377319) (lf 918821191845249054) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 1153012775078117412) (lf 565315) (lf 565315)) (lf 15638257831) (lf 117660831105040))) (node (node (node (lf 7305658333200028598407) (lf 107214464090164) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 7896125293534955274286) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 1153049061915164752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023543)) (node (node (lf 9346855575561) (lf 92365419511824) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 7674521149379438624776) (lf 1499191) (lf 1499191)) (lf 14832672917) (lf 3375389)) (node (node (lf 10478164998020038606868) (lf 7895990175650529263644) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 7674512145478718750734) (lf 4362575925) (lf 4362575925)) (lf 843877) (lf 3539297)) (node (node (lf 22542605918217) (lf 783718700582027304) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 8560118003799113007142) (lf 13490495621) (lf 13490495621)) (lf 128108541542568) (lf 864776894858919964)))) (node (node (node (node (lf 1597587) (lf 963857187447791646) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 1134999473396383784) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 8560226100085774745656) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029)) (node (node (lf 9597722763) (lf 1135017065582231619) (lf 9597722763) (lf 9597722763)) (node (lf 3020234769) (lf 7527136373262611120182) (lf 3020234769) (lf 3020234769)) (lf 14027415695) (lf 2072701)) (node (node (lf 10537312403) (lf 900818886352863248) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 9002893888271801679880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 118211661586583) (lf 3391797)) (node (node (lf 12886196380) (lf 7527028273677414498334) (lf 12886196380) (lf 12886196380)) (node (lf 9298023808193998979228) (lf 9002893894868871446548) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7852630117) (lf 3441021))) (node (node (node (lf 13221568645) (lf 918841537910636588) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 819749696624312364) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 8560181070686570725444) (lf 119310502125705) (lf 119310502125705)) (lf 16040911023)) (node (node (lf 95118293049477) (lf 756690501989793808) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 1135019264605683788) (lf 12282388627) (lf 12282388627)) (lf 6510223437) (lf 16510730430)) (node (node (lf 118209782145171) (lf 918844280247222288) (lf 118209782145171) (lf 118209782145171)) (node (lf 532537) (lf 972855594232954892) (lf 532537) (lf 532537)) (lf 104576584825608356753915930) (lf 3195205)) (node (node (lf 125906229469349) (lf 7527082316872943042590) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564831) (lf 8781532967083465801750) (lf 1564831) (lf 1564831)) (lf 1892455) (lf 107214061027344))) (node (node (node (lf 4764917767) (lf 1135002771931029550) (lf 4764917767) (lf 4764917767)) (node (lf 1062944631225090188) (lf 9297969756748374245422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 9002947965552190685254) (lf 1663051) (lf 1663051)) (lf 2007157)) (node (node (lf 25840603750407) (lf 864777994168942608) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322573461) (lf 7674476113383164837896) (lf 134702322573461) (lf 134702322573461)) (lf 14564352197) (lf 3293449)) (node (node (lf 153935386165256) (lf 756690505747988508) (lf 153935386165256) (lf 153935386165256)) (node (lf 1007679) (lf 1153029266142167052) (lf 1007679) (lf 1007679)) (lf 16980353229) (lf 3424599)) (node (node (lf 127005875314855) (lf 1134993975838244894) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 7674728330355460833316) (lf 1614019) (lf 1614019)) (lf 16577781959) (lf 138549404860432))) (node (node (node (lf 2751602697) (lf 918834384642531382) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664260774) (lf 9298122879135705120814) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939107644646129676) (lf 9003083079038570184784) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577880279)) (node (node (lf 1140957193) (lf 819749693805658128) (lf 1140957193) (lf 1140957193)) (node (lf 93694038668630720082395158) (lf 6789149491433807593480) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 990910679371776148) (lf 3522845)) (node (node (lf 12684861581) (lf 7896017197248293535772) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 1153012773601722382) (lf 4094074925) (lf 4094074925)) (lf 1990885) (lf 3285391)) (node (node (lf 31338833174537) (lf 7896017203845363302440) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 972891879862042662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108407095464) (lf 918841536836894748))))))
set_option maxRecDepth 524288 in
private def p25487 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc641b94deb8baa10f42fa4de797c22f8c2bb8de68f132f947028dea8cfb172c1ec8daf0a161d3433e87690f1138360d581ec9c0b38145f14e0b8b5e17ea702ce0503e210f42fe4e0597c207c41068bd91c0a38260fd8bd29c0f1d1c6464e0580aa0f640d585d71a5207b45d6830d17da36bc3a387970e7e2f8c1ec8de11bff054c6f7cded173137ae5f28def1bd637fc5f142fb8b9a0bea701cbd90436380618681ec9bff175421e8df78b5617d26f5cdeb17a62f846fb8dfd9bc22f8a6f5cbe317ca175c6f78be100aa0f642d58de1010e1b743cb873f1bd537de2e78d6a9bd7355c6f54d178a3a345a6f7cbe51bde37dc5f1415182a22f7a6fdc23f06e537de2ea83e1087a105c28d8519175a2fb40288de30dbe1da438c8df717a637e60d385cd05fa074a6fbc5d507c210f420b851b175a055c5ec8df5843617f26f7cbe717c237bc5f14df3834e173c0e94df18bae34a26f7cde11bca2fb42e58d6a9bdb13cc6f5c3ef17bd37a60ab8bd89bcf37846b54de597de1adc3228be89bc300ac0138de09bc7021c0a9802b1bc32e646efc4f317bd37760138d6a9bb709b40e84d83876e360a6ecc4d50a59375e28c85309bab2fb434784f117d5374e2798b989ba314742984dcf9a122faa6e6c1350809372e67187469b9301cc6e34db78f2e36da6e3c157175937163b487189b37366c35b8bec9b8700ac1f645178a2e15226e0c26f03a136fe1eb85a507dd36f6397874f080536ee31c85948a5313542944db980a200ac1f6808708da054c07d80ff17322df46d98b4e9b6f1cfc1f74db5808236ce0bd8d6e9b370bf46cd4db1805200945a74daf8b96142c2024dad8ed21b7a192c5df00d2105a191c32306d60c926d5c5ad0bf5366e0d38d9a9b531aac314846109da124a6d3c14f0012023a6d2c7171b471e1c3744da18a36105a6cfc009000a05226cec0050295366e2e2805d03a536661128d9788a6025217ac1bd02520bc617a836705e13656204852499c301d46704ce9877a33a26c9c44502a316bc2fa414d82a200440a64d9188c212c2319c107025518be319857d0c5d363e3d0871d8f061c726c6c4b5095e029c07a4d8b8e8a32322dec5bd0391139e27385489b13027c0634d878caa19d26c2c6550b7219d26c1c2f3069536061da831c9aff041c0a5424d8f2a1d1420141b3834a00bc12681b29afb049c1774d7b813e03d26bcc09f019535de0d58d758bc207ba6b9c3af19dd1c9e3c887269ae309741328239019135be04f80c88cbb135c32e4d6d835a08e40104d6b80aa358217dc2fb03a535a60098594991b173c201c3d9080530ae64686951855359e15c83729acb06ac2ee85949ac7018c6a3470b810e1c2c3cb86dc9ac30f6420180870e8a357e3ca86da9abb08dc13e4d5b8c8603d42584d5987b2069c389874503a619ec2024d57889217d23cdc5d10bed1b3e3cd86cf1aab1db42b7478f8f3e1a5c368c6d10f1d354e2a786a09aa30f5c1f64d4f8f2a1d126a6c1a503651a8e34e86a29a97019404746a18d3a1a826a4c69d07061a8a6a3c237014a03d26a2c6710d6103461df86bc819b033400380d09a8715641f984929a831a2435d4d3f82ca0ea4097818c9a7b19b433385948a6f0e1c30c86a689031dcc3ba873688f711ec29b84809a770ecc35e4d398ad20594098818b1a6f144469ac75f0e0934ce2af86b2812f1ac435986550b66165204ac097000a0252698c065012934be29085488de71e443794d2d877a1afa695c5b1042e17e2694c1ab0616086c0f646ef8b3a06ca21bc3e1086d1b2636486ee9a4f146420b4d2586363422691c0a504e603d2690c5ad0bed347e16083729a3b156424a4d1b85720c7a68cc19301ea005c0a54d17820e053a68ac4d50a91344e2ac85489a2308dc12d451f8936147c2a44d0f8b7a012c1ff47418ed21d02686c1930292005c07a4d0b8f2e1c2a684c6550d1910de28d8437082d1c4608483728d9b1b3438840a982de02a2683c1b9004133d62ab855114a91c0667a87008db31c0436c876b0ae134162db862c9a0707bc2ee85e10d7d34062f081ec99d7190c6754cff835607ba67ec10d029133ee083814899d711846754cf9846e33de32180f3050533d63d3876a99e7049408f802099e303cc677c237050533b666e857099d713342594ce98c861af2673c1ab0bc607ba672c4d50a091bb63bf86ec99c71e5c39f4ce18bc607b23adc7a70eb5337e37c876c99bb328c3b6475f8da21d7a66dc7410ed21c3a66cc38d198d335e39087910df5335633183830d49334e39087910f3d334611b827e999f174c2fa4ccd846e18940dd825c8bff13a42a445fd8bfa15ec2ff4ccb8daa1e8a3c0c0ab0c1e331a369c6d30f0132ce1c28cb299870e046614cc9835a06bc1b94cc7846e0982662c39b0c4e1ad2653c69d194d330e34e85570cc61a92660ccab078532fe39986f98f3a1be265ec393046e06dc65d848904b932ee0db8cb98726096a38fc79d0e3d32de1f183e50a9132d616a8cae9967155c30a86a699630ae4657c23707260dca656c1630aae05da655cca30e6532a636c875b0a21329e2ab86a4994b1c2439cc7950e251b5e36b873899471e743cd4ca18e62327e3d38700993b02ac13046fd8726097236ac6d50df915d60b1855106f605da2b9c5750a6615ca64dc60d06e2152264cc467095d) (q (ReplayFast.packedGroup 6 0x2f7c2798b991bc2175c5e981fb02a62eb42df8055034e17445f4826f03a21c5c3c386e90b5e10646ed8045169e03fc6e6818703262df404d80e09b9b01dc20c8afb083e2f7c5f285af1bc2175c5e985d117d213cc5cc81fb02a62eb46ed80090b7e01540d3826f03a21c6c397874f1b99378657d815197ca01dc20c841f02a1376e1ef8ac907fe15642308dd38a2e14c26e3c4f31732362e0a98bac89332f8c24c8be0926b00ec049449997ca12642d68beb1b8e2f6403b84191ba21a445f6491f8326052a24cc499123e2bec5e98bd903f2173c03081a700ee10646e98b7d04da074438b87870dd2362c071809b1269374e24c891f15f6371c5e98bd903f2018403b841917ca333c5f682fb0e361cbc3a7808f0012064c2e780611b9b0f640a58509080d371e48f8afb1b8b2f6403b84191c4e2eb26dbcbed0a16101a6c5c0f9126b36cc5a7491f80ee107c5ef843d17b112665f18bd917ca24d448f8bed093216b43488bea926b2eb45f28bd900ee10646f48afb043a38a224ccbe50bae2f6403b8419093217ea395c7a70e560d8a48fcbe50bae06ac03b831b03da126610e8afb083e2f7c21ec1591ba507562ac849880ef2f940ea807700de2df40348afb00e62eb403a8bd3009a2f8c21e81a70baa07ec07d826d1bc61b7c3b487191226073c2e682f717da0fa628c868d0afe17d203bc1d517ca0fa471180768e270bdc1a782e387a22fba03bcbe503aa2f841718bd30b9e2bec03b806b16fa01340fd80fb12261c4c3ca86db1bfa021a489c1a703f6376a03bc2e317a601345d68be115f6244c03f8dff17da2f8c6f08153173201dc2e783e907b203fc5a78e1f09e62f7c49a873d1b6e1e546f987451b99244e57d8bad17c637841718be117a601340fd80870b9e0f6437086df0e5e1da43a78719080a04d46f942e395f62f8c0388bad07d2086c2eb8be1009a004c6f0815317320b8c1ec830d17da1d1c6d742e387b22b241a6834f03d20b5c17183af06e609d45f48e050e8f37143a3448b87a233a21f4cbe107d2371a224c1f101290fa65f1806717a6018c5be8065175a2f641ec804d000a003c564845302aa2e644898d8b0f2a03e439e8b4f089205ec5ef80c9091611b41f4491380ce2f4c5ec8065175a0be40318b7d125609b419e8913123e0ae46c04dc797c22bec5f18bd9009a371c0388bd31bc20f640ac8b991b161e5439e89349b8b1e5c39f8935891637b2183c2f91be507565f2830715f638841838afb17ca24d47118be11c3a2f647188bad043a2f4c0ea8dc5011d07562e78061034e001c0048039169e03e45be819301ea0524646826705ee07543a64e3197c6114c713ce27011d38be0d58ce09c5b38a45d64e2b8076023a712c0930076140a710ce03088238845f18d271c4938a60498e27807605545cc4e25975a2f645f681550d222e64283c4f517d5140e28185410a0d24d61838afb17ca24d4711cdc51c43089404a4e1d9b8a0252708c03b011924d649a8dc588a62f8a49acbd9011e0cd419f833d007624d449547498806038c6d1874883ab37140ea4e0f8ba617da49ac91f126a0ae41c582ea9c0f1cfc3cb80611c0d382e01c808c9bdf173c0308dbc9b6700e404747898bae08742258e0a860f2f943c48e11060e383c6d983069bd715142924d2987be01146f74307860e2f822e5cbd31b7a37ca245c4f309ea37ac5ef430797c6388407f8b4f01f62df403f848b159238745ec8e1f17da172c5e981ab0bae34a40f581ed175a09e4139830702a60dcc5cc83cb05c60d4270fcac91c3d38865f180ff169e03ec5be807f09162b2470e8bd904362f4c2e58bed1c3f11245ef85a517d613d45cc8153175a064c28e830f029938760ab8159175a2e640c98e1b82f6067270cc30f069d36e66dc82fb834e0bea70bc1571c1d38560bd80c89c2716bc2fb448b80fe122c708c0ff169d122e2458be11b66383e5d68e0397c636862ea83e11b4136ce2ea83e11592054c5f18b99087a36cc20b84610a2a13bc2a44da1887a36822c4c4d90a91137e2c385890041122e24584df17a537fe1ec82fd1b5e37cc6dccdc50e99137e26f8bed0b97069c2e5805501f62df4701874d0ed21c646f981d105ee0bf41338d0d1759122e26f8bed0356015456480fb01fe2df45a7809f1c061d1c3cb873f1b72008c015802717be2e641ef8db30042122c241810b0a9136e61ec8be30bae36e45ec8d291bfe2eb2701c5cb080537be24683fe89bf383c6f78bd309be2f8a6f7c5d30356380c07d8b7d17c6055c5d6831b0a3a37ba707cbe11c13349c5f14def8326053226fcde10b9e0f6402981a701f603fc26f8b7d169e2f646f78df303a20be41338bad032635ea6f7c7150f2e1cfc6dcc1591bdd137e07f8b4f01f62df42e78053034e2b246f0844917be137c6db81d104ce32343a287950db636e26dbc3d91b6e1c526dcc3d900a634345d68c8d02a61d1c5cc879700821cfc6dc44df87b2014c17b830f1be62eb438a87130f2e1e5439f86db1b72054c0208b9888930f7c2d78449008a0ffc245848309be15221f7c3d707dd349e1f085d3087a349a6e3cdc717b138162e384029b67010407d8db316f9379e0bd804101911e265f287891bce38147044dbd9b7a1c6a702cde703e2165c2eb85f69bd716945f54de78b2e379c6f58be28633195c1b943138626) (ReplayFast.packedGroup 6 0x2fb43bf850b0de22fbc1e8834f05ee04e4374c18703410b8e5f0807705c610746ef8be285c72eb41718bd3087b2f843748bee85c710f45ec80510432141c17147798b6a34a23a3c3b519611c4e08387128dc301442838bed0432019c03b8be10b860f642028daf0a122eb418586e087d30fa403b450780ce086428346e980ee07f43238be90dd2366a38dc72f0e351d16028807700ca13d45f5868f17da0c3c68b42798d262fb42f0851d063609e239fc3bb03411c4e18d814e892b118424a46e980ee170c6de46e786e609cc25a46e180a2053c004808c8dbf176430185948c0306ac18d8d008a2f1514296430d83560c342f081e88a0f06ac28b44f78a3614c2273c4670c51126627b84e683a7069c0e943e98b322fac2cd84f117bd0b9e03881ab063635d213cc0770d2a373a087c17b02550396075802081c3069c6e0405181c22f8c57d807700a210ac5ef80e50a36371a072cbe300a21064298405181c22f8c57d80511732039428d8d8a81cb2bec5f180e501c201445cc815917b20fa401380770422054c5d6853105ce043c5f68279010d0fa6029849903562f4a087c073159203ec07f8b7d169e064c68c809f029a052c1da830b0012043c25484ad04fe152411b86e884f309e436e42e780e6177c70c830f07960d340a78d09021a0bca13cc7970e7e09e2028c0e117c6039421e8bd900a21464171cbed00ee1a3c5f58bef05ce0f441a8405197c610f45ec80e115f601dc0288bad00e6041c0a7830f05c509e603b843507d22f7c23683d70b36370a028c0511b4209e45e942e389ea36dc5f6427980ee08443a38279010e03ec1718b7c84f301dc2e286df0ed21c6417182788933014c0288bd3175a0c2c670443d97c601dc34a850685c701dc2568d2681c303845f1427992262df2070cafb17c2015403b84250b860f64072821101c22f4c13c8bd905c61424202874d0ed21c643898df285c709e45ec807701ca17943008bad0a6211646ea82e31c3109e60708bd315f62f8402a8077084a170c1ec821102ae2eb413c851d0a122fb46dc840484f32bec03b85e5087a14c2070c07701ca06ac13c8bd901c22eb4038830b03da177469340e197c22bec02a80e102a612645cc45178bc23802070c27917b22f8457d80770bca18045d6851701c21162300cafb00ee17940a98b9917ca14c221ec43d08b109e603b869317da07be5f786b71a4d05fe302854881cb01dc2f2822f04562bec1088779175a01c4185817f07c2178c28d8ce7082e053413380f3083210d40c38b7d17be013c07d802b01ca021c6af86e682ff01dc2f2822f0ef22eb41158afb17c2145c22c852f01c3145c02a8077084a0c2c03881ab1592053c0a680170012041c0868187173209e437086db032a064c397879516fa1d3c37380fb1c0a2fa42ee81ef04ce09d4070837301360f2c5a7834b02fe32bc1f980ce8a2f015403b84250b860f641858071035624ac28484050e8a1e5436d82791732041c02a8ac909de145c65b8601004636c4051802084f3015403b8425061601c41088ac9004e021c07d80ff16fa2d3c0c98d0d19fa348c13c837302fe0f2c0cd492b829a064c5be80fb128224ac33d8dc59ba22fb23bcc0770bca08bc1158afb02a62e643bc8da180ea36845f6807709ea36de3478bea9b4306ac03b830d1aea190c693c64717d11de657d81531732014403b85e50ef22f9627984588ef314c424cc74700ee2f842e183d9084a12623a3c02b1bbd180603b85c307b2109429884998a121d1c20243e980ee1a3c325864717de2fac5f38be9060f16cc30186ab0c5105463218d2c80ef0c1c03b8afb17ca08946ed4077893207ec5f2815100ee2eb40398e0280ef180424c82fd17da2f8c30082f717ca05442ea807708320fa2300c15117ca2f8c3008bad0ca701cc6d0460197ca36dc2d78bdf17c60f5c2d58be70b5a2fac2cb849900a6069c0a88ac91a4e01bc5be826d039e1c543cb877902a62e642778dc517da173432985790c022fa425384e389c615226e2c15100ee2f8c20c8dd69a4f01dc5f28db70b5e2f7c5f183d70b562f9c2d68beb0b2e126402981a702a217541f084191592105c693851517da173432981d30e2a1e5c0a98779173215e427786010a92129c5f44db780ee10645f281510baa17d23c3c3e100e6148c20b449997a62f941838077083237d2183cbe317ca054418380691b423712183cbd915f605446e48bd917ca05441838beb0d2238245f6430782a201dc20c8be50baa0c1c2d682270bf50c1e0a8807708322f942ea8075060e1e2410e85fb0b5a38945f28077083205445ec8da11c590c1e57d8be502a201d470b8bd882a32f940a88afb1c462f8424c815115f6019c5e985cf00ca2eb402683d917ca2f640fc83070e361cbc3a787870ba636da3c3c49902a22bec0338bd300ca2eb45ec8be10b9e01341ec81f9060e1c6c397874f1b6e2f943c385ab1bca2f9a3c3c077083217d45f246e98302031a0a8c499009a001400a8be100ee10645f28ac9083e2f8c5ef85af09e60ffc5cc855902a216fc2eb85d117a62fa40d381fb04de054c0e88bad0e2e01ac3c38b7d0dd203ec071809b169e120c6e9415182a22f826e6c4610a9112665f084991b9a2f8a6f1c0e31bc31e543734dcd97ca36646e64ddb80ee10642fe8be49b9b2bec5f28077083e))) (q (q (ReplayFast.packedGroup 6 0x12ec5b885c118d210740308647192612943be8b8e8b83193c63e820f034e128c5c785bf80b2369225dcc891922193c63e844f1b650b8e5be8c0c834f322456c81a719221a542e085c3192a324c1718c68834f16fc6448453097631f40d381f1040a17ec2d88bf08977322422984bb1592303225dc5cf0b92343463441a799121c5c25d8c0d0b9e17246348c930ca612b45e78b8f00ba0be413681a68977322422985bf0aee0ca456c80670f1208746c18c55126a36ac5f8803717520bc46d482c913f61c3c3a081cf0976280238bcc8908a615dc56c87150e2e342c6d18d57181a019c3c4821d1b06315449a8bf11b522ea26abcc8908a6173c2e48c69192601a432984ad179e2e3c02e826d01fa038c6d98d569b5f00bc1238d4c9b5300d416481b48cfb0184032808f004600f401c8bf116e2091c6a687090e72353c2ef82f70cfa14242034da780ba0be40e945999912166c2cc8c5509e232526d2c09b01f21d3a6d0c4f51751366e2dd81c69b170e4c6634d83844600f40338d169aeb00dc2d483ef05921d0c36681b49abf0f3461a4d598c9e191c6868c7c9aaf026c5b84d4198fa31542d781389a63193c6484d2b9922191c694cc930c9e129463e4d278ba217d2692c03d011d348e01e825e99b716a46a68cdb07dd34666738c909a2f175c2d88e0d03d6071c3a381c49a1f113c04a4d0d8942324a681c03d011934062518c6899cf193c63e4ce18b9e018466ac26f0e35331613d8cb38bba33fa3bac27b0ee9138e27784e29963178469244f987c613e25f1c2550c0e2f8a653c3ad07a532362b786c50ed92fbe15c82ea97db17840f54beb847e16525f4c54509652f9e1e086e88bff11842348e1489f313e42ff4be58c162f8e050824097c317442d585f697bf11842484bdb87720dca5ecc18717ab05c40ce4bd380ca02325e8c6f90ae92eb60b881a297330f440d14b7d9a9e172a090c12102212d3e1db819695f709b40e84ac9843a0252495c2b905d91d3e136874e922700d46df47a7857604423cec21d0123019c048477b8ef62f6c0fe8bd08f2f13fc2a284928f2b1184249479188ca02a23c3cce307dd1e0e02c826d0b8a074238dc71b0b951dfe2a284b08efb172c2e7826d0e351d3e0718da503a11c6e3a7871b03a11dee10781f917a91dd62ee81ea8ee7178c20b47698baa105a3b3c54309611d962ec8dba8cfb01ac6d3432580820c9202fc05f0cf91d660358d0c8eaf01ac68c47558356340a09cc3df02711c4e03887128ea3014c48946ef80c237fa0d2c1a50ddd14de34e85368d5316bc6ab417782c605da0c4c1650311063e0b2818e87e31a7435441b5834a06d20bcc16302f105ce0b1817282eb058c0ba43eb87ae0faa0e7c3d707e106460b28190831b05940c6418b82ca062a0d3c1a7039d10161ec840483a3069c0e8474d8d3a32ca39dc69d19a91a9634e86a4880f0f6420346a78d3a1a9a04ec73b01391ca639d87288e0f1cec38346ff8e761bfa37ac73b0de91d2e3ba87728e5f1dd43ac46cb8e5e1b2a363c7690d8d1d163b4874c8e5b1e0c3ab47238f061d42390c7910e411b163ce86c486c71e741b146f18f3a1d5229fc7a70a7d1b9e3d3872280071e5400145798efa15e2371c77b0af114fe3b2853e8d8b1d9c29f43638e5a0d8a04ec6e30139000e36280028d8f1b1c00146cb8d96000a370c05b1c0918060328e0a8bbf01846f945bd835216f20d9c5a30365172e0308c8c886f01cc21b45078bae34aa27bc06d1a4504460b68110848306b412041eb835607aa0f4c1ab03d106160b48184839306a40e441c78352071a0e2c1a90389079e0d581e6882f0f8420b42c5835e0b120cbc16b032d10f61c48ca687ff0f7c1ff43ed80e218021f4c5df0f0d0f360388df0878f0ee46a0436580ea339a13cc3df1a1d09962af8cc4827312141ff407786de0db418f405180a209940328139011a01dc1e68365078e01442f2803f0a5e115209cc36517c204e40308bd304ca014410c827917b10f1e1b28be10272016c5be805104ca01941f48193078e02321f4c36517c204e40308bd300b62df4028826500ca064c68c81d702990f361b28be1027201845e9805104ca09e45ec82191a610f1e004814a86cb01441328be3087e13da132c051175a0d9403383c717b205545cc82651c550c1e2d98da884cb2eb45f18051087e0c1c02f8be084bf097c1b48264878f01441b2821917c60f341e38138879b01445f1836504322eb402f8be1078f10fc04a4365975a2f4c02e830717c50c960bd812b002e031a183c051027201dc56481ed17da1a3c5f58d2705c710fc03483e10bb6105c28a84a703df13b42a441ed887e0f8428c8324827301dc5f0813903da106420e8be317be13c45f5868f1b8907b65f1813905c62f643a28b9907d201dc5f085c307b207bc5f6868f17de2fac2788bdf006a07b45e981fd0c8e35645f487950e7a0fb4325846d060e2f9a0f6c13905c62f6402880770d1e2fac5f78065159206ac10c830b069e0d340f381ed078e0f3416c85dd0dcd07be0f7807685c704e403b8be10b860d0419a85cb04f301dc13c8be2827301dc5f0805115922eb41718b9902aa2f645f18139083210745ef803f09e22fbc1e8808f0342018c0cb836b06ca360a09ccbad05c62e640aa8bd9020a2f84028843d17a61b8428382190e96) (ReplayFast.packedGroup 6 0x342c3a28c9502b2368464443ff805e2cec0718c9115b2085c1ff843f008e19f21ffc02f07fe2cea28ac5ad04361e6a279c373086b195c1624309808e16ec17481c681c7038c6348309005e2cec5c7804f042203ec21a851518a910d601280e318d201d456c843481c700bc59d8211171e03ec21285c31912038c2798c5481c7170c0178b3b084a08445c780fb01c513ce0178b3b09e637745d44435991210d43b984a709d63452184c025005e0c2459d45158056166c25dc0870f0e1b72251c24106e5126e305824085f300bc59d8419083e0be42fc444998fa128463443ff82ae2f3a184c42d094231f2126c1591869069e28a8548827300bc0818b3a81c309441b940b78d2a3252012c0251922191c6494025805e2cec070810318fa03fc5b8813918aa00ac01284a318d2069c04880b700862fc42d483ef00862fc40d3873d0e862df43668309181902de0178b3b01c2040c63e80ff16e200942518c69034e324c2e38055012202dc66a8c0c816f00bc59d813918aa128c63481a700aa2b6403680b717e20c241268708861316a40178b3b005606d46a682c704860c945d481531b52357c5e741398b5e111409c40e1804a00bc59d80e118d20c240d3841f191231542798ba9005e2cec0a98bcf032606740d084eb071e0612184cc9301c231a4048830919c23032184c30918aa324c0708c690b8e00bc59d802501222b6403683ff17e200a46b543ff809602da09cc04502710c2664980e118d2171c0178b3b0122038e0158d6a81c3324c01284a3089102de10b8d16813712a42a440998b920382012cc93005e2cec5c7804f04e203ec0128c35016e1ce46a78de10f3a30342eb821b01c6026404d8b710dc231a403a8e2f03d60c24141823707fe05ec02080c687ff2e3c0128c35005e2cec64980b70e721e7460683cd097502de0128c35120600bc59d80fb009e024464986db0dca1c24043893516e2026c05b8ba9090a054c6348bcf0b8e0f343a78c0c816f24d45b88419005e2cec56c80b718aa10a420f8c7d18d2322424d84e2816f240c2d7804905ca0ffc5f8846d048e02da49ac903034e31a42428ba900820b945f8893513f710e462a4935834e31a42428ba90b5206d46a682c704860c92481c02f1676008c014802717e22ea4172c2210b620b940e34025805e2cec012802b004e31545d4843989e63222012c02516e200bc59d80fb1926013c048877d0dba1b6c68587391a9e1e7460685d70dc231a421c850717e21e243a28c948dc3069c370479d8b921d423a2c2cb0e891e262d685f48873324c21c84498c9231f2012c02f167603ec6498271009e0244012809b08921df60178b3b010e055c0ac8c89179e2ea432984f318d2107c62a47458b4e06d2306c4630c191c5e15c8320834f00bc59d81a7083e011462a467d82b22ea217cc5af18a9024617c80908bc716c42fd42f985f232440178b3b03f608341038c0d186a2fc41e68047097701345e74485805e2cec0a98bcf0ca63222224cde30db510fe0388d16880b00bc59d815702a630d41728ba885f300bc1088b3a83df178c0f54091805e2cec048820717e1069e0178b3b0832108c20f8d40812300bc59d81a7186a02440fd8c0c834f00bc1068b3a812307c40178b3b042232442d883cd038e2f3c172804d82a62ea2017cc8905f21124644802f009a31a4034843f1b65013601780391912069c61a804d0b86173c6488c0d08a60894048404d9912069c61a804d1b323242026c02f007232240d38c3503de003c0338063181a2e3c3c187151a16193c63e844f012a087c5f8804d083a315424280cb09e6090c5d480330349013664481ef00ce30340318b8f0f06193c63e844f0e321d140268599080907be0178039011e32242278ce6805f12ec0f881a7186a086460681ef179e01741128c910b8a087c5f88b71005e091c0d287090e722bec5c781d104de34a225dcc890976343c63e44bb897602522e0c0030dca02da25dcc8908a634c20f7cc8903de0be622784531a3107be5b88095034e30d40f8821f044a08645f88c91181a16742e28daf0e121ce43c18b8f19ce3224227867d1a01069e64481ef08a612ec63e81a716e204042e0822305f22fc412f8bcf048e194c6a5890318d200fc20d8c5485f304b425d8c7d034e2dc408081ef0652088c10e8bf104be3034191824705f223fa0d3cc8903de114c01c8d4b179e069c62a84f30e2d069e0f780390b82088c5f880370b523224229879d181a1df40d38da70e2a342c6a68da9036a090c5d482c706491df60f78ad9040a07e45f88d83181917066448d9703dd12ee25d8c0d03f232240f78453034e2b642e08b8f00b22bec38c87450a6214242038c690ca6126c5e784e30e2f05545d445c1897630340fc8c8903de114c0d384a3094a31a4649806104de074438c8745080e16662848530897732240f78453159107be6448ad919221a5464a84f118aa193c63e844f03de31a420e859900b62e3c29884ed093e34520f7c4bb181a019c6488c890c9e31f42278695192a2b643b98515093607ba2ccc4bb181a019c6488c890c9e31f42278695192a13c462a8599034e38ac5d480351ab2133c634846d0806372c6a844bb9922322434a8c9509e2315410784bb009a01a40318c69171e10743be44bb992232243278c7d0d2a32542788c55041e)) (q (ReplayFast.packedGroup 6 0x1b0c6744da78aca15442b74b4f828a2d3a69bcd37031936962b481310319009e1da80269b470efc35d4da186de0d9c0db825c87ff09fc141809f07fd36661c9818305d9365e2ab81789b2705e437f87a50d4d360e0368d769a67189c6994d698db2063a6b2c0b102f13586175811d1ad9357e0db822e9ab30efc0cb435b808609640e443058b66137a181c30506b60c0a6abc55908c23452221c443099d35162668d908e37018438d45a9806e16a46a64d41802a35a2698c4cd0c511c6e2e7871a9a5718a4061862a9a5316a46d441a5994a0692690c243019d33b667686a69a2f010c68b4d198d120c9a68bc5b704b20712687cca51a991c2e3858d4c9a1b155c1c486a683df01d40f74d018b9e101a673c5b11c1d1d263a4829919c70a3c480474991f60a94488405b80b61d22670c0490c65137e3018d6482df05b40b784de99ab00fc01d84fe99a705a40b5819c9753159c5d44cc5874a0f0a64bc131031532562ad83971a89324e05a817899230f941f08526991316d42d984fc8c1318242a44c7d8aa20d42634c13d0286008262dc4d50a5e13fa62ac3df07c61242334c6690cde165261ac55116f930362a88b7d19be15ba5f8c7010ae52f3e06081849753063c5c7c7010add145e28b84b696fb0e14057817896e3118424b4b3b988a2cac20f8c5a95b3077419146578aa6021c32b45f98ac617e2564c5bb03910a163218281850a0db414045378a9a33b429b49fb845a1e74113493583ae0c8a481c1d700ee09fa3cec5b1039107a62f081e88f1f153c39d411189ba04423c3c3910d651df603681e68eeb38bc25a475188d202a2201c11308051d3e2a986a68e5f196408446e58f1e10f2370c3630e4a0bfa36eccd305a11b6e059847c8d2b075c13f467d8b7616dc35a46578c32154c1f845f9873a1aca2f1c5530a6d172e096851085f3155c17c459d8cc616722e3c2b905dd170e0ee831c8b4f02dc23b459d85660b961c182e50d4906461d48569026e19ec0c883010b371c9c382457783d20d9431e84b48a2b17740f444e1857e12ee26c8110890b328c352444984b616dc0e344458712155c30786a6887f1aac12e4439836e0bb221bc4d50a4d101620985948807197c17743ff80da00821f7c6130d410d4608c817685f30acc1c186630e760464172ccd305a50936651873a836b0bcc0c1c36f04b904e62708548821704d418040b78e5e1e8a048c79f0da21a6a043c7a10e5a11f2026c25b005f08ec314402b8b6619d42c58628804f075c13e4025809a00940178b3b15b212ac043802b004e315424c8ba8810f02dc012804d095a31a40178b3b094a31f421181390122021a05bc025009a12b4634802f1676129463e8423095604e412680b701222b6436e86db19c6342c6a785cb080630342bb81ab00da085c10d8bf1186a36bc01487451a9a06d45b88c9504860b2404f8ba9008213ec62a8d5108da033c0c18cb70a92042c01040878206021a171c5cf03a104e6012804d005e04e459d424d9a56013209cc05505c5042608482c481c701b466240b7809a00942568c69004a01340278c0d0b9e0b940178b3b016e2fc401480910272038c6488d6b005e2cec05b8bf1005202441268709054e0692071c02501c60b940178b3b016e2fc401485d1088a3154126873d1b7e348464a413998d20094026804f181a173c172802f167602dc5f8802900a6024463e81391ac1038e17c8c9101c631f401285d1009a013c60685cf05ca00bc59d80b717e200a404885f90b2e16bc62a8d6b09860ffa17cc0b717e216740178b3b0052024417c824d0e120a9c6a642f985ca0244478424d849a0b960268025005e2cec2568c69084a324401285d105f102de0268025005e2cec05b8419095a31a42128c910ba2178a05bc025009a02dc171c4ad18d102de05b8c910b621e6c012424d804a013402782e2816f00bc59d824d186a05645d48309016d0936012804d009e30342e7802f1676014c048824d080a2f3c17285df03a20bdc133875885cb0094026804f1bde3032126c35107a2325a071c025094a0132027c06d0ee901360178b3b009a3034071804f03ee09340238bf0809f10dc0178b3b171e013c1728c55005610e404386db0e7201346068afb086e00bc59d8b8f009e0b9462a802b0872021c36e8ce30aee0fba21ccb8f005e03ec59d443785ca3154012802f167610a420f844885cb10e4071424d81c60134606802f167607dc0ff820317e230d41728c9081c700bc59d8ba901c609321e6c0430389038e5d480e3079a32421ffce071aa10f360268c0d005e2cec1018027171e013c01280fb0f061c646d6808702a610b42128bcf191231f463485db086d038e0178b3b004e01346068b8f009e00942e880e317e207dc2428c690b9e03ec57d87191b5a021c211841f18fa364c62a40e3844216c401285d1005e2cec013804d181a2e3c02781fb01f6121463485cf0ea217ec38c84191b5a021a026c02f1676038c64883ff186a0f345e7804d01c632441ff8c35005e2cec25d8bf1040e10fc4fd44bb808e0b9221fc0e319220ffc61a821b120600bc59d8b8f01f6013c21f870f1b5a021c20c85fc887f00940718c9107fe30d428a8c950b4e240c0178b3b171e03ec0278daf16e224d425d43ff805e2cec10683ff17e200a40718c91171e013c07d877d0dba) (ReplayFast.packedGroup 6 0x33fc036819d02d237b421c82eb1cce39ac0bd825f0c521e2426684e69bdb0d940db8e53045e175c67f8071033a00541b782bd1b4232ec2d584df02f60bc43c486bf1bda1a32729c1b703560e4c0338e8f19fe161c0ce8d61916e32ec1b78d60860b0c140f58e53033238f614d897889f308bc2eb8e3d19fd07ae1c981eb088206740b484f91d420ae414d89f700fe324c1b984f706822b9407c8adc9d47150c25b4ea183ce01c414d89f714ce26ec03f8333025e2bd2733c3931d5138f60368e3c83d7110475082b91d4611041c98ea1057205ac038813b03d6161c7338373025235b2737c461096d13e60338eaa88833ac40db8227045213e4220819c9ca706dc1c983891ca610e4175865f022610f46658cac9ca7155c1c4836f1b4232ec3078e6e89f306dc1c98e531d1e06bc1b782bb1b4232ec2d580c5017218a42c68585004202242fa44419d6206dc1138e8f04520e4c0cc84411d6a10e41758df10b5a0e4c0b58eb51cd6023c2f88cc909f13ad60b581af06de0aec6d08cbb1ab2018c04f8d6f0042123c65b444182d606dc1138e8f04520e4c0328193011e114422085f30be2332475a843905d639ac27cc66b09f13ad66d084e7896236442734eb38ba61afa6a3cd471af60982758c29b055a27da757c409095d3ab60328e8c9d570e4c7088e0b011a0704175836f04b53a3e0db8393007600e47474ea9838616b41764ea7800e03d227cc4f90b292f5e22f847c84172fe4582820b17ad3a9636a87829d470c842f081eb00da065a750c1e70efa38f265ec3930382048c17548b7817e32f2182c2af156a0c141a488b69d3f00e412d4e9d80d6351a6ccc1c31b313a6e004814e860b0c1445bc2ad143d0c1645b8305036e0e4c728c2b905d6049c0ce48b7860a22da65ec39302f602e471482ea916f06dc1578ab5076632f411388bb116e067474b823703b2397465d80b91ca132f655489df1d3604bc19a80650112018c5bd80fd01b62ec45408cbd099d3a6e45d88b7033a3a5c11b8e5d197600e405c80209c370bac70d8cba9d33003c0644305855e0c126bbc0671aed32ce0338cb2860b2ad41d8839302d606dc45d8e97046e32bc12e8cbb057a3a6401c8041044e0bc418280f31ae53a6611b8cbb1cba22ec45b864307fd3a5e14d8a808b8705042e14dbd8ac236f274ac3bb195d3a4e05f825a9d2304bc1804e8f99760dbc1754de18aba3782746c063032d11ce2a984730d4d3a2e03885169d1307a41b281e700e214aa6e3c3a11b8d38fe1df8e3e9d0f0dbc1794e8586fa1a92741c6890d7d324e0b48c9306e534b631f8d2c9d0316dc1794e7f8bd61a6a73ec40908ad172e33b85ca9cf732dc04b4e79837a0baa73bc3bd0c7e09fc2f08de29c8319dc0a84e3f9c8238fc6f14e75881212d26d5c36b06de36aa739c5410a8a125a738c1af1c5139be0558d9299e3190c6784e6d86d60baa735c23b06e539a63a78a789c4703147114e6787260dcc17581c11ad9399632f84389c8703bc7214e6380c6089a730c5570d4d397e1d5818e81cb03c40724e5d82da0aec6574e358aae0e2472a817681db03b471a4e5b8d120c8272cc123179d395e0d882ea9b9f036c1d58dce8aef1df42bb4e55999610f2729c12705d5394605f80209c9f157465b4c93872609446494e4d80e207aa725c11d02460082724c36f04fd37be2ac8dee9afb0e546be4e4787260dbc16d825a9c8b049c0d14e4381d20082720c2e70eaa01b46ac4e3f81c61d5471ec071032d38ee09a815c9c730dbc1b4837117d538de1b7836905d938d607380209c671c4c1774e31954a04c44e448439086211c2ca4e2d8c2a2932678c3bd19e138ae1c981270aba061412c82f09c530aec0104e27872632bc66482bd0b2938962ac83f31b7e13f232ac65502a1388e2b081849a2f345c1794ddd8d0e3772710c5590921387e2a284ae9c2b09fc70a82829c3b0e540b482b91c2d38661df81a0850f08f41434e17877a1a1c3408beb99922fac1b94e078746381a70ac06d1c19383e1498a0c9c1306dc11544bb8576047425d4e078742299a702c12705e533be1de8cee9c070af41b9457f8afe15ec3464c97992e0bca700c55d030937a61c98de89bff01c43aa4dfd996e35b26fac017029d37ce154829713ed37c60318d58996b08dc1c98cd3196a096a6f7c3f3092137b629784369bd309746f2c2d506e5378e1df86be9bc3049c0c24ddf8c7e16526eec6810b29376e11d860c9bab13340ea4dd3874233026e8c43d0226197c2814dcf8ad2063a6e5c4cd1a85125626684949b930e6406282609b8f0cc41e14dc5876e0dca6e1c33f0785370609b8569031936fe2a284909b7b0e4c09380c503091d3e309874e9b77155c5be4d978e9a155c6658b7c99b706fc2ca4c9786de098a649c17b05d530ae11b825c95f715a464b435187020d4221cc393087117fe02085fe923f01ac48f4167806e336a02cc05915f502760b3809c98530e1464947838712365a171c06105c51dce0328d7e8d2707f43c145bd98561a3c3498c2886b716dc1ad407580ea1dca025c04b0b791b7e1d98d3b0dbe1aea6dcc3bd0c7e076c6684db78a9a12fc2b84c938aaa324a66fc551070215bc66f8c7c9b6304940c244038712155c37c8ca302ee100c21e4daf83ae36026b2c5551ac936b61dd80f3032d36ae15d83fe9b53)))) (q (q (ReplayFast.packedGroup 6 0xcb42ab811905c9363e3d186d506a132fe004801101190bd6130825d0086366a0f2c04300820baa0dec2f5072e38e46f082f51c72377c0f28e1d1d9232fc0d081bd06de33de1dd8cf6837b0e5c1dd8b71037908f66c78e9b019506f60b4817b06e60bcc11e81bd0195398e25b8409099d181630284b69c73068c70eccbf1b020bd26efc67105e9363e00780050195362664a82f49b031b046744d39803600340634c93872e19c42ad86b4985b156424b85450a092c166cf8d4a840308045824b758a6a14425b8c0f31b5a1184321815107d312cc73784cd07d12dbe11e80bb0f21091612286a2908f16c42d682f085eb0bd44234b6b826a04bc4ed47758eea0a022c2c58b0b0a1a3217ac2f506923b2217ac2f5108f07943c9c2af054e291a394c7290f2517862f0868c84eb1adc13a44bb847a1d4217ac2f509760ae46be84bb197e0bd40f28b6b054e211a5b5c1510ce6387213fc1ad035609fa32ac2a714a912ee65f8643097632fc1d782f5072a05a4664855d1bc2049c6be8ecb192636aa25dccbf0c8612ea2ddc4671a2912ee15384ba879b0e546f08127079912ee65f83af05ea06640f289b1147e04bc19a83a909760ac41b7828304fe034c0e581890b360bfa25dc1e5197e0ebc17a83950caa3b1c423816919920dcc25d823d1d660e5470d85bb023a2dac01044bb85ea07940cc8ec71d6632fc1d7839502d20dcc11e8dfb1362211c66485950aba37840ed80cb0502034c423839502d233240728d3909752dae0ec8e6305012d6e3518d8f049d09d613a831e84e709cc6c0463b8c76377a589c4d50a5e15641f984fc949b1614315413b828204ec01044f981e636b4762807104f90bd60d18cbf03ca0bd476382a7075e0ae40eb831f1b5e0e2c1e988470d6e1a04343868904fe0a0471c8193037e386c3b9822685eb0a9c65f864303ca29544b5838919ea28fc4238cbf075e0e2c6c48cd319923b1c27c80ff020206746f183350cee1b9432f82f5149a1a9c3d186d502ee044c177836f057603b41414a4d8c8a192c5898c23185a11446c944f994aa25ac1c48cf509f21e0c37f87a50d4e1d3c30786450c9629345ad8b6f0ab21a445ba8b6b0ba61aa45b84d89871632fc1d781e501563b1c73c84f90cbe3b2c6c4864305053b2e020804305e113e615384f89cf30dbc11e80c7008239e227cca5509f225aa764c1e51d8f0ab415389ea9d8b0a0c13e85dd1c19126e2ac8d14814b029424d4ec3877e1afc6ac852309693b062b181690bf23aec30180d09b27364c0474e598ac20e5472c4e119c22382c0c24ebf877e051472d410b8cf6042a3bcc4d50a0a140429787789d7b13742a44eb3872a048c73c4eab8ce235f2752c7050de6057269cc4610a92134435f86770a4234e45284e9980e63642202c4b3096a119c2024e6782d232dc2b088a8879b386c1e682ea9c4f049c70dc2eb0b760bba2e1c3b70b85371615c8dc499b7049c6be82f1057a336a702c5530c260fc26fec229045e019c67f4df387a60ec40ce4cbf853607941538a2a99570f040d1414980d6052216bccab087907ae1a0815e83cb0e4c0f581e5197e05a42b18df30d6a188c30e82d7077a36e465b8e2685af07ac1c98cbf0ac637cc35a861d0c4605a40f281b71bfa0d1470d8e3f077e32dc6648e05036e0e4c15e82bb05ae16540c28d37017e02e41158d930041386e70d81a09bfb07ac1c98cbf0ac637cc71586b49be719c40f54d378ba23aca65fce1b0345324e1f283df0a0922de65f83c28e7f15a469b44418c6e3a92174c2af055a283216fce0b00723a6216ec141027637f20f2ce1b03ca0e4c1a78cd30346068415c83b706e60b7412a8de085bb07ac70d81a30ac60e4c6f941e58882386c0f583930e7e334c0d181a1195e33242b18e6705be0b740c28cb70ac60ba430e82371d6a397407688b70cd2079413e473f8882386c39f44419c361102174c39305d2324c1b782dd04b90ba61c9825f05d20612733c56307261ad475e836f1d56399c1784eab87260b6c7554ebd87260dcc12982ec9d77368c06885d91cf537ce33886b4888337cc2204eab84b2061270dc1eb07263aac1a48eb9036e0d241c9836b06da0ec470d4eab9d760f447554e8d97a63a3404644e787260b542734ebb83d60e4c75883af1d731b041e94eb7825a36b275ac39303823a4a756c6c119293aae64a81ea9d531af435d86371bb93a9631e86689d430e4c33786230d5d3a3e05881749ca302e40544e1987123592108c20d042207ec5fb41eb83d60ecc70c4cad871232b267cc40b096907ae67c81a103d633a41e88e51035607ac11b839319f23a3c0db8cbb03b209740ce88b7018a16042c686289d1f33e40f5819d02d21d1c0f58e51046e385632181510bc23852733c17b04b533e667c81ea9ca710745904e5183d6383e3218cd09be302040af41eb855e07ac6f6c29b14dd364e0328df09ac3130c23e478981563a920f5c1eb06923ac22ebc3890aae364a27cce550f05139e129837283d70abc1c981eb111e222c2738441036e13e415c81dd05d6068c09185d689f307ac0d082af03d6139c22081b70f1213e2273c1eb09ce06dc11381a10f133a3c157888b111e068c75685d7836e0e4c6b044e7855e07ac220ce0f14dd0c16721819683d70e4c22081eb036e0c1472881b707260d94729822f0bae) (q (ReplayFast.packedGroup 6 0x2b865708ae901fe2cfa1f6c3ed0a49306e73d8f4102062ba2584cb07083a2c2260bcc17083e306a7a0ce7b17093cfe2a2854304f309e42824ae181f203ec5704f3d8a8a150c28040cb9bd612da00bc0170012032a32ec2bd0cb9081e0f9820716012c8e0d48b229e77158c35a4f398a9e153450c4f378a9e15444694de1872a3782090c4d902413cae2a8854d1199371615e8f2a98cb05ac6e24c4f9e6e313c20f8c64964706b412e4b1b9e6e2c6c20e8b229e6f10942158c3c983b2ca45e181571839387e70f852c91df23bc46b4b5781fe2d5a76bced7126d2c0e20188e695bb2b740808b0a95ff03cc0ce4211872e19a435a41fd84222c0c0fe820f15fd2c0e1088b0303f22c3a79ac3951ce20bbc17681a91c950aee15d88d684f309e417842bb917a30a44704121857604825c7c567171e062a799c90f1b82245a798c1e501913cbe33982ec9e5b153c2a8854d13213cae335865c9e5301b42bb4f278a9e15344a54f23800e001407a413989da04e2786c6f9185115de2bb8bed07721afa0dac39303693bf61dc86811de91c06380818c9bcb159c5c7818c85c30b846f24bdb85722f6a776c36f06d20bca743c5b10b5a35c412f825d00823a1a76bc91505162412769c54f0a9a2762148c54f1d090a2614882889d63153c2a68aae9c530e540b48cc91c520dca73dc0fb01fa2ca26fac543095d27c62b383a51ad1279e1d58ba891df178c47342a98a8a12da151cb8301f62c3214ec74b0ae50a46151829111f60a7447542a385460a5c15489e0885f0204263842e8a1b1594286428993ce2444480828911dd279e4f38a25053e27c2474c00f1be9195e1c3865685230a2c14888e89a9316442c3868c93cf0a3414989e6846708cc6748d489cd30eac6d24b7596ea1cea3b2c16b0eca065a730c55b1a7a1ac2320c1e30c820a026a4c2e912320a5447b47d987121be465187831cc202ac77f42f982623a946d242339a7618f431b8ce905d2246417c88e502ca39a449883a7124a0acc3ec83b30d7619dc0ce8169071e19544a8869d0706198c7488725194608cc1b18d49121208c43078efc85f339a44988925065a066449288d11a7618dc31e8e6912621f743ec83b30d760be44a883911da539a649283b30d7619dc19e8ed91c620e4446889510cc61b926f6c72f06e50ba61748ce91d6119560b48e7a85d33b5c174865502d233a46f68d3b071e0ecc1e986370c7a332435d8329069219dc73d829b14ba26ec5408a6707520e0c15981371d2229f473487249daf0ee432a8f231c630e3c76b4b6b96d638c273dc5631cf53b7620e81669d4f0ea47864d8989ee0c4a6a0c34706920b12445cedd1a8216523c9c0631d4e023a248c5b70391012e02581c90b6e12423b2cf1f06e518e6008814885d319540cc82e90caa36240cc8da301a217641df81690f260e64664888b069637b411b863906e63bf478f86591dda35643b280e303763c962d58228911719540cc83bf02d21e4c1cc8ded046e009c1b982bf055e222c749c1b91d253c8e6748dec8f271e4c32a4ec1877e05a41ce8cc91d813c7e18a8f1e9e4300e46b74011802e004407a4d419a82006c07a4f1f821a3c7a445c88f111603b278fc659058904de1d481369c470e647114ecf825e3b3a6d8c55d073202fc6d84f1d8ab21252784c6151e113c6e1bb82d28933126424b4f1982d2355a78bc3c103413c560a28dac9e270df43534f1189b61522787c55d1a2909a613482fe9e1b1c143938e90846708cc1bf83629e170e0c784c6630d453a46159832d1d213c1e1c183f09e0b15ec2db8dfc9cc7398c2594f03865a0b4a734cca31aae39a23c9c1990f2538b67168abf0c2e2952716c6131c5934ce1cd8d329def06e477b4f0187360dca6f6c2af1bd93b7600c801301e93aee1dc8efb0c6e1afa74bc3bf02d6332474b86b28cab068c32a819c9c7b190c77946558caa33c40ce8e3d0caa156c75d4301865a0c0275dc38d076605ac66486c10f0e3a5e30e8eba9c7b3a5c71e44838ab2152424185049d2f3a5c0de8e6f1db93bfe307825e9dfb33241b9825d1dda19640dd85949df716546ee863d0d7d3be6020812a9def030c12d465b8cb613741624e1d8656387277ac2c1063d0b4615982d09de7075c1da8cd09de32e2c07d8b329ddf0b0c1b94eed8b22007c1624eeb802e00240644e0f8712383a774c32d059d3b9e1c1874e9dcb0cdc45b83509dc706a40d582289dc306e4061825e9dbf12ac68a4edd85362972768c0390191195632a8ed11b021e4a76dc3390785335e098815c959308a4564822c82e7335c0b94e8387723a0a76cc3ad1daf0d1c1e946678cce1b7a76ac043044d3b4e2ad80969da30a9c14d8a2a9d9b075c013828104eb0dbc13a4e499d9a009a6d7c18b025a24d46d786b71c913b3e1d486e7193e0bfc0c481cb01a609f2766c36f1b5d09de26c84d70589029613b80a48cab19541538ecc959300f45644ecd92d606f47378a369d971bfc3d2873a9d930c4413e4cef8c8633ba763c5f70b5a140a74dc5b104bd39e630781d49cdf155c661cd8f198538e62ab83509c3b0e841e1459b8712155c37c8ca30b351e061d782370f01383e70c8ccb0e9d37061d48dc09bbf1e6439d47819c2a383a2cdc7830f021a9a27cc237077613e209bc1370ad20c042cd818c9b370ebc1e942e58566) (ReplayFast.packedGroup 6 0xf7c1f083d50126313a20ec8a90c2622ea1eac5810b0e10641ef83e1163617d459a41d589961eba0d9c80b0b1a16043ff86290c260092099c56707521c02042c4cb0fc500c601884190b0e16041f08421010a10a420d8427112e17d45924085884204cc04281b303aa02ac3c186ff0f4a1f5a111c42b1ca507560998085006216342c3858107c2164424981d50dfe1e9468685e30c1e11d44218b61083e107412f8adf04462d8a0eac13309260e247ac41b383e20f7c2b9876d0df2328c1ea8cad0f0610f4686802d0156169430781d5039e1d0c36681b300a238e443781b7107e36ec3e84421826600c420c85870b020f841ef842118761cf458c84250bea3112210c03108320f841ef84210bf630fc216873d162d10860188421084610641ef85fb0e7a2c722fdc031012710642c385810be902160188419002a003404981330062021420c85870b020f841ef85fb16322c8420e87a88bf710642c3858107c220b420d84270bf62c92416c4190b0e16041f083df162e10842fd8b1c810b04cc01884190b0e16041f083df105e02143b685730852108c21685fb187d021601883df0df2328c45287831a1a02ac30781d5010a20b2417c031010a20ba452c0310832161c2c083e107be3d6c1ea8c3b084a1ea62fd8b3a82671ea4099489d999632b244bc4190e791ece7a18c288f5312e41ef87a90ae61db437c8ca3195a1e0c21e8d0d022602ac32f8c548f5300c420c84ce8e7b0054006808e89db0eac6b443018aae169c6864031806204ce7378c9080bf0acc18040318f6615cc02f8031112e0f7c3b686f919461e0c68680ab0c1e375202fc05f02661db41eac6f919461e0c23a8d0c82671ecc2b940318f6615cc02f88970aae0f7c3b6876f0df2328c3798cad0f0610f468680350062197c3078dd10e7a14bc39d88a510de1f4465681150f0602ac08987a907aa36ec056883f0006325c03d813303d620b202fc7b3173e2e6405587b309da2e7c44b8c53160e0f843d983df09da30ec6268b9f112e007c2b9889d0eda1d9c6fa8ca31ba210f42978661123e229435b8bbd189604d402f4c5387c6350a276c4ed0f662e7c5cccf610f0513b63d98b9f112e13b426687d1160f0e242ab8ced0e9e184c29d85a689db02ac58380b1015e13b2583c8970d3e16342c08d3089db225c26687b3173e2274629889702e20f7c41f85730eda3744227852f09de22942b28b0709da337c4168c9710dd2c1e03f834117322c1a44ec89d022632b47b0c6f91ebf1db42b9489d913a0a7614e87a2913b0f7c1f2889d0879314e1ef87b3173e225c7af844d0ae6314c3b68ca30c9634327afc3df18a12e7e34f85810b221f7464881bd0cc619d40b8801f001a0f7c08c812b173d1ece44b87b31ebe12e42494f5f8f660e243eb87a30daa3d666b287dc8faf155c39d8c908f671ecc2ab8f591eb61f5a7acc7b30aae3d643ebc76d0fad3d6637c8ca309720f7c3c180ab1a1a183c0ea8f2b89961f423ebc52f0fad124e454855909251f5e3eb856e8f671ecc1ef81710d3e160400f800d0b221f740de86751e5532463ee81bd10ed1ece1ef87b31eb23d723d9c7d70ace12e426583e119220f8c3d9819309611f5e2b284cb0fad3d762ab856e9eb70e2437c8ca308e61e0a7acc76d1ba31be46518dd11959332e6658d0c9197197c0898e34913b197c2824897913a225c70787cc913b232c44e856710362dc4644c85105361f32465c8cb0972322444e48cb8aae0f7c44e88cb0add32261ef857319121db432f86f9194632b43c18d0d022602ac62ac60f1859124e1f183df18aa124c3078f578156175a385c05500521c2a2d0c3870c2a153c35340318b4200c26a8c1bd11ed33061c48cc11a1900c60188d509227107448945d58baa08b26a8c4751aa132962e781f300b232942d44f5584923532676c4bf0c2633b27a9c6170c2a252a16dc5d10bba08aa084c2db02113b261b78ec89ad3132c06d8d689ea30e1c30a8cec9ad3159c2a78d689a2704bc69f832d1d492bf62308d12841700ec6a541f5841607fc0fa8afc97570b241658baa9e9f0b345cd4f378ab2125a2a1c5450a8613f2795c12b0a0524fe26284cb127d39e61b683d29b5704bc1d48de4992f0e4c0db8c969913155c2b58cdd0879232e3b686f919461e0c68680ab1cf105fe644817f0c51199e15e863b1b5518862a8866711923cac3108b710532230a310c5510cce232479b8f2b0c4209947a746218aa2199c46488bd074a188479b8671118a0ddc19c878791960f0a333c5510f561ebc79b8f2b0a960e4433686c10f0e199c3584f4f854a2302465c29d0e6d188631088cb09723cac2308f4a9e9b334c6ab4f4b8c7a12ba465c5510c42102c46546218aa212e479b8f2b0a961884465c4c51195188623087ab0f5e0fcc5ef86210c36165426b8cd30a91183630d860c8cdb188433686b49db70ddc76d4f498d820f1a7a3c5650add3a3e2aa8e8e98fb0e0463e44bb81d612ea7a2c02900a10c1e278830687ff09fc1ff4ced8a9e33b245bc37b116d3bbe0b68eee9b3316b46cc40738a3601ca45bc8b702f1387e2e98e1e93cf036c4f34f439996178a799c3a51b4939ee0388d7e993b100c3c1836f1939397e2f18900967f3ccc46c4ae981b6397a56dc0fb01f203f456f44178206040456d407380e6105a380c7010ae1))) (q (q (ReplayFast.packedGroup 6 0x176c71047dd8812149a02dc23704fa331c02d825a87d311841f4450b8a1610c227ec50119c213f23ebc4d51b291f46752818c84af102425841d38c7a18dc2474029805207dc0298d0f03a5094e129825706e51f362e98659091d02660fd80988d6719c43bc8c92812f17643598603012d176e30185db091d1a3623386370965199e5ed868c801b003433347c5801a3cd2108c00d04211efe0068e708f6b003471447af801a39823bdc00d1c9504ee006813a8e03003477d46ef801a3aea31dc00d0c75110600684408dbf003466d4405801a1012182c00d06091a3e0068ea881cb00340724669801a390a076c00d01d9195e0068bea8b4b00346ee4595801a385a1ffc00d07fd137e00684de8b23003436f458d801a31a22c3c00d0cd116060068cf289ff00346b64493801a34f204bc00d012d123e006859480430034010410f8716124a083c107021d121e6c284fe87c70f8c30a861314650f8e54b861714710f86047803b03090d9e19b8b1a813f0034130825d013e341a0e3ccd306e506ce1d986be810b0dbc1b482ea80b700342db84de8003016c0008d6a801300246ce4031801a3bf431d401f86f6371a006c00d0365006e2658572802b2f443b6400d810a121c006841d03321692006c48706ce003400f87af0062115c3f1400d803e0d9c00a800d003603241f081c701e90f8604283e107c612da243c48f0332123c00fc581010a0d9c2b582371ae60ebc0b4838d0b0e007c00a8591160e05441b98cb70fae362416284871b4238322c0c0850b1a161c2c083e107c6164444584b6891f02140ce841d076605ac6f188a5091e0a6c58444878b1a16042438628891f0d9c1c680850b0e007c00a800d0b2235cc11b856b06e60c4c1628e0d197636842478d6e88df0eb42374455876611522b5c3af19a10d9e1b38085083b1b0469d436790ee0d9c25c841d0ad600c43f585fb853a16822b5c5a5054e212a237c3430e2d08261e8822e840b1dec102820903e62fda1efc2b9068635f21b3c08507c20f8c257420798f2191c63941d5840e0142067c38b10dd02d61248b5281273d8463e40858126033c042855f114a2c3a042c41d01260214067841d016a024a067c41d163a024a05ac80703a9024e05a809308de229420e855d114a1564452855b019d024e04987010ab61b0a05ac1a1012721dc04986b70d8211bc2c685810c56107431a8d3907be0d9c01280b5109600c43f540b58fba17ec2d087a10f461b4c3a582a70ca215ac3d787d10d1e14ec05a86568bf70a9c3f143678bf6212c30b88ac8127024c3778cd306cd1bbe43b846f0b1a16043158d3907be033c20e43df87c60f7c79b446f90ee068c321846f083a00c437787bf0fc615cc3b686f90f8a0a543da47c5876610742a8845506920d443e246ef8126190c2378031001a006c14d886108ae1b04064885501622d9c25284cf089e2d0407d8ae288df1fbc14d87ae838f08dc1de858d0b02007c0068591071a334c130825b06e618a422a8d41196a071a22bc6c11a65033e23780ce87cb044c055817486cf0f8c1ef83e509c604e441f4093812606ce43b81a2812721dc1b380930366115c26687fa88af06cc1b380930062115c26688a088af06cc1b380930abe1b0445284a50c86133465b88510f9a206c06d8ac4836706cc3608877003e00344178c95025506ce43b83e107ca115c35b83d10a4a06cc3f18643053621820d9c58d0b0218a420e87dd00621ffc0d988030c263d1c613876d0d22328c350445790ee16342c0862908ae202c3ff86131915115e43b8031115a003400d80c90fc602c45b6445587223ae21b3cb0716860f8404983df06ce115c644436787c2005400683df011e023422a81f1043a08941b381a3100e1f5c59a86c318e10d9e58383e307c212c40c9841d012606641b386b70d821bbc0ea808580620212377cc6f18b22ffc3778bc296870f841f180f309610d9e1f083e307ca2c1c1d98da309620f4c0c983670a4e0c746a44b35963a1072592c15917292c7625f8f2a96373ccc6508cc4962f153c6d54b0f89722c1a584c7ef00622182583c3e1002a0f8c00d8d5b095d24fe25f893e95bf109458c491f8ada1cb43b848bb82623792240c481078522a6786876c914b05ac65b488f849a1db2421c29d0e75201e0b48561196d1f762a8854d0ffd124e73683d2885710ac60b8b0e883b1f7420e88a5111d10763ee82e90d8232441638493100e05a4421858d0b02164433a88bb0cc622a4314841d174e05f465b48a988da399a452c2e90926201c1e087d70d85124e5d688a5092608ca1f8cb4516860b2c12483f089271b0424948a5858e3242421c113108621de0b48e4e9087201c08c884310ed225e1ce818490df0d0c65348439086124a238c38b08e110ae584842508563042421c3df07ca19c441fc55b0a0904de159832f0cf604da417c3df07ca20b62ad84fe8faf05a42b18cb68c63368421c447185720d0c17740cf8ffe202c2c68581001a0f7c00d80cf0c621fac2f186190f46315c5b9874b08e215ca3d4c37d1b8d11be01888ad0b1a160400683df0036033c318884b016a30a45af8b730df211bc7af473d8bda1a62380ccd3196d17ee3098615107d16963d780310fc5168e1d78d5c892700c445d442d8b463d52210c24919490f561dc8ecc8127003420c8015011e) (ReplayFast.packedGroup 6 0x1b7a202c00b08090c16005830485af002c16b40e5801603922d2c00b0cd103b600580ec8b23002c2d2458d801616422c3c00b0b19160600585868927002c2c0448f8016124a18cc00b091d0086005802080bb01746fc41f786321ac2099c54d026507d60fa8bf917ba07dc58a47df89963d423e6cc9f0bb51eee1c98bda83b30764078828087db38bc1f645ef8abe1ad2041c5ef010610ca18bc22d007a08a2188c31706220dca088c2bf02211eae26b8afc8e6f0e7479d4701889a14c205ac0b518f91bfe09d8dac8dfb2e740a98b0c84eb0ee413a46b38ab61aca1b3c37706cd109e0b58e948447109c111436b86d63b2204cc053013106be0d787cc8d1f00ec5e941078082041a336c55f0cd9163e2d68d868b07187c6ed42dd86e20b7211ec8e90479147e1de8e1489030dfc784447387721c021e5c5ab1e09042e19a810a873f0cd471d43758b563662198c3ad1c610cae1d48e9086130e6c74b42d787721a3a148c3f30f2909c63f186ba847f0e441d981aa838f13540d6c52f0fb906ae36087ef083906a6184825e818f0544321823f0b49007e2a780c7143a007c4d288f9026206a43b5801a8353153c0638a1d11f2007c4d285350a66327c3ad85db0a2239044fc40c78a9e15444b081691aae3ce200fc54f11f2153c2a88961055e06645074019890215ba005c27100160e346698018803b071c5c8826d181d00660d681af07660dca005c00b04e206b40d480191646097c37e839b073202ac00f80c7112200743fa40c7803e02ac063829707461eac3ef8557067222da063c7ab10ba00762ab8ecb0f05006600580190532031c3dd40198c1e09c42c78583003a006444881ab0c5100763078271035a06a412d839b07320e4c44887f5003a219a0d5c0ab018a175c3fa400b85ae09c40d681a9052205c400581ab11220cac37f87a51a1a183c37e8e6f10cd0cae2ab81ad03521e0c1a880ab1972219a005c1ab00150a4600c827103560b5c138858f0b0606b40d482910fe90b5e13882d702e232aa16bc58f0b0606b40d480190f560a461cc8b2304b60314314424b877a0dca123c32b05663c6a0d5c3af10c10066138839b06ea06ac1d98018835709c41cd8375034103262a284a70a49031e157829b10990066428819c80270e046b2400b8016006400982470a3e0322009c1ad0352004c123839b04b5004e0d681a90722096c009401f803e219a05ac6f90eda369a00fc87310f21eac2a8837b052206ac1988863018e0e8400f816b116e1ccc39b8ca30e963d1c1e5857308e6355c05a41ab8f5621cc43c824b078206a40d5887106ea369c1cf87d90ed9092e19f80c790e61eac43c8291018e0e9412542918aa20dec14887a30f4a1d2c36b8f471b8e21c443181ab08962042125c55706f606a41e182d7198222dc399824b0fb220fa198c3390662218a3d5c2af0f551f2619587c186fa374c35247b799ba3d1a33ac5671a7d0b5e16b83c28c5719ec34b437582d60dd22c9cb37179a054c5d241ab876e06ac0d781451a31112e2b383f18a9e15ba1e5c8af10e222cc2a786631d090dd61df8cc884e3004c123426f8ac6225a123c247055e0a943db42478f920a9c41b41f3870e33b2009c3b30025071e138826f16fd031e3318810816b198c4354013802606b40d78391038d02be223844f0a05004e00981ad035e0f2c0e34013815e004c1c588490b06164c33a883f071620cc1c787e903520f3c71a8c3917e6044c5d54013815e0f3c1c78013018e06a412580b4818f002c00c80c6815f06b40d781c68027334c6648013071e0e2c3d587df0f8200762ab8d8f1a19004e6698cc9071e0e2c1ba800b003a06a400c80c7002604ac0f98247015e1f9c4138831104a1e0c2ab81190dfe1e941e583f0848f004c0d581a90796089a0f9c01d001604ac0d581a9053e20bc03f8aed03e62bba009c00b0026023412383cb1dc5091e437838f071606a4225810100a2091c2c1800b003a164c095882f0cea20fc5d0444b844a07c40058019018e163c2c18013003a06a4047812b0832112c3158b5d16a22d646ba8b4890df002c00983cb1dc611440474861835a06bc1c681c68a3f189c1cd8b228197147c065419b830e066a42ac3811dc921460b4839d1991212e0408160907f20cc3318848905f20cc08c87e890171a240a840af904a02bc3f3405b876a08dc141816907320dcc15f82c100b602e405f80208f7f06e4113441795b6105c57380ff167903ae7a989050c26242a006ccd3075e08dc1c58cc9195e03ac3df800c900f201c57b8bb102b22e4a403c80715e2055c5cd480782aa054c58547bf875e0e2c1e9880701d6096417882371c0616cc3df880b1cba0ffc05f8afe9017096417885b30d56332472e86031a5618a407680c503391efe14184df04f9003637e81c300860032075c747075e32bc11b838b1976096c0e0880b0f7e03ac762481b837a250a405c38b046e096c1d78d8b0b6e380c664863b1ae601b42b54807846e0e2c1d788071c8e071a403c3af046e010472e864307fd09fe141827f01d9003e00780050191200e2048d448c1b189c6e4423f847e18323ffc6711c56324a3fdc6431ae51fbe04b86ba8fc71a1433f848e8bb7159c57444e58abe19b40b58afd09ae11842598d910fc6176c27286b48fd70e742b18125179d1f8e23084b31b22)) (q (ReplayFast.packedGroup 6 0x14366ab87ce898f031c148833b116a131c44482af0fa9131e14883578ac608fa19dc3571162131c444833b10cd131e3ea84c711610d5e1ab833b06ae05a43af888b0f96355c28687ce8ebf0d5c3af84cb0f5a204c2a783d707b6378405585730eda1bc465184790b4220746de880e8f5b153c42147a78a5e21223afc1990ebe1a7c361475f82d20f6406883f11ab21b162ae8ede8b4f355c436453f8d861aea1abc1690a7e355c1ab453f82d21f6c0de8875106e355c453450d897e169a263c33b103e006c3b68ca30b420a5c4208cf110ad0a8e1ee83db02ca159c646411d89ba04f408e87a68523031c400880507ba0f641ed82a30fca05942b388510fee0ecc263829110121b0435d8c8d15aa146456b429190a21fdc263880505461f942b38290898f20142a5854f047e202219dc56706750a8e0d187ad100a132c2b982a31b5a0a6c3f642a3818e20043d6880507ae0f643b88723085e1fe43b786f3025a05141f881930fe60f4419a815f0a5e01e415143f19b4614742918c6686bb15341eb83db10ee09ba1abc54f0aa6229a148c69d05210cee0b283db07ba1a742a786c50eda0fc2148c3dd07b6059464640c78676031c096813505221fcc1ab87f70fce20242a7856507ba0f642b787630ed61fc43ad887108dd0d5e1488caa85fb0f741ed856f05fa1dac1ac83570a7d0a4619d80c7052204d409684c70a1a0d7443e80a110d21d7c44987638a9e1edc39d475f8ebe221a1aec12d026a14341ae854f105e04b43af8761855e1f3a3afc1690fd63564383c70715f90d762b2856f0eee1b5c1ee83db0ebe32341ae83571b851d7e1af83591b851bd61eb83dd07b62b4c5688c8c8a1b159427dc54d0a1a02ac6f0875f09f621941db87c30a9a13ec0558de10aba02cc37a88348ebf02ac2ae887d0f960edc05988390deb36c41cc8185023e0c12286c54d03161f2c3e380a10f8613ee1bb833705f9131e19d80c70522068217ec3dd07b600641ae835f19190a4609a8131025a15941eb83db071e066444588150aba13ec6f081851026044c148881d0a9a13040c5856f01661db417e880f0de2124c11c84770c1e0982148c55d071e13ec0c281131bc2204c1eb83d9052215cc3b882fd0e46124c21784651b962062148c4b9098e0a4440c44fb8aca02ac0c5881d018a02ec060880f09960eb41ee83d90ae60a7c3b5880d0eb60d1c286867706420c8c15f81dd00410bf61ee83d90ed61dbc3ad86f30a1a0bf433b880d068e2b620c5c3d707b615342608872818f0cec0c580c709f60f641ee85650a1e1d7c3b785730ade153c43c87e709961f2a27dc33b07b20f742b2850f0ebe1dbc2b9856f0a9a062c3b186f509f51c1e26c85a489f70cfc0ae815f0226040c3e78e230f71062e1ec83dd0aca143c3af876f00361eb2063c3d907ba159428787630e0e1d84391816510ba06346e0835f09f6152c2a6854f018e1fdc3fe855f1011031e0c683ab0316034c1eb83d9018e2084217823f10be22ac675889e818f224c43e884f110e0e7433680c690430e3c3e787c70fc219b436082d68677201419d88210332211644682af0fb51d760898125023e057409683048b1312ac2c485a4867721742b4833b111a1d743b18ca30e0e1f6c6e78afb037a216c069887519d21fec3608845090222e2445c1990f6121e64118199112521de0558873923e11e2438c6770a1921be43a81bd0fb521ae19e869690cf066440f455587ae0f6c058855508f1218e20a808e906f0e0c41b44fb87ba0f6427d48619a6e17d23dec2990f791d4e37a875281b7036c42f45a787ae0f6c2d3485d8ad20cec69a8f3286030f5c1ed83008f730a943dc45a786fa154c2d34851855e1eb2426c3f718b5118e1eb83d907e62c4c2318c3d081e123a424c3d707b210242348437187a0fdc2c3483f86aa042a41bc3d707b6130c2d3c6130b4e1d3a3b4c3f30ed2197c71285430c1e20ce7ab8d4289f713ec3ae850e9063224c417c2af0fc1209e26a88258d12365240dc7af0a0216e62dc8c5a90233abc3f7c6b71b29170e3098d0c8603184c180433b87ba0f64098850e85fb01fc19d816085c30e2c6b3402985fa00a213ec25105c102861db8de10332170c050827d0fde0a223fac0ed032d0f360de893a85d737840938395079a094417547ef817e1fa2050c0a11b5919060de895081430edc0c98de1014204ec15c8127072a010c17986730cd609f40b48dfb0c820c6213ecde1014204ec05f85c303320a22050c7ef0616064c2e18de103320edc05c80a104fa0a223f7c5c31bc20ae41ca83cd03ca02e409d45c39bc20ae41ca83451d66319405085c3027604823f4c12106091e5e64986711a2d170e15c83451d66170c01041ff985e2ce40ff8c0a8f131574249850489f70f6c1ee86c488eb183c23a873709f613d460a47698ab238d421e81130f461e243cb406f80de1da22c7c30f0b1e0d2c3f3c55b047d1f8e1da83471205157e1d983910abe002a302c81b152106ae30186048017002c0d5423f801608fa138c00b04e1031e00580c68dff002c37f44e5801613920e9c00b03a51ebe00587e2812f002c04b405b8016016a04fc00b013d00c600580308423002c108477b80161eba377c00b0ef5195600586548277002c09d4473801611ca36fc00b0ddd18ee005863a8883002c22046698016) (ReplayFast.packedGroup 6 0x2af4528860f0663031466c4269849a015c14d8a7c849b334c0ce805706760cc41ac824d0ace153c6d584cb0fbe15c43b68ca309160ff42b3854f099615c43b68ca30fbe0e3c1348747055a1cec4ff426987b609a2126c5670a9e0ebc6d5824d07a2132c3ef85710ed61db464f8ca306d60ff651e873b001a2a1a1b5c1d706d50d6602b8359055a26821acc4cb0a9e0a9c2b989af0eda328c39d835913810cc64ee84cb06620fc61568a1c8663159c1d785730ed6327c69f8aa706620f660eb834706d70f540698dae86770674669805706760dac2a7838f07b236ac225876b0eda327c65185db0e76299452d834307b72f6c15c82ea87b30ecc2b3854f071e36ac12683d108961dac3b68c9f1946176c39d8a5b0fbe28a40db8a6506c62f6a126c1f1071e0f4c198824c86d70a6c4dc43639c6e021432f817b1dfe1a8219dc9dd14fe0c262ed84cb17e1043e0db8cbb02f6043a126c54f140a112c1a4876d049a2a1a134ca53146a153c447844a82f31c0c38283630e4e09a2086cea71a7d015e02b88e302f224e4152810c831f1c1c27241798fce015c47181790332233a0bcc94f00ae238c0bc8cf116e2241c3d9894682f3253c4a68179120e1ecc3a68615128e1e8c2eb84610e9602ac2b984b9098a0f620bcc917071225340bc818f1299066e1c68bdb068616440e18e36831f11847378923052a23d40db87d90eda15cc25c84c50c9a20cc4a04179928e1d3c25f829c829f1b04760410d920e33c419d40df821a168c1b58071029d03762ad830880af25340cd805706be05e4360893901be245c1ed89470a9a12fc06e89f082f30ff406fc05706be158c11f849480af10bc02b894c81bb034c6774057929e0374467816900ae245c2a7819b089636ac3b6892f19461d1c39d892281bb253c02b89171b52015c48b854f03360e342cd8d5480af125402b88cf0756153c2258de50ed604b464f819b073205a42a78d3f089624bc3b68ca30e76248c5ed846f05720d0c11d8e270b21015e1c483ab0a9e066c12187d319da251c02b84610c1e0fc464f818f031a037c06e8d550df2328c0bc4495853224e21f8c54f0dee1dac3c18571015612e468e4057818e0eac2eb8d0d0f321e8c64f86d5031e0634656805701ba0fc21fecce9122d066e483849503360d5c4a68567120e253c2a786cf0b41066e0cd83fd119e241c4a6856707ae157c4a34495854a24e21fec907129e0ff4217c56712990ff6467894d0e9a1e8c3a58f5c82f3031c1c48557195a05e43a783f1820a00b42e043dd89fe1d421edc2370c190f666a1894087af22a46db435f830e06721acc34900190cee14c89168193032468a4301867e006207bc3011bc5031e06380f717590c062568d5885470ee4344853e83171b243c241638a5e13343b440f78fce03dc0b18bd5018d058e1fe80c70aa20f741ed869d02c632342b2838907ae0f64151833b0316228c2ac83010ae61db43b886f919461c8c3c186a7085e02ac30784951131062e19d83fd018e1544151816b07120f5c1ec8d57031639bc2b98d970b4e1db43b8883d0df2328c3918cf10f0632b421e86a7085e214c05581130cbe183c44a8c9708e214bc204882b1d1221fc0e68bfc86770ff4063855107ba0f6c34e8163191a0a8c2b2816b0a1a1f52180c3fd02d6159419d42a387fa031c25f830083170ff426587ce81ef0a8c411816b07fa031c07b8565116a1f8426585730eda1bc42aa818a81ef0a8c41180c707fa15440b183dd07b20f6c2b78c8d0ed61db43b783590eb61be4379817906be04b428788b5028a0fc4440833503260f440af87e101ee2b0a1afc0c707fa15442b7876d0df20f741ed8163191a0d640bb87710e460f5c1ec87e11aca10bc455889f07e61bd456383d102aa2b2a151c0c707fa15442b387c7054615bc34e835f0ed61db46f28c9f0df204b45f3889302620d4469f88b510f62204344846e8f8f061c06383fd0aa205c4151819f0ab60f5c36086b115a613c456b47c38c6e09c23bdc3910ef51f061a1800c8d630e4436086b08f7b11846e547b988ce187464d43fd8f7222e43f38bad018d0d766f184d506ba35621fdc3fb07fa074c383830507d30fa46f147b98f72198c43747b9818e3954063855706a221ba3dbc6c305d11e9e089826e8ef3161c0cb4761899a37ba3afc0bb01820082359c5ad0b561cda27dc55d0286161c249884c898f198c3e0433b89961f5425f84cb0a190a462ae84d50f4d036e345848e8137026c29640c78522031c19d80db1172158c11f884488ef09bc2b187790e6d11d634487b91d050bf609386b304dd036e14884c701b6152c2a680c706760bf411f84750ec2221a23ac4c71e320a42231c4d5077e161c6f1819706bb12b429642fd8a9a05a40c5cd571155036e26380c705220cec0c588310332208c3f082a31b560d7c4408ba91016036a0c5c2910ac608fc263829105fa1f2c3db856302d20f5c1ec818b0ace205c26585730ee21c8c217875f1105062e434833d0f96158c0b483d707b20f6c2b7876d0ee21dbc37887230de610bc44184d50a5e152423188870982062c1ae8477022611d40ae834b034204b417b84fa8f73129c29647b78f960f5c1ec84cb0ae61dc4391842f11061ec62b184d50ce2049c3d3c52f0a010bf619f82fd0ace0abc3d887bd19e21ee23afc7a71a29))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc4134869899e21a420b486d828e04fa434ce83027e0774280485f9046219442f486786ca1354173852490cb14bc26a88311b2a17cc35b8e6308ce1eba431c9bd0f1e26d242fc3f10792208c2678851109e21766ff822d1a6e1fca42dc0070f7e367a3eec00503721f7242bc97b0e7625ba429c36f04760c8434183188db33a0c34486d903a51f7610482270be233fa295c4090a561f7435b82a88f7f1efc3bc485186ca1012424c0c31091060e1918321042e060a3dfce3f0f7d213e25a877f109b1adc2964849817a03142c5476788121d9a32dc7650cb61492054c3c9071a162c0ce8239015232ec3b28dea827f2d3c0ce81118b4e05ec09f81108fef06ec3fb45d5837220dc6fb825e8a8f33fc3f944058baa1fca161c4b509621adc6f541e9882a104c1b281e9096611a42a383cb0bea1014114883704a60b0c01041e9882a07a2422c8431b6607a2421c3cb0c061b0431441e983d2097a3f9c22d0fe6089a280c22d044e16c46934307860e141216dc22b05b633fa243c4870a01210610f8d708b1306ec115420d8c721f720fcc589041a07e241ec7c717150806266861f1bdd07fe0ff8201162a080c5fc44f99e2a13e241cc06d00c608b2051c1970286023c3bc80a3082d20de0dc8228906b3bbc18c41ab906a35c42da81aa906b01141fc804c90672d3c0ce4831845a20be20484d5086e0b9c6ca482b83260672411c3d107e1204e1b782391e61081e103877d8c8a192c63a471182da1c422c5c19d07921de2026c04d04bd14560db8e3719750b162c582c5079239aa0f4c1b9011d079e1b2877d0a2a079c0f48e8a81f303e457580ff168103e607d80f915c507e60fc8b0088d708ec010846b1025208620b881f82f6201a40ec81704c206ae0d58628903324fc403481784c216dc12d41fb980e07ec59948159a3e187a32dc65b06e5204e01085a70151203e2a7854d14f520363ee88630a4d0c4609f84ff0621202605f8f23082d1b7636e8f06900b0acc08c8f02900303446d1867f03a51ff62a08dbe8ff30e841d1890e8fef08ec18c47f58d6e160c3d747f38b6217d207bc51901ed1ee61cd855b09aa19fc34286b70c3a1ee424786b48fe3129c0d346a9883e31dc3548c4c8ea316943a847ed82da3af21f8c3f103451d463a880bd00411fae11d8260849708dc1254589961607ec5fa43f1834205a426a855d0a9211a42338db1077e118c3bc83f10d0a162408f80d10d86123c23b47e580d633ea3f0c4cf127e31c21f8c3f106091f3e19f83350f9d1f6e0a3813f00411f5619a8a608fa711341164327809e0c9a084c61f02111f3e19e8a828f973adc0ae462598b63614148432785720c9a30fc6250c3e0c623a8c7510041080610081fe8f8f03f407c8b6684472cec1118adf18751e160a1858709fe02a238cc0b90e311da61dd87f48ea313fc3c84719817e161a37bc2370dc51bd601d826e8dc70e6474946db8552149a36cc4db1b290dde1bb8e1c8d9f1d4401045a78172169a0e6c1cd05fd1b2e0558bd6805f096c12f85ab005d0fc62d281430b0e13fc1f840dd801603740ce46c9869237ca06ec0830cb20372363c00b03391a5626585511ec22df221fc085087e0bc2333c1b71976097c3558e3689e70f141a484f28cb315e43608082801715e41d980830af2158c00543dd823e0f74249400b8722002a205c40b1e95125624a87188b4f02fc010457980ae15e42d343e9873a05a43f5866d0f561c1c0e983e91ab1063e1ce8169031d09fe1de823702d23c041cd8eb51b42397470186230c7609fa2bcc1a100ae33c42bc461d8c46187418c45e1876a1a522d3c2a70b4d17066688313862619642f045a7855e29122bcc29b055e29b22aac60f1ce5143e01582f487f72bf426c87ab077e0fea286c4950a19084e37c8c9c8403084c10042638ace1b642ed410982d20e640628e2306e6042413140c7818e1b2a001c0c70005143606386e289cb031c2bc4495818e1b1a245c5eb0d3110ce3098d60885f04045a0424d97d21364072408380ae020c12682af15610b761db82dd032d093612682af00ad093602b843301060934217854f099633c452287df0b42185429d87a116e21cb436d8aac80bf0e9c02f442f810610bc53644799abe38241a28e3e8867015c04182af15650b7609d82dd07e311a4728433b81560f9c23c4269818a1ef2041c083158209340cc80571326155c0de8cc31531020e126833b0106066467880570762190c079815116e233a46d6828107a20a0c1e78cb10e260dbc17782691b2e383c5254083867609340cc8057010609a42658e0f1cde15cc549876d0ee211842ac86f919461c8c3c18d0d0156183c78e8497151e0f9c04085eb086509a62a7826909960a72041c05707e2132c21785731b2e383c3b68771145229dc37c8ca30e4611842ac8783195a10f468680ab0226197c3078f1d092e325c53983e7010627d2217c29b00ad0ff61f985311e790fc614d897687b7380c3334359870633b219dc24d00ae132c1ed83591536024c19d4359899615cc3b686f906b2294c61a833a87b7015c14d8a7e86b300341a483f0867706644ca424d849a0682134c73b12fd093602b819d049a2b040de89db153209a419d87990dce0d641568a1a86b306f454c864302a219dc1958aa51de60a9c528433b8cc60e0c3a784810d46) (q (ReplayFast.packedGroup 6 0x1294121893f00a218042cb85b31a9a1c3c3a08ba3189a31dc642891318c5038e07c83f1003e12b425280e305b607e2071c0e30ba20fc407c838d003e3b64252893f0bea09946da875904e32e8c5e581531665038e07c83f1071a007c76c80e30c4e08aa12cc759038d06ae1d9827081f3007c1f8838d089237cc12c8833069a03e45f08e870f3503e6224825901f20b7c00f83f1071a37cc1a681ab038618020d5c259003e0fc41c684491be60d3407c825b04be0dbc1b6819d032e1a3c17985b3192a013207cc44901f2003c09f80f904b2007c1f8838d089237cc669834d03560f1413e41ab84b2007c1f8838d089237cc1a6842f099e12841c683b30d7618dc138819d1d42065c0d5851d08b503e600f80f8885f007c22484ed04ae10ba276c01f09d9096600f83f10b72133c12c82db8be6180212cc5410b7212842678449001e0fc400f838d0d923b6466985b504b2095416d844f071a0ecc32d819c8b6b11242a0800f07e2007c1c68ed91be616d416d8627837618061d987c28b73150400f844909da095e0078ed1007211a412b808e8b13200471f85888b6b00e44204541803e0fc41c684491be61504110826504b60db411d82708a830fc41c6801f1db211246f98541099e15dc0ce83c5032e105c0a181b905b515de1c6821f0116096c1b684170339150600f842e890f1a0c243451b875a347a276cef1020603f4575442f8f8e10bc41e448790da14b2224c01f090e13b42658cd30892025430081c68893112477844ed87e20e3400f83b307a60f1c2438de10699121e1f8838d003e0ecc31b827107a6132c24382250be6133c778448787e2007c1e383b30c6e132c13881bb090e06946598dff1de2071c26741a582f606040f88243045613b40288b8b180e31dc5d1869300660692276c4cf093a02243f685a6890f007c669883d0893127478741e185963d3a0edc237199a3bdc0ed883501c9016e2d181e100b509ee13d832287ef01ac67e435d83c2168a00fc01f07e204263fd80f1101608dc67b83af071a0f44669837319fa071c1f8800d101605441c683af046e334c1b9872f0ff603c467b8cfd0f02067437b86850cfe042404784cf10310b8626a84871b290aa62ad8d1481ef34dc1ae403d881215043f78ea2803f03dc01e849f19a6007c054cf0f0339007e00f82630079011630e8260807b011400f80a9007a06740e38db117a500f600f80f7008a113c22384cd07e20f241e880a9071a3a340cb803d007200ec170825b010a112401580ae808b007c6698045033a1354297855d1e1e365457084670bfe3cf42dc87ae808b007c07b84cd01520aa429783f107921024022877908d2398c35b87d6808b010402283f708b5112626a882c87ef0f2469b8ec685530fc41e4801f082e14bc00f840901520fdc22d82650bee1e6c2e982a91b29105e0cb813d0ef211a43c2435d8bee09962d58e9a8353189c0d482648447102442740f7844602a407b8063003e02341318f2285c318046918bd28147071c0c980a284c7064c0e3422387e20f2400f80a9041f14bc204845d1cfa34dc70940f781ee007a0fcc52f08b903de204852f0585007e107801e81473c8c1c687591d3a01ac1708d471af6112200fc3f10152025436084cb0152028c11183f107a203dc0fc801e8447013c794401f8bfa007c13180810bd62caa07bc3d10332064c07780f703f2013c2bb40f78ae61db437c8c1d02d617f407b84d51aae0d7435b8df519321ebc10385b30b6a1414111811314223a3c4ad40a381520254051820f9e9a133a051c4cb015217f41f883d10a36151c10783f107a202a436080a30a8e105c0ce8821066a21b450489ef09da266a2a3cb8101f62c2a28dcb2b01f62e1a051c01f082e02ac2fe83f10792065c4248f410ae6146c3b684b10de2117c0518045044628542198a1084c727cc131899c881f14bc207420d83723a7a054c0a9041a018c6698547033a03d40538f0e8a8f02a40c983f1041a018c1e48823071a151c3aa8501811e14043aac1b90072096c1b78ebe8a8f08341f888230152064c202808b0792140618284dd0a5e2032202c063011e06e401c825f079610146bb83651bb110162ea88370826333c6ec420d81520fc44118cd31aae13541c681ad080a14bc412820c880b06742ae8cd309aa133c21d84050d12026a0d6c4d5032606b40c98307095f1a241ae430790a20c1c6ec443b90a210ec036806b1072140470f87f2887721442a38d8d0bba1402202ccd3105601ac0c9880901ea0c4405384050a0212ba183cd83045a174c3f940a99e9a02a45a7882707e20e3418380890116067409f8844860f02a45a7882707e2208c1c6820b033a36c404781dd0d120c8a105cb4f10da082c700819c84a3022467d8cfd030a0dcc1288867045102a64138755015214bc2678cd30ab613542a4852f09aa10ec23381b9007200fc01d830704bd02a61f888230152209a3aac82707e2208c3aa406980ca01a421b4755871a0f240f480a90a5e133c21d41e9807207a221dcd4b011e01a442741e9800a06e43aa825f1e4a0132054c4d5015200e44068065011e365420486b70586398c75184470bfe316a054c38d03d2133c21d8089011602a4422c55d07ba06120f4c3c9058601a4204884503d1209e7a68826881f123c20785f108b5209e411885f10d2) (ReplayFast.packedGroup 6 0xe3426a804f0a5e365401e8df300ce15740348e10807b1354008801d19a6007c027852f1b2a071c1f883c5061e0d340e3852f08120e3435e80450c020fd4339806308b5007e00e801107e2007c1d983c70d7a11541a68ea10c01007e00f801119a6007401e852f0bfa23c46ab84c50bd6133c63b403d803e00441f8803d078a23ac669801d181209b46ab8b8d01461f82033c1ff19ce07d2031c68f0a0500f60088cd30079013e04a8d57127e133c0fd401d8022007426a81e703de3a0c2ee8e4d109901162fe8d370a5e17dc2d882650b560fd42d6825d0a062c4c11c8de6807f1114109401d8022334c1f883c907a21b0401e803f03fa025400e852f00d100fe2fe8d370bee071c297837504ca0fd42d681070a0500f66ab801f11f223cc25f86130ae61db46518d0d0f1e354c45f88ed0cbe3c3c093802f85223cfa00ecd031c1603dc102401187e200441c6802f1be6007476c81f104860ecc35d86bd0c6e334c3ac87af095a129425581bb038e355c21b8d15127e138c2758051007e0894138402f803a0fc4008816907661b1435e401d87e20044017803b003a0e346f98803071a3b641d986bb0d7a18dc0d5819d0be61d942c482391da215da00ec3f1002200ec0178409071a3b640b48199003a0f4c1b686e309aa14bc2ae85250b7600f43bd809719f2075422381f718b500f626a84090a5e14942ae88030c4a05ec40e401d87e20f14008802f07e206640b4803b08120e3476c84d50a5e15740e38db10a4a16ec78f801d0ef617e404b8f0119f2094c046825503ee061200ec4d5005e10242978525038e0b9c0968db10aba0fc4008819902d2200c1c68ed9003e05fc312817b07ba3c3c12f80890442117425c849d003a04ca017cf4d005d00ee1c6810f0d9100be00883f1071a00ec017893f099e00441f883c50432087c112803d033a07c435e8b8b180e31dc0d285c50b7e2d9a01ec4cf127e00440cb86bb0a3a31c2017c3f1071a0044017803b87660f4a017c01119a60fc41e2802f033a157426a893f099e07c400f82430d761af434686850a921ebc25385970376318c59987e100a21c2c21286a8805f133c1f8834900220f141c68ed9032e1aec40085890b1e148c28e85af0a8612c2008cf4d07e20e340278011075a0d1c017803b00da13dc6a38d7b19a6205c68f84df1d0500ee01e8063007500f60338226807703d466980a7015100be1f8838d00220d1c1d6803b007a022c0448cd3027e00bc10a825b06de0c4472d402f871a0d1c1d68089027e022c065802f03761024022868b063e01dc15f86ce808b032c022831904762072017c22904be00bc2f8861c807b00ec01e80110d1207741f8838d068e0eb4070832106de083404740e187e20e3410540cb8d063bd201ec01107e20d1c01e806783763a0c77e81d2807b0d1c11483ad1a6e019a01dc3f1002200ec01e8409019617cc10b838d0d823a0c0e9802f09b6121a065c3470a5e20c201ec0110076077c1f8803d0a0e019e1c68347075a1b0434485f5005e16ac4368182807b004401d81dd03be0fc41c68347075a013c10481bb0372334c18888530a360dcc18c82bf08d6067201dc3f100220d1c113822d037606e401e803a808b011434183190c3a1faa022cef500ee011201ec347045a089c0dd803d089a1b6201ece750d6e3bf436f403b87e20eb4667831f00ee0c8c15f886d028e1b3a008c04f007600f407c83f10076013c6b180631af632ec1c688231a8e0f2c267806701ea029c1f8838d19a6351c008841301c20b14314403d819600f2070cd4719a618743568f108197013c07c803a80cf0e346a388431b1900f6027803b1046133c21d403b9046013c42f803d06ca32cc10a821d1aee019c6fe857b0076022c0b784b51d46145c22780ca8077019c1f8838d011e00e401d819d04de013201ec85f035a208c02783f1033a334c1e4838d01c2113c228803d04a214aa070c40901121d9c161822308a633ec67e80e1045107e635985f4835b133c42f804f035a2c1442741ad90be208c02784150826067404780bf0ba9038607081848267245446c8133121d00a62e68028809f0fc41c683b1009e07e41a38145035a083c0318500835b07e41f88347009e0e343aa81ac83f3013c1f88823032607e41078063038e023a107c04f104606b20fcc1f9011610120fcc7dd060d07a60dc8e3f03d2089a027c3f1009e0ec40cb8143027a06641e88b4f02d60e341b981f90b16105c2348e63108636843198435041e023c0578256841f219442e41f9841a216a027c3f107620f441c686c1032e04f40a184ff04722d3c0f487be804717e42b1804e803f008c00f8ce880473d3401141f78112113c67d880c8047008c1f8801f1a75043e1a48e79021d07562fc8409071a1b6c6ca808d05ce3c7c32a82530be20f1411640f98c72071a046c4090db6365417386550be208aa027c1f70c39008e07c83f10046013c04a8063011a3c8c0cc882b038d038e2d982f2809f008c07c84a507e2013c1d9820e809f03e425284ad0046013c00f83f1071a0ecc1e3860107a60d3449f85fd0386075463b8b3318c61094071402381f2007c1f88023071a3b6412c40e3980e318c14d871a807f313463b8edd18c5008e07c84ad003e0fc41c680e30f260ec41e9822500c6023c0dc803904be00fc01d802303e2))) (q (q (ReplayFast.packedGroup 6 0x15c06985650ade1dac3b68c9f19462bec0cc8357003d0b7e00c82df00ad07de25f81f685d7153400c82e705d6015c4888063053a237a0a0c14102ba169c3d342eb8a9a066400c80570aca15bc3b68ca306ae00f600f806300790b9e2a6801900ae15942b7876d0df20b7c464835112390b7e3f3854d0aca15bc3b68ca30df20b7c46285c3124d0b7e63e876311a50b762ae81850676141216dc6e7021504fe37b80ed027d0b161b7836905dd0b0e00c8056846b0df467640d78226335a04ec23501ae027215dc9011852232214ecdb10aba0b740c980ef01d2169424984e0852304c40af41cd86660732144c33d01f6057a10cc13504310a06181810b1be2144c1d3871a84fb14dc1ac89a884f70a9c4b6403b8cce00ea13cc1e30ad506e6130825f06de08e40dc813b064109c60db851507ca0bc2045c65f0265018e1d588ba8033018c045801884c717ac60f40198212068200ac37b0aa2159c1d2856f003200546f2425186a22a2a111c5511b55086603f833302bd0426031808b0022042410c89ad11c2132c2b9876d0df2328c61a85a112aa0d5c4ec4219833a08642658567002204242b9876b193e34fc111880b00c508660848063043236ac405892c8447088c3ef825084b3112c12bccdd0b4109461ab8aa2844726b469f8a3a842b23341a88920842725541a889be841b084c4df41098212018c045cdad1016054432180f31d86398c09e81430a46147429084cf08ce11a401087af01160fb4142408b87f2022c2f9845a83ff0d246cd4109834208341538011021208340fc8063098215342b9876d1946202c0ff862f03f6088c4d982ad042a1a844cc865f06923084613855d024e110c672420d8212068400884bf0ae61db437c8ca305760d5c477410983420834153806300220834405810903f30d5c0ce41098ace153426085710ed6327c69f876d194607e452082ad01b633b41ac86a1021227941a98a2f0cbe0d240c6812d09aa157409381c704f1083625f81a10ace15342b8876b193e34fc031820d07ae14dc12883571e92231a128c3bd12660a841e383d911f1083600888ff1e9203ac669820c80ef0d1c03b849f094a152429087e280ef075c013807703ae0a04724849d1a5d08ae72f893c844726cc39d89a8844326ac29b89ca83e70d446148a3883930f5c4d9410983e6259a06dc4bf053a170a031c0630212036c2a5823f101d036e06d80110212289c48a8063099615cc3b686f919462df42d0897506ae29ea084c10900c608640e481990a9608fc10fc4cb0a663b4c5f88ae88433152c11f8f268393152c11f8f2c8213036c03181c90212279c10c83570332276210cc9e70022086410bc4cb0bf5042608483571295042608485a10f461d2c225819911c1072606d80630536233410b81090e9a1e8c36a874b09aa32b422585730226238425c893f00ce07242978d95125a197c33b83350dc908660cc89ac842f1f9c4a541c98a5e135479e850310220fd40e4421399be2552107ca5906a225d206dc4bf042e0a9c10b821301b6083c48d42178426004406d806311f628b4707861312c615cc3b68ca30f1e354c1568a210cbe27841a484d50aba049c14882788427036c14d8212842b383c4a94213802203ac669828f0419083e14e85e2841b00442a6890b0ae61db43788ca30b861e3c46088fd09aa15746f086cb0a9108162b9876d0df20812105cca30df238643c78964840b30a429b88d2840336ac53441ff866a26aa0fdc6130c2e26ca0fcc6130c2e29020fbc54d10ae024c2e18a5e8197074c234855b02d216ec2098415091e032a06dc7e700c7036c1f88063021d00560aa801483eb118410041e78aa610ca0eec3970f2d018e236806283ab19343be41d382d23c3a0e4c6011a7506b61c08804834b151423a418382d60fea0bfc69f010505be1b782ea81bb004406e413f846e009a099c3350c55026e0b58f0f08d2051404d8b4e821f0abc76b406380c613040088748820f153c083410980222412083c37d060103e62a8837b003103d620481c70a5e01ac67d881b0a49036e03184cb097e24da065c49308ed021e17e897280c7068403380630022021c07a87f901b5018e04383a300c60df407c4063810e004403182970516242a043c0631d62041c5358a710022244451280cb0a6e178c30c853b010d041e00880f519c5036e47d837901f1026e077856309aa124c2dd809b01b611da031c1a31d82019c03140f9867e1e1a07bc3970cde1aba07ac01101c30abc14d82a71449032e51280b314d502a61538a42814f1bbc1374097908e17da031c09700c61b0c3d881a2812f068404b826300c5025e6ac80630022050c1a584090d860efc71f81a3012e34dc35985f70146089c22984510585028e0e48047008609ba04bc563073a0d2c04b8e1100722b2411484910e6d025e1a5822d051100e601c86f480c706843618011077e38fc04b819701de018a04bc011028638fc1df86c300c7068c04682fd0696018c144408d9a6e07e2031c2291a4a08b2008c06319d20042036ce830d1209ea034c52f0a51019e0a284ae80c70fc40848010809f00341a1804586921e0201fcca3007d00f648d878f1219007e46d878f11cd00762de8c8680230fc4008801f03ce0eb400e838d09aa0f4c0f381ef061a0c2c296401f803e334c00e801107e2) (ReplayFast.packedGroup 6 0x1534000801f000e011426085650ada1db400c803f0716029c0798ce91b5a05441e88cf7050a0dbc6588e32814f000400380450aca1534260856d054e029c3b686f91c320a6c51640a78536258a052c3db014a09044748d58807f328c37c84c10a9a00fc13d85370415011600c87e70105001e0f581410a9a000406e84c10aca15b400f83bf0032001c05385631d82011431e86370d6e02e422082110cba187205cc76f0de61db437887cf0ac6123c3ae873704de183c30e80ab09ae07a423d404599e2130406e854d0aca15b43b786d10de61db437883bf1bc602e40028cf107360efc0b587ff192639143f48329069e139c096815f008a01e423c40b98cee1f3c34b865f0e6e183c1cd816b0eba09bc05580b917c611ec780876507ce09dc0778788814f05040d14007803e05040f94005800e001405f80a683e70a740d141eb8282153400080dd098215942b6876f0de61dac3ad86e7003e1b0c6d1867719e2068c14e829b14c21f5409a82190606144c6f8871a83bb01e4116405f826a017a0a0c7e7003e33c400f81990a9a000406e84c10aca15b43b68ca30df21dac373801f03ba07dc0f9814103d60d4c1aa810b12e107ce6b28e8f1c320d4c1aa81130216073453441eb871a3194011823b0ce619ac23941dd853600020e6c38d0386013e1a18bee80470e340e183431255007e00081a103f2153400c8083098215942b6876d1946007c0278023039a0a9c4d941cd83f6153426085650ada1db4651876b0dce09f435386a106a60d5432f810b07be0882027c54d098215942b6876f0de61db437c876b193e373c45d81311b820d4c6b2804f19d207341c783d1054e33b4520811f012e27b20e6cced04f5013e1538ced1459007e0fc801f009e007c0ce81cd03ba0a6c4de41dd833a007c0e6854d01ba13042b2856d0eda328c3b586e719da184c1a983550d42197c0cd829b021626da0e6c1690a9a037426085650ada1dbc379876b193e373c45d813106a633b410083430f76047c4fc81b7024e021208fc07f03d5007e0ce8169071a0ecc00c801f046e092c32185c102a1007e2a680dd098215942b6876d1946007c14d8862803f153406e84c10aca15b43b786f30ed6327c6e788bb02622bec1a98ced0512297a000c01f0a9a0064000811f03ba015c2b2856f0ed61db43b7875b0de21bcc36881f3072a12fc0e680a1125107ce2a685650ade1db437c82ba83d30f9c28241dd823e06820e4c2b9024e3784755834503b9047e000801f023e3ab40cc82c30aca15342b7876d194612fc10288c10b86242a08fc001003e0b0c756854d0aca15bc3b68ca311de0e2c2a685650ade1db4651876b193e22ec1a980eb05d61a9c16f890b0686025c06dc2a111f1025e1d9836b1b35008e01180db0391000600f854d00320b9c000809700ae15942b7876b0eda1dbc3ad86f10de607a4480891d067a12fc30b828f1222047c13780ab08fa14f46d685cb02a1047e0898125023e0574096876883d315342b2856f0eda328c1154097803e0b9c0d080018332006402b83570a9a15942b7876f0da21bcc3b68ca30ed61d6c64f88ef117604c40318afb06a60bac676890b124e054433b82a1067a1a64289815f0bce17ac000403f83e60d441f18d0c8047254c2f18958803f153400c801f00460e4c01f80970af224a42b2856f0ed61db43b7875b0de21bcc36884bf039b04d4099867b073e197c28881130a7a134416e41af874e073204bc01f004600fc0d14045877e34dc6f18d090b0a15fc0d782f2807f006401f81990a9a015c2b2856f0ed6327c04b8b3f008a003204bc5650ade1dbc36886f30ed61b9c1c9806311ba0e9c1cf81330cf60cd434c810b0226197c2f682b105e606dc46a403f833a33c47568019033a153402b85650ade1dbc36886f30eda328c3b586e7072600fc09a80970d92368c1018677066600f6181803d02bd025e02b803f026a38fc1d98393012e0d240db81e91ae20f2c31488430b0a378a04bc3b304060ccc0ae815f022601e41e881fd1a6e025a101c8f90b8622fa01fc8c70b8624ca01ec2030d31008e00f854d0032008c02b85650ade1dac3738929123a36ac46f803d074e33c4488403d8566042a011c01f007a0b0c01f802303320bba011c169046e0e341d986c108aa0d346dc802285df15342b2856f0eda328c16f88db1dce239a16fc5650a9a22ec6d5835319da24ca01fccf1033900f600c82df06ae015c2a681990aca15bc3b68ca30079007e00f82b9007e1f043a3842702d2067a01fc01f0a9a006401f82ef00ae244403180a111bd0bbe01f81a285af0ae41dc834505ad070e0db839318ca08e41dc82b902d639ac0e181c10b2204ec6f183271ab10b5e21c85810d0e077c68d403f803e0b0c01f819b0cbe06641ab854d0aca15bc3b68ca305d60fbc473419b87720e4c15c816906e608e47358343197a066c3e2846f00e2346a01fc01f058600fc3608ea105ad00fe1a18393057215342b2856f0eda0bac1778c651026328c01f88c311a6184c14a86a11cca22fa01fc54d0aca15bc3b68393007e246c14a88f9036e10e4180c67300990bbe58188bc85d715942a688bb00c60d4c676891a828333b44bd401f8a9a006417582e702d20e6412582bf003e0b0c2b2856f0ede1bcc48e81a106b224f419e8db10ed204b40a0401f80b6)) (q (ReplayFast.packedGroup 6 0x2b403d86110606171441d850c807f3cb47a3876f0de604d40af876d194610f4686859f0df232b408a8783005a1b443b586e7007e0864056807b1052031c308867b0cc21a6427285c5060500fe479867b0e7900d67968f470eda328c37c85651546260c4968c0d0f0632b4686843d147602ac089860f0cbe336464b8a630526280a00bc0070032020c00a8001002e011401a80451e8e00fc3b5876f06921b9c37986d10cf60cd4181869902be072c2f281dc802f011455189c70a9e018c2258b8f14c61db40698ca30ff6005a01ac53503f23b4a00bcaa30b4228ea003c0070032025c00580150002005c3e7820b006a080c54540358566066c00fc1350aca24dc265867b0ae61dac3b782ad0dce1d6c3798280802f158c005814f0d821ac40a680450bf22f3429884f509e210641378b9717820d6c01a83eb175e1d0c366801717760b2469483331509005e2fc85b3073a05a41a681f102ce090c00b84f30c0e18b2003c001000e025c0cc8019012e002c00a8001003d00fe6d58f4711c2267c053876e803f007c01f813703ed025e00a80010032025c07c87e70002005400c80831e5a3d1c3b686f9042a3cb47a3876f0de61db437c85650172337c5428a97026a0cd43c180ff02bd03e63e7810f0aca04fc542897d15160e8407c413f8aca04fc159817503370e841bb82db0e6105d666f8986821f05d44c640bf83f214d46d54097802a006400080970aca083408780bf1a2604fe66f8982821f2a14111897c817f046409b8982812f070c4c6405b8ace337a022c1350262271a00fca85137e2c5c54b4015803e00540508001002a007c022805b012e043c05f80a9854a02a2087c29d021d02a61578904812f011400a801f00b60e740008937055a282c04b8a6b0152041e0b4824b057e04fa04bc04500020a6c49b405b808a0004003c0190af2016c0cf87770dae36a404b8a97000e29ea04bc5650ec6041c1d18a5880b72a2c3b18aae808b007c0cc8014803f068402280150392011400a839502d22f6c1a18001003e016c4ec8ed31e8e1db465185a1135a05bc0db836280b7000400a80450686007c0cf805b0ed6327c6d283ab0aca05a41ca8bdb0336025c0b7419b94f60964513405b83361f0432f805a833f07ec7a3405b8ed61db464f8ca31b4a0d4c1d5880f0d4a29ea022c1a1008a0d5c00a4045802a000400c805b0106011400c8001002a020c02d819f137e08144e6419f9e8e1dac64f80011b5206e202dc08300b63b4c09885350aca3c9c10f84cb101e15cc0a8876b025319dc654405b9e8e1dbc379876d19461dac64f8565071e00fc09888bb00c62bec1a980d300b629ec4a5811f143203de1a3809680b71a9c3b183e300b62962022c54f1da63ac41b38a96807f07cc4df4015800200640948015033e03dc0f4839718ca0ae40b583b90402369c3b686f9007e15d408982ab054a01144f4834503f900fe3b686f90aa203dc1cb8c65057200fc521838502ee044c64986710c0e3a04316403f81ee0ae40b583b9084e00fc53582951415080607b816b155a0ee415582a5142e00fc52540f7872e3194360841d0686368c30586870b22160407b85b71c6d067e0948015000200643f3819f03d308044c3419f8aa205d47a3876d0df207a41a8820282eb15445568a93067e215463e811907461bec53b86f30f95005609480151d5a067a00ac1290002006400a898d12aa25f41b3898702ea152c11f417592fa0d9c4c386c100c633a44ba4015800200642a8820f002a3d1c3b5876d193e1be41a88174802b2ab400a89d4841f1544094800100321b040e18f470eda1be4109806319d2083a0e1c9d50ace337c54941298252068a0dccf3300c629aa0baca8b1e66084a094cf2d0772000400c80831e8e1db4651819d02d606e41c582b918ca05d44c885a112d2008c0e68e6b047204a4339813b0b2211ba0bac38b05720d0c37c840303d60e2c0e18023039a044c0ba80ab060106e60ce8f2d003200040418f470eda328c37c83b901720d4454b87831a1a02ac30783e3071a3364107829513fa0d1c0dc82610fb21a0434387f681170d24045827084172a7c157892c840b0d9c15788e084070abc4904201855e23320fecc930ce2181c17682531a0907ee2b984cb1e4d07e61d4867b0e7d07de3b18aa283e71d8c4ec41eb949e2df44a541e984a2261a05cc9910ec625f2053c6f30431000605c8001078200640f481eb014e05046d6815101e60a1418d8713047a09ba053c1e90a9a006400083c1017215e42b2856f0eee1b5c3b586e719e2029c14c829d055e243a0f5c001078207ac3618ce9028107ae00083c103d2153400c80b90af215942b787770dae1dac3738cf1014e0a6414e823514d107a678b8000828303843a440bf877e0e740b4823704961d1c68f82bf027e39dc30e82f50e6d02e66558000807f0e6c01f404587360112053c3a1107e371a022c6710572070c179403f857239ac16b401f8032020a003c3a31db50006003801f000213042a68019007e15e42b285730ed61db43b7875b0de21b440d180451d82029c07986431b5a054409686770a261444200853d09a212dc2348467017202cc30b847c817319dc1ce80b90d5618b416e857f024a1bfa05cc7371926197c4358a30814f0004003803f01c101163618ce901c100fe00f81990fce) (ReplayFast.packedGroup 6 0xdbc1894167873610fa0afc16b0e0d05764d487631365053e6ab84ce827f0acc197819081cb092461040d38996234a067c16d09b2373205fc63b01ca0a0a05dc4cb098a2512056c5650af10256001813f017e068406782c7010e02b40ce8de1017639640938cd31aae0534090802101ca034c29880950b25034e2ac83f3099a10343ba877f01a6141209fc0bf033a0b1c04381a1075e334c1e88de1017639643218afd09b200841ff81d902dd04d633982d90cad04a63398668823b371418c410f8f7a14c206ec5f10be60c62069c6730cd618ea05fc003058e2dc404340ad871607fa052c3bb023a39640768b6f0ef102265928af8810f0224043800700020e2c05f83ab0262018c29a873f0cee02941d682b9068602b470d85c70cd61b7a052c0bf0756369464f876b0ae6018c2a78ead014a132c49940bf817e034c0018dbd0339034e2a78f470eda328c2d0829b11ad02fe75680be81930a3c4d940bf8536239a056c113075615942848063026214d43e8873f065219dc38b8e7b1a35022600080890d8d027647389b30d2a2562044c0010032067201dc7990f421cac38e82b11cae093a003c03b000226d404e8a5b0112297c2a7844b04b222ec3b68a2106a6328c353860f0076001c2ac800108c206746698e23018a126204ec03b000226d4284808914be096406e8a20811300ec044855f000d022601d80c914ad00ee00080870006067401d8dbd0112159c1c581271e32020c09880a5013a0ae41a184711c36197c33580ad0a6a153c48d84cb0ae61dac09486de815b159c2b788bb0eda0d4c65186a5123602a61538a2c814b04c405f409d94d209645114089937a236410b89a6807706740448e23018a00ec0d440899cb205a41c586711926325433682fd1bc2049c30d83c907a212245f1848d01760bc43da8e030a06071418c8531082217c4044845880770d24062803a810f0684000c09d014a021c0008a58810f0274052890d010e157c52f854f099615cc3b686f91946066442b8d0d087a0e240bb80d30f05029604e8087002e157c05180830aca066405280ad0a9e3d1c3b5876d0ede1d6c37c8ca30de61b4409f816b015204d44b840ad8aca157c0b5897b1b4e1dac3b7875b0de61b44054813514d102a62ac80eb073e04cc26881130cbe02a42a440a58106029448d88fb0c42095c7a340a5810602942a7814f042e258a052ca2d0d2a25ea043c09d015a295c0d180870af2159448884cb021e15cc3b786d10de61dac3ad80a4810f244426585730eda1be40088a25042e30d40438a70821f000453540a582d60e540528561073e03ac099811309a2197c2418184814b0284530409d814a02b404e810f0536188448e88c50006115c49380dd029f3d1c3b686f9194604fa0a0c4610ec1043e0878007018a388c0b584611b6209a427187071b262b8204ec0a5015a05ac0a0829b11fa188448e80030abe249c2d087a30e96355c04e4141814a02b414d810f83322472084c229062e1242054c545021d029605280a903320a6c0b580030abe04d406e86211e8e1db465186f90ed61d6c2b2816b15fa060c2688141021203ac499414181d6231a09ac1cd004613a457e40eb826a19ec28840a58152029414d81990d82000c075828f121503ae31080a301063d1c3b686f9194603ac09fc783195a10f468680d38156044c32f860f01a504263c18d0d01561552052c0a9071605ac0688da30c6e04241a180a4821302a41c583bf07a502960528d57021104560df8f2e821f15641fe8504814b17641df816b014902a60a080a9034503e66ab808281d7168446040e384721e42069c183185902b614c80ad01930abc48640ad815a03240548caa81930f0436180d10c7a0efc29f816b19560e5400c83db17ca3782063c0dd11f902e60c18502815b000c6558e5919263784244818e815336f400140199e320062053c1131c45028e0b58d56813b3d1c041409782ca04bc0bc818904da09ac370408b8cc61a5c3c5878d0eb6328c5ba407d85660dfc399807d0e3e0b4203ec69d0e621ccc3958ca3048901ee1ce85630cfa028a02ac4bd0bd61942026c1b7197614544658084808b0e6c31185ad0d6900fe7418689019100d625e8262805b01341b780e2803f05a41cc824a802b0c542ca4003800e000c0168017058e005400080190af2082c0d0801f01520abc155829911e609fc48a401f826a05c434f8937099619ec19a8573003e1dbc15b82b50de61b440af815d0d3204cc03e85e90cca062c08d402d8346005e0018ead000d000e00080170006252c1578aae8007000400a80070032020c00b802d0416153c7a387770dae1ea449b854f1e8e1dbc37982190eee1b5c3d488850da21dac3ad86e7026a05c42b282c70cf60cd41cf85110a261a64181815f0a7a134c02a85c500fa378408d80ab0dd61ce4001809d03a100b60d18017802e066400c8083000e00540008f2d1e8e1db43b786f90de61b4401a802d1296264410c81eb01162862016c0190106000400a8007006a04d47968f470ede1b44379876b0dce00b446682190cf60cd434c895d0606057c2f2834903960772016c001002a001c00c8083006a0cd47968f470eda328c21e865f1a1a167c30786f9195a04540898783005a02ac09a876f0da21bcc3b586e70aca057c01f8c9701d619ec3308699181a)))) (q (q (q (ReplayFast.packedGroup 6 0x5ac0e081e504be030c007804c83cb05ac30781e50d82188c40041e580b606440b680870bae044c0558d570059059e1dd84bb0ef1013614a8182801f06441c58349036e37cc02680ab1dd6003c0f2860f0bae05b40b386ad0bfe34520f2c1b704ba36840f284fe809b0134333816c85270a3c12242919aae088a144c22905070a64122428184520e8c00d83c284ff068c13ec22904b6076405485090d86024c3dc8db108d2118a12dc2a7045100b61c9825f005a096a129c64d190105ce08c817304a509ee737805b031509e62bd8a4c811302245d941b383960a7c1204097812e0d5c0b64097849a07dc331819904020e0c04b81b30cee0cac08687250a66121204bc1f7065a0e0c34e82b30752190c04b8244812302443504277852607120f3c16d0c26088a05bc1e7016e3b9a129c2b302323ba20f9c19d0402016c1028237075e0e340b480c51c461834198825b022603f4307825303620e0c15881f304160cb416787210f3e3c2a138c20f040a39bc07e41f3800e067200dc33f067a006c0f9426d8262070a103c183052a0912043c05b010e22740c841d583aa081c324864f191d09ae309815e84c7062c087836704790006000860484b300046a8425780022daa119c001046509460008e2c849f0004703424d800224c2122c001123109060008a2a847b00044dd423b80022a0211cc00110b108d60008abe845700044cb4229800224ea111c001129108860008a66843f00044c2421980022a2210bc001154108560008aa88427000455c421180022742107c00112ad083600089d6841700044e442058002270a101c001139d080600088e483ff000455a41fd80022aaa0fdc001146d07e60008a9483ef000449241f580022a620f9c001151907ae0008a9c83d3000448441e3800228fa0eec00114a9076e00089b083b3000452341d3800228020e5c00113ed071600089ea838700044d141bf8002281a0dec001141906e60008a1e835300044b541a7800226220cfc001131d066e000898083230004468418f8002257a0c1c00111ed05de0008a1282db00044a8415f800229e20aec00112f1047e0008a7c821f000453740fd8002277a07cc001157503de000889a81db000455b40db8002250a06bc0011521034e0008a748193000452440c78d0a34b2060c4a9034d02fe35c86891bd902f62ae81768177151c07e810315c902d60008aab12860a5c53a40958002249404a8950815b00040c58a7914ce2a042a984c681530004174409d80021eda04ac7c91261021e000864080b700040de401b80020f3200cc01901e6168a00cc237071a146c0f1861f033a05ac1da8237071a33641b980c3017a0afc076835d0041001e1da839902d208dc68f8e23018a096c40b80470e2202fa001c3471c910006003805b0006000200bc393036e36e430e8c2a80072dc40014007800e068c00b800307d2016a00bc0190a9e1e3c3d1874b0ade005c0b48003000e355c05640198006005c78c8019077e0cf400b80070af214fc33b80030ac205a46e684d1077e033c0c180870ae612e43ca80c10ebe057c74c83048033001c00c857906ce0abc0c740198036006400b401b867a005c02d8007000624f41df8ab302d22bf4067853f0306134433b801b010f1594001876b0ede1d6c37986d10a221d7434b812d0cbe0c1428180c1021d016e00381a0802f001c0d140118766016c31f8278800f005c0038cf1000e004400b4063871a0544321856b19a605b41254017802e001c6c0819d071e02540318007010e02742a78151042e26a42b3844b0ed61dbc6d58c9f0de628bc07b868913c6020c098811e813b02541538a38810f025446d88fd04b2249a031c063002f001c5b8801680db2d3c0a283c707a201b2031c0071b02018c00380118022005a031c0630106005c78c819c80c7018c26585730ede1bcc3b58c9f058e021c153815c810f0cf457d80fb0521018e0ce8169002e001c04380f90ec612e42b0816900c602ea043c19d071e021c3d688e6810f1eb42b38007121615cc3b58c9f0cea24cc07b80da80c71ef43218dcd01820932018cef303ae00c202dc237071a33646698814802308dc1c683b30ff60544321856b0b06076c28f8cd31b11001e003855f0005001e00b800702d603e400380010ec6005c003816b01f2005c0038199002200040b580b512f6034c19e85730ee21dbc39186f30da206444c5805b08c21eac266840b03e9016e147896c80230044003800102d6005c3b180f88023001c000816b002e03e405a819911a5001e0088007010e0a6c02d88db00c60964063405b924e0c244e2401180b602740088763010502760088083016a005c04e84cb0ae61dac3b8876f193e1c8c37986d10152256419e819104d2274a054c0b50bb625ec19e80d71c4502760088083016a239c48d88d30756388c19e811305f1016e02d809d02d2005c3b18d570015027604e80a9099615cc3b58c9f0bb603220c8c0811be217ac285848a813b242c147891a8127074c005405b80b6024c26587ac812739bc46082591179016e02d84cb0ae6024c04e876b0f9a25ea02dc8e700b6234a031c8db124e153c031418f8ec6239a0a5c0650295041e1cc8106819f1564067418b800e2972043c2c7010d038e05e80e281eb135407a41798aba18920bbc52f05c105d61b6885282db) (ReplayFast.packedGroup 6 0x22c00081fc80233bac77c400181b600440d38001024239bc07c4011806606640108169042200040088217026e355c10940118066008406d82a70192031400880908067022c0fe4021810a035c033802101b600cc048c29b01a500ce0768091012e022c0fe81990422019c07c82ad02ee0e0c07b8267014e00cc10b40a79c7a0a9c06440678116019c0fe4091811607f43098090812f022c0fe8f0b012303e4033c6c100cd022e15780da810b016c06d407d8ad204c419e808a80db0a9c0d440678152036a015c69f058e00740158263023e0a8c033402b8056019e00e810f049e0884737815d0672198c1c1869f058e371c3e480ad0e6614e438f807d048e029c120402b80ce047c00e810f1cde0574331802b048a0a74070402b8442093c15981330e52042a00ec01d0442198c34f82450056066411e806d03e2032a015c2e502b9007604b8245067a09ec0ae80c30482032c042879f0de600747118113109609a4069401d867a198c0af826b0aa6007406985eb01210076122826b058e198c054833d04f605741e88097019602143cf86d10d3e09140af84c301521a6c2f28647005630946198c370c0618a435b85b7003a113c104402b82d200ac6108c31093a04e461340cb855a072a061c2a70489025e0cc815d04f60912042c24504f605740b4866307061cec35185530c1e057c11e833d058e355c0a0811f0a62034c131813101020d1c5868bb3019e052a036c23b048a016c0c58663070609ec0ae81690472088409b817f006638146ab815e806704bc15983a9067a1e643cf8c9f0dce1c840c4832b05fe0b4416980d901aa19e40e88033022e125200cc0a90d820ecc1af8085071a09c40b5801902ba03cc036824b01be065a00cc16b1c1e39bc0c5801903f1021e15681d2810b06a473781fa809f025c016404d8cb202a2016c19d0346008e3f380cb071606441d8816b02da155c1c48023022600b4026804f049a0cd4061860f0d4e175c3cf80ab0da2021c0688de307a219dc0068085091618bc13c83db02c6036a043c087069232d40718182818701340c880cb02da008c089802d07160ec40b580c30c7e021c1a48183019a06d4071c2a103d103363358134810f0e2c6f982f10ce6021a061c0d107a2021467b404d8322032c0b68023022600b402681e90f662dc411140878d6e371431d404d884e0b54006402d848a00b404381b70099021e0e6824d066a0e2c1d8816b000a015c33d86e50cbe0bc41798eed07a237a415e8da30afe1632027c38b009d008e0b680cb0322021c6568e350c2a1bec32f81e90de6008c126839f0185032e0c881f7019639bc0b640cb8d8208ca063c28f03d1030e0028056816b08140cc819a81670ea40b2872b04623b3a058c4690fb60692035c06b1afd027e1b782728137096c67881d8812b19141294013802607ea022c33d0682074a009c61503d5003e0d08005802605ac00782a908d201140028125077e1de2002c04500260014007809b02d60aa4234839d0aba16ec1378477013e02546ac409f801e004c23b816b0aba16ec063848e812b05ac09e81950e3210d4251404580260664002800f01360d2c0b582a908d2032c2ae85bb09aa006c07780f30326124c29381c70a5a09bc23b84f11b66123c2e9842b0169003e0098199013a003a010c0d70cc603e2009c067014602c40cf8021012a0cb40d180130d3e003c0548613013e33c41e88045019a18bc5ac40b1804202540098e390df61c8433181ac812b004c0108e6f043d00860078005012a07e4010808c812b004c002819b1c1e003a010c0050336068c009800f004201266cb81fa8027004c00781a30146048411a4021871a36b4079823709f204f40a180e31dee0082009c00f054e003c009846d019a011404a81a301520f44002816b03ba07ec08c84c3067a2d145aa829b055a133c12081c509aa0aa42ad81c70a5e03cc0b3846709fa3354024840e812b004c0d482a7001d011605880b30351004e00780c3008a025400941218d8202a2074c29b0441027e14d815c802702a410a822b065a0e0408c8013016205cc37d81b10de60abc0ff83b1013e065c1e8812d02b601e403f81b9044e1fec71f409f81e6027a022c00f1e2a011404fc29b04750116236800f0152068c5a780ef07a20f3c0a28f15076e05ac04f86830d1618740748373063a05d45f681bb04be3c84104855b008903a61b782bf04ba098402185a4813f2d3c07781451e2a0edc191832106de0afc160809f03de376204fc1df0c3a027a061c00503d6025600780a90d82068a046c29b031500d60d9828d04ed003e0b58291001e05b42a9800f006a05b400281f70e761e9436b866304520e0c14080951e2a091201ac00f02da06640c880051cde07da007c00f0d8200d2007c00f034500d60028232801f00140fb819904520cdc0b583bf1aae026c154834b08d2003c27d81c6801f088c06d84cf011a00d2002c00f04fe016c00282a503d1003e00780051b021b04054802d852607a2007c05b001e0664002816b032205b40f487b30521003e002827f1b52016c0f4828b04890016016800f000a03a406185a50b0e0482016c1a3001f33c40cc827d00b60a0a002cd59077e003c38c84171cb2048c00281c10059003e02d8cf11ab2050c09e816b0346030c3a8800f040d030e02d8cf1048a)) (q (ReplayFast.packedGroup 6 0x9c59780550ca6055c5e440278b62031c02881f10e8a1c3c3a085b1018e014416580250d8200042d785ab0b2e009c309805900820dd456781f90ffa2bf2013c05f03d500962d880c700a200042d785ab0b5a17cc2bd81f11842311c63d80370e8a1c246a78025165a015c0ab8072804b08746008599004e1a440128c5c80df00dc2d480e50e8a092463d406d9826306402b8b0a80bf00042be857b00360cd41c5805f04290166000857d0af6185433181fb00360cd41c5805f03c5010601b81ce800300042d585ad0be6010406883910736014e048800a8083022401f40298be6053c298402780c23402000c21b044a031c2d885af0b5617cc0f8805100ce010402c8029085a1c2439c8d4f00a6009c5908b0100020324171842105ee099c5738531000a18e2029cb1917f630ec02985df05ee0214284857f0cf6024a02cc0410ca60004013c5f30076002a000c041000216c406382250b5e019c02885ab0b5a07c45968b2f15e22bdc21682cd020a1c34376811b004e002a020c5b1018e08942d7806700a2086c2d585f303e22ca40208bff18d610b43848739013231b42568b8500b2173463786b700d901066218b2900ae3162000c5b1018e08942d7806700a2086c2d585f303e20004014842d0e121ce4066800a8053032c623400189de16bc2d58bdf19a616c406382250b5e014410d83290b5617cc2cb81f100de035425984690082194c0008c47163200a45de40419802191460140018ca600045e28af70c8a01f2000c4010226179402080010ea60582020c029171231e404c85c90e2a16fc6858b650b5201040bd8d20805309240148dd70129035625384e281a70f4401f40d18bde133a066c03b16422c0414d82e28197317402b8b2c8193015c2ef8b00804b07b401240c78be602040054085880e173c580805717f501f65e3807d177d015602a8c5f165e015c624406780a23d1401b8b1880ab01546208067163d015603e805480e731ac62e8073178901b66288c7100fa2cda02fc2b9022a0212026c119004d008e0d1800b033a008c678806c80470d7c107804d04561b04011404d82ba0d7c107805b0336031c10f8663009a19ec02f872902650136002804c818f0674061c00b01860ab40c740c38186057407981d70509030e14d800a818314cc6ef40b5854e076a058c00b00b609c2054c0270335008e0cc80a9004502b615682af0379029e0bd803280df030403740a5826e078a04bc08b03ae00ba049cc4b18c2015c5984055964e01545974091854e0abc0ec408d855e0a6c087401d803a062a045c29b054e0902026c04d001500460bd801081130f443614087804e02d2042c59102390006218800081031324000407d88520002033c4230001015e20f800080ab106c000404f8bd60002024c3830db900fe054800a807b08dc1c683af06e500ee0408000806700cc01d4017802e2b72019c033011100ee37e8088806705540ab8af2805f0a9c15681c4803b007411d4027805e00cc14d817100b6062c11b8027010d00be019802f00b608641d483a7040a33c40c5402795fe009a019c05b054e07ea017c05b005e07ac0908bac805f016c046805b17b208140b58bad02e2099c0178243071a08dc0548e0f0b3607e4392801904960864158810b010e07d424d8ef7199a11943fa8462805f016c024402d9aae07e200bc10301fe2d52006c05b001700340d0802d00660284005400d8066002c0168169072a2f6c11883430572378409381c91afa05bc0558bef02da197c0db81b1005e07a41c38b5a8017005c0b6824d001608a400d83a106fa0f0c39a86d1001a00ec02b867b0c961a6201dc00b001d00360058229049a0e8400b816d06fa006c016803307861ccc65187310eb63c4c29985350aa6088c6de81e905160914019802d01d600fc0d0400b807a0f440168199040200341228017005e00ec005402f82da00cc016861503ce36f40f4400b806600b4126812f002e05b400587050e4e00bc1118dbd018d00be00b816d049a00cc01685530bc61d3c35081e906aa197c71581af0c62060a005c12702d239a469f800b012614cc6ab86a10cbe00ba01dc02d00663784055855d024e005c12681690f321e8464f872d1cd234fc005853b0a66355c11181e708fe11f41f384bd18b60002006c02d006637840558127049a0cd40cc8201075205941d9801702da1a741ca800d03d20e1c30a804f0f3200ec1b080b2809f190c0168033024e378400b816d0e9e1a8c111865f1cb2033c16283fe807b013c01e86851a7600b401981690aba1354304805503560d2409440559a76190c103403d809e19dc126802d033208041d4803300ae095c0a68569066a2eec1a48183031a1c1437987270da200f2027c3b30d7500fe0528578802f00cc7568033005a0a246f0802d0dd20804114817b005a00cc1ca8563030a0efc0b48c93054a0aac0f4825904aa380c00b40338066068401f8033045233c4141403f83d200cc1528228806700b40cc8201009e07dc2ae823f02da00cc0f484810c2a1e84369803f00ae01f433b8151052500fe016855d02d2355c741803f044618d42978055000100ce0168db10066002c0588092806700b42ae823f02da0cf40cc82010a12018c12283ab1b4a198c01687030e0a328c3688ee71cfe088c134800080430f241e783728003) (ReplayFast.packedGroup 5 0x2ec0ac80268097113404b822c808300243ab8d7903ae1184266804b044d00c6015801700620d1c01d8079012e1f4c0204031802e01fc00c402b833200a400b805b024203ec04182a703f6078c09f81da802f034c0158029001a00ec03c81210332005c226822f037601340188257029a2ed432380fb176e12945bd404d801a0134028c33d066a0862026c1bb001a0484018c0310069005e03c804d025a055c00b817b0206201a026c029033200e40a680408073003401c404180f203fc081881f169500e60908e3d006b0a6c00e402b8052003403f8121010606640e181d3026e006c0df4029805214bc01d4029807600a401580390056202c01a805b007600a40158079024206641a38f190082013402381d7105d011e113822d008e1e72026c34700f200b40a380ff009a35ec6bc81d71da90136128862f16d101060158029007600e60cc83ad071e05a426a81c71b2a3a7418a8372805300ac0b48029006e05ec0c0802d028e0a9c14d8111048201dc017403780f22b82015c079005600dc0bd8ae0806f00ec02d8121017900ae01d805b02420664015802d029213740bc8d94805b01e40698032805700ec0cc87e5038d00a603c8c1a804f03ec0818b7680370484156801905360074405806280330a9c0e2400190c200042fe4015802a002c00687e700320a6c0154019802a002c0cc80c3001a1f9c13380f3007e0f441ea80271b2e006200ac1a3003600a40eb8107001602841db809d00f600b401b80f31ab204ec01c839d1bc6006c0b58d59061e0054359822e806f039c143402d8c8600a2015c23b0056062a014c08d0015009e0dc82ad001500966d983e080370664056800a80270134011401196b2040461080ff1622113c6134001807e031c2d785ab0b5a0004009801100a61b042a18e2104a231aa008c0130002002c2d785ab0b5a150c2818e2100b600441324013801600042d585ad0be6133c009805b04ca3b84062819d0172033c09540138be6133c2ac85f3099e00042d785ab0b5a118424b85030016016c1924001800217cc267801b02d2004a00dc0290001004e38080a30339000600080c70b56004c005801b1842191404686431845004e2d880c700a200042d785ab0b5a07c40128027043a004c6128c49180a01bc322870918fe1ce435b8c8305f601740308bc90ca6317a009c0250d8216c40638051000216ac2d685f3006e0bc40f0801303d60e3412e86130a620dc40164037800216bc2d584ef17be094413283750021009e2d880c7000216bc2f98027159a2c2c03686531762054c5cd8227076601d428c84ef0fe21afa013c5b1018e16bc03385f30b5a))) (q (q (ReplayFast.packedGroup 4 0xf2402d838f02d2008400d808b03ae37ec13a8efd01ba04240ea8ac9015d006e01c80068033001c090805b0032006c0288e3d002d006e00c8007007e0f4402d808b00a20e3c0eb8047045a089c3ce80431c0100660038121010604c401f83d100b600440cc8af5029a002400b81d71c7a27ea00bc29b00b60072003c121010604c401f83d100b60e3c0cc8045002e32fc0a582ad005e0a6c0e981b9039604dc3318237037e2ee4003850e802f016c0228121010604c401f83d10022066457a801b029900460148199002e0534008800d0035004601481990022053400bc0d3002e01e4019817b004e0062008c017005200ec03c8199001a0d1c0088159004e06040bd802d01f600c45bc402782b2009c00b803702fa00ac07f8b4c806f03fc5a34011868e005c014803b02420064020803700561d5c2b08e3d0c5e09440084041868e00640068017005200ec03c8199030203ec5c180318eae38f4020402b802e00a41c78199006e01ac0c24019802e01e400c4027802e00a403f8121010601e40cc812d02ae095c13683470033029c5ab4017805204840418199002e006409880b48033005c03f8019033200a4018802b002e01e41a3800d004e012c6bf8071008d012e1c78e00804f00ac0068347002e00a401d8079033206040bd80410096) (ReplayFast.packedGroup 3 0x684001803f07a20f2402d812100220144000812f002e054433b8007054e07740fd869d07060acc08680b30181001e003801e8023000c090805b0013202c01a40018006048401f83d10792016c1c7816900a20a9c0f18009025a03a411b8011010200040a7804f183d00460b48069017e05e2004c2a703c605a4004803d01d1002602d803f07a2014415381e3000603a4003c1690aba16ec008838f03321fec1fb80f101ea009457a400380b6048400180070536018c00e40078106016c15380a503f5000e003803f07a2002400d808b000624d404f86b70bc1002600c819900120194047814b057e1dcc003803f07a2)) (q (ReplayFast.packedGroup 2 0x33c4003400386be0006000800300020664153829b03b6018c11e4001801a0004002800f002200241054011800a0004007803f0d8202c40b48087067a0acc2ae8d1508be0e3c07e8663054e076c14d823d03e608343098553016e012405581b11a21002601f86c10011001e0f181dd19ea1672000c187033a) (ReplayFast.packedGroup 1 0x580010dd20004157820301360232000c0010026016c0548003054e0a6c011803f0d8202c400e801500a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25487 : (runProg 6 (evenMask 217) (s25487,get4 s25487 0) p25487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h44 h56 h60 h64 h72 h76 h80 h103 h106 h112 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25487 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4167,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z998,(R Z5347 u112 112),Z998,Z998⟩,⟨Z1765,Z7607,Z1765,Z1765⟩,(R u49 Z2682 49)⟩,⟨⟨(R u12 Z159 12),Z4507,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1197 u88 88),(R Z5579 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1950,Z7813,Z1950,Z1950⟩,(R u127 Z3038 127)⟩,⟨⟨(R u24 Z369 24),(R Z4802 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1383,Z6810,Z1383,Z1383⟩,(R u106 Z2185 106),Z3460⟩,⟨⟨(R u80 Z712 80),(R Z5122 u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1506 29),Z7120,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2509 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4235 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,Z5418,Z1030,Z1030⟩,⟨Z1824,Z7707,Z1824,Z1824⟩,Z2777⟩,⟨⟨(R u65 Z226 65),Z4584,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5667 u112 112),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,(R u103 Z2009 103),(R Z3179 u64 64)⟩,⟨⟨(R u106 Z495 106),(R Z4829 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1409,Z6848,Z1409,Z1409⟩,Z2231,Z3566⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),Z5202,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1554 29),Z7269,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2528 49),Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4347,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,Z5452,Z1091,Z1091⟩,⟨Z1854,Z7738,Z1854,Z1854⟩,(R u103 Z2832 103)⟩,⟨⟨Z291,(R Z4753 u72 72),Z291,Z291⟩,⟨(R u93 Z1293 93),(R Z5855 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2045,(R u127 Z3294 127)⟩,⟨⟨Z555,(R Z4862 u72 72),Z555,Z555⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z6900 u64 64),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R u109 Z2314 109),Z3639⟩,⟨⟨Z926,Z5241,Z926,Z926⟩,⟨Z1606,(R Z7361 u64 64),Z1606,Z1606⟩,(R u49 Z2576 49),(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4416,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),Z5521,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7774,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z2947 60)⟩,⟨⟨Z321,(R Z4775 u72 72),Z321,Z321⟩,⟨Z1344,(R Z6724 u44 44),Z1344,Z1344⟩,(R u106 Z2165 106),Z3359⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5086,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1477 29),Z7001,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2364 109),Z3721⟩,⟨⟨Z979,Z5313,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7531,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2616 113),(R Z4043 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4183,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1002 24),Z5361,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z1796 103),(R (R Z7617 u44 44) u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2719 113)⟩,⟨⟨Z177,Z4531,Z177,Z177⟩,⟨(R u24 Z1202 24),(R Z5593 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1966,(R Z7825 u44 44),Z1966,Z1966⟩,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4808 u72 72) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z6830,Z1391,Z1391⟩,Z2189,Z3488⟩,⟨⟨(R Z745 u16 16),(R Z5152 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1510 29),Z7147,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2514 113),Z3856⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4277,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u88 88),Z5425,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1831,(R Z7715 u44 44),Z1831,Z1831⟩,(R Z2781 u120 120)⟩,⟨⟨Z244,(R Z4604 u112 112),Z244,Z244⟩,⟨(R u24 Z1218 24),(R Z5700 u112 112),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u103 Z2016 103),Z3183⟩,⟨⟨(R u106 Z505 106),(R Z4838 u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1413,(R Z6856 u44 44),Z1413,Z1413⟩,(R Z2238 u111 111),Z3579⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5209,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z7285,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2532 49),Z3938⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1108 24),(R Z5468 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1858,Z7745,Z1858,Z1858⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R Z295 u72 72),(R Z4757 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1321,Z6370,Z1321,Z1321⟩,(R u56 Z2049 56),Z3326⟩,⟨⟨(R Z559 u76 76),(R (R Z4871 u72 72) u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1450,Z6912,Z1450,Z1450⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3645⟩,⟨⟨Z934,(R Z5253 u112 112),Z934,Z934⟩,⟨(R u80 Z1642 80),Z7374,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u49 Z2588 49),(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4427,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1149 24),Z5530,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7789,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2979⟩,⟨⟨(R u103 Z341 103),(R Z4784 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,(R Z6741 u44 44),Z1353,Z1353⟩,(R u106 Z2172 106),Z3385⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5093,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R Z7017 u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3756⟩,⟨⟨Z984,Z5318,Z984,Z984⟩,⟨(R Z1733 u42 42),Z7542,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u60 (R u56 Z2639 56) 60),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4202,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1008 24),Z5373,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1801,Z7688,Z1801,Z1801⟩,(R u56 Z2736 56)⟩,⟨⟨(R Z190 u72 72),Z4546,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1206 24),(R Z5612 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1971,Z7835,Z1971,Z1971⟩,(R u60 Z3056 60)⟩,⟨⟨Z455,(R Z4815 u72 72),Z455,Z455⟩,⟨Z1400,Z6834,Z1400,Z1400⟩,(R Z2212 u44 44),Z3496⟩,⟨⟨Z750,Z5163,Z750,Z750⟩,⟨(R u93 Z1530 93),(R Z7169 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2518 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4306,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z5432,Z1042,Z1042⟩,⟨(R Z1843 u44 44),Z7723,(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2785⟩,⟨⟨Z262,(R Z4675 u112 112),Z262,Z262⟩,⟨Z1254,(R Z5738 u112 112),Z1254,Z1254⟩,(R (R u103 Z2025 103) u111 111),(R Z3207 u125 125)⟩,⟨⟨(R u12 Z519 12),(R (R Z4844 u72 72) u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u60 Z1420 60),Z6861,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R (R Z2293 u76 76) u112 112) u124 124),Z3614⟩,⟨⟨Z883,(R Z5217 u112 112),Z883,Z883⟩,⟨(R u93 Z1582 93),Z7345,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2552 113),(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4384,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,(R Z5494 u112 112),Z1127,Z1127⟩,⟨Z1863,(R (R Z7753 u44 44) u64 64),Z1863,Z1863⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z299 u72 72),(R (R Z4763 u72 72) u112 112),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1329,(R Z6565 u64 64),Z1329,Z1329⟩,Z2083,Z3333⟩,⟨⟨(R Z563 u76 76),(R (R Z4896 u72 72) u112 112),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6954,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u45 Z2333 45),Z3656⟩,⟨⟨Z959,(R Z5272 u112 112),Z959,Z959⟩,⟨(R u80 Z1651 80),Z7490,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2602 113),(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4446,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1158 24),Z5540,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,(R (R Z7802 u44 44) u64 64),Z1937,Z1937⟩,(R u106 Z2991 106)⟩,⟨⟨(R u103 Z345 103),(R Z4789 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,Z6756,Z1357,Z1357⟩,(R u106 Z2176 106),Z3427⟩,⟨⟨Z671,Z5103,Z671,Z671⟩,⟨(R u93 Z1496 93),Z7029,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2459 u16 16) u64 64),Z3761⟩,⟨⟨Z989,Z5329,Z989,Z989⟩,⟨(R Z1737 u42 42),Z7559,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2664,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4215,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5388,Z1023,Z1023⟩,⟨Z1818,Z7697,Z1818,Z1818⟩,Z2754⟩,⟨⟨Z194,Z4567,Z194,Z194⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5638 u112 112),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,Z1976,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u12 Z471 12),(R (R Z4821 u72 72) u112 112),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1404,Z6840,Z1404,Z1404⟩,Z2223,Z3505⟩,⟨⟨(R u80 Z806 80),Z5193,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1534 93),Z7207,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2524 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4327,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z5441,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R Z7731 u64 64),Z1850,Z1850⟩,(R u127 Z2828 127)⟩,⟨⟨Z281,(R Z4703 u112 112),Z281,Z281⟩,⟨(R u93 Z1281 93),(R Z5774 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2030,(R u127 Z3244 127)⟩,⟨⟨Z538,(R Z4853 u72 72),Z538,Z538⟩,⟨(R u60 Z1426 60),(R Z6873 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2301 45),Z3619⟩,⟨⟨Z921,Z5229,Z921,Z921⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7350,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2556 113),(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4401 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,Z5512,Z1140,Z1140⟩,⟨Z1867,(R Z7769 u44 44),Z1867,Z1867⟩,(R u113 Z2934 113)⟩,⟨⟨Z305,(R Z4770 u72 72),Z305,Z305⟩,⟨Z1337,Z6682,Z1337,Z1337⟩,(R u109 (R u106 Z2116 106) 109),Z3341⟩,⟨⟨(R u12 Z579 12),Z5071,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1472 29),Z6987,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 (R u106 Z2360 106) 109),Z3677⟩,⟨⟨Z968,Z5283,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7514,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨Z141,Z4462,Z141,Z141⟩,⟨Z1191,(R Z5554 u112 112),Z1191,Z1191⟩,⟨Z1946,Z7808,Z1946,Z1946⟩,(R u60 Z3008 60)⟩,⟨⟨(R u24 Z356 24),(R Z4797 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1368,(R Z6772 u44 44),Z1368,Z1368⟩,(R u106 Z2181 106),Z3452⟩,⟨⟨(R Z695 u16 16),(R Z5110 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R Z7046 u44 44),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2505 49),Z3767⟩,⟨⟨(R u24 Z994 24),Z5338,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1754,(R Z7587 u64 64),Z1754,Z1754⟩,(R Z2677 u120 120),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4168,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5354,Z999,Z999⟩,⟨(R Z1788 u39 39),Z7608,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z160,Z4515,Z160,Z160⟩,⟨(R Z1198 u88 88),Z5587,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1957,Z7815,Z1957,Z1957⟩,Z3041⟩,⟨⟨(R u24 Z372 24),(R Z4803 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1384,Z6812,Z1384,Z1384⟩,(R u106 Z2186 106),Z3462⟩,⟨⟨Z715,Z5129,Z715,Z715⟩,⟨(R u29 Z1507 29),(R Z7121 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2510 113),Z3830⟩⟩,⟨⟨⟨Z35,Z4247,Z35,Z35⟩,⟨Z1031,Z5419,Z1031,Z1031⟩,⟨Z1825,Z7708,Z1825,Z1825⟩,Z2778⟩,⟨⟨(R u65 Z227 65),Z4599,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1215 24),Z5678,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u103 Z2010 103),(R Z3180 u64 64)⟩,⟨⟨Z502,(R Z4832 u72 72),Z502,Z502⟩,⟨Z1410,(R Z6849 u44 44),Z1410,Z1410⟩,Z2235,Z3572⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z5203 u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1555 29),(R Z7271 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2529 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4350 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5455,Z1095,Z1095⟩,⟨Z1855,(R Z7741 u44 44),Z1855,Z1855⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z292,(R Z4754 u72 72),Z292,Z292⟩,⟨(R u93 Z1299 93),Z6127,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u56 Z2046 56),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨Z556,(R (R Z4863 u72 72) u112 112),Z556,Z556⟩,⟨Z1440,Z6903,Z1440,Z1440⟩,(R u109 Z2315 109),Z3641⟩,⟨⟨Z927,(R Z5242 u112 112),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7370 u44 44),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2578 49),(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,Z5523,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z7775 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z323 u39 39),(R Z4778 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1345,(R Z6730 u64 64),Z1345,Z1345⟩,(R u106 Z2166 106),Z3370⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5088,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z7010,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2365 109),Z3724⟩,⟨⟨Z980,Z5314,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7539 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2617 113),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4184,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z5364,Z1003,Z1003⟩,⟨(R u103 Z1797 103),(R Z7622 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z183,(R Z4534 u112 112),Z183,Z183⟩,⟨(R u24 Z1203 24),Z5599,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1968,(R (R Z7826 u44 44) u64 64),Z1968,Z1968⟩,Z3045⟩,⟨⟨(R u65 Z441 65),(R Z4811 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6831,Z1394,Z1394⟩,Z2209,Z3489⟩,⟨⟨(R Z746 u16 16),Z5155,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R Z7151 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2515 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4279,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),(R Z5426 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,(R Z7716 u44 44),Z1834,Z1834⟩,(R Z2782 u120 120)⟩,⟨⟨Z247,Z4615,Z247,Z247⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5712 u112 112),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,(R u103 Z2019 103),Z3195⟩,⟨⟨(R Z506 u76 76),(R Z4839 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,Z6857,Z1414,Z1414⟩,(R Z2240 u111 111),Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5210,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R Z7291 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2549 113),(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4364,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1111 24),Z5475,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1860,Z7746,Z1860,Z1860⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R Z296 u72 72),(R Z4758 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1322,Z6495,Z1322,Z1322⟩,(R u56 Z2050 56),Z3327⟩,⟨⟨(R Z560 u76 76),(R Z4874 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6924,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,Z2329,Z3647⟩,⟨⟨Z936,Z5256,Z936,Z936⟩,⟨(R u80 Z1644 80),(R Z7376 u64 64),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2589 49),(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1151 24),Z5533,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1917 109),(R Z7798 u44 44),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u103 Z342 103),(R Z4785 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,(R Z6747 u64 64),Z1354,Z1354⟩,(R u106 Z2173 106),Z3412⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5097 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R Z7018 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨⟨Z985,(R Z5322 u112 112),Z985,Z985⟩,⟨(R Z1734 u42 42),Z7543,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u60 (R u56 Z2645 56) 60),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4203,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,(R Z5377 u112 112),Z1009,Z1009⟩,⟨(R u103 Z1808 103),Z7689,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u56 Z2748 56)⟩,⟨⟨(R Z191 u76 76),Z4547,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1207 24),Z5619,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1972,Z7844,Z1972,Z1972⟩,(R u60 Z3061 60)⟩,⟨⟨Z459,(R Z4816 u72 72),Z459,Z459⟩,⟨Z1401,Z6835,Z1401,Z1401⟩,(R Z2214 u44 44),Z3498⟩,⟨⟨(R u80 Z755 80),(R Z5178 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),Z7180,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2519 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z5434,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1844 u44 44),Z7724,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z2786 u120 120)⟩,⟨⟨Z263,Z4686,Z263,Z263⟩,⟨(R u29 Z1255 29),Z5741,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R u103 Z2027 103) u111 111),(R Z3208 u125 125)⟩,⟨⟨(R u12 Z521 12),(R Z4847 u72 72),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u12 Z1421 12),(R Z6862 u64 64),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u45 Z2297 45),Z3615⟩,⟨⟨Z906,Z5220,Z906,Z906⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z7346 u44 44),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2553 113),(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4387,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z5497,Z1128,Z1128⟩,⟨Z1864,(R Z7758 u64 64),Z1864,Z1864⟩,(R u49 Z2895 49)⟩,⟨⟨Z300,(R Z4766 u72 72),Z300,Z300⟩,⟨Z1330,(R Z6567 u64 64),Z1330,Z1330⟩,(R u45 Z2096 45),Z3335⟩,⟨⟨(R u12 Z567 12),Z5058,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R Z6958 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2337 45),Z3660⟩,⟨⟨Z960,Z5275,Z960,Z960⟩,⟨(R Z1654 u88 88),Z7493,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2603 113),(R Z4025 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4450 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,Z5545,Z1186,Z1186⟩,⟨Z1940,Z7803,Z1940,Z1940⟩,(R u106 Z2992 106)⟩,⟨⟨(R u103 Z346 103),(R Z4790 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,(R Z6757 u44 44),Z1358,Z1358⟩,(R u106 Z2177 106),Z3434⟩,⟨⟨(R Z692 u16 16),Z5104,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7030 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3762⟩,⟨⟨(R u24 Z990 24),Z5330,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u106 Z1749 106),(R Z7565 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2670,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4216,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1024,(R Z5403 u112 112),Z1024,Z1024⟩,⟨Z1819,Z7699,Z1819,Z1819⟩,Z2768⟩,⟨⟨(R u1 Z195 1),(R Z4569 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5641,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,(R u103 Z2004 103),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z484 u42 42),(R Z4824 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1406,(R Z6841 u44 44),Z1406,Z1406⟩,Z2224,Z3506⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5196,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z7240,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2525 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4333,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z5445,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z7733,Z1851,Z1851⟩,(R u103 Z2829 103)⟩,⟨⟨Z282,(R Z4704 u112 112),Z282,Z282⟩,⟨(R u93 Z1286 93),(R Z5781 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2041,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z550,(R (R Z4854 u72 72) u112 112),Z550,Z550⟩,⟨(R u12 Z1427 12),Z6876,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u45 Z2303 45),Z3620⟩,⟨⟨Z922,(R Z5230 u112 112),Z922,Z922⟩,⟨(R u93 Z1593 93),(R Z7352 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2557 113),(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4403 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z5515,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,Z7770,Z1868,Z1868⟩,(R u113 Z2939 113)⟩,⟨⟨Z308,(R Z4771 u72 72),Z308,Z308⟩,⟨Z1341,Z6713,Z1341,Z1341⟩,(R u109 Z2121 109),Z3351⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5078,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1473 29),Z6988,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 (R u106 Z2361 106) 109),Z3716⟩,⟨⟨Z969,(R Z5298 u112 112),Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2613 113),(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4463,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1193,Z5557,Z1193,Z1193⟩,⟨Z1947,Z7809,Z1947,Z1947⟩,(R u60 Z3009 60)⟩,⟨⟨(R u24 Z359 24),(R Z4799 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1369,Z6798,Z1369,Z1369⟩,(R u106 Z2182 106),Z3454⟩,⟨⟨(R u80 Z708 80),Z5113,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),Z7057,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2506 113),Z3773⟩,⟨⟨(R u24 Z995 24),Z5342,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u106 Z1755 106),Z7589,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z2678 u124 124),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4171 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1000 24),Z5357,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1789,Z7609,Z1789,Z1789⟩,(R u113 Z2713 113)⟩,⟨⟨(R u12 Z161 12),Z4517,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1199 u88 88),Z5589,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,(R Z7816 u64 64),Z1963,Z1963⟩,(R u127 Z3042 127)⟩,⟨⟨(R u1 Z408 1),(R Z4804 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R Z6817 u64 64),Z1385,Z1385⟩,(R u106 Z2187 106),Z3463⟩,⟨⟨Z722,(R Z5133 u112 112),Z722,Z722⟩,⟨(R u29 Z1508 29),(R Z7145 u44 44),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2511 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1035,Z5420,Z1035,Z1035⟩,⟨Z1828,Z7709,Z1828,Z1828⟩,Z2779⟩,⟨⟨(R u65 Z232 65),Z4600,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5693 u112 112),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,(R u103 Z2013 103),(R Z3181 u64 64)⟩,⟨⟨(R u106 Z503 106),(R (R Z4833 u72 72) u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1411,Z6850,Z1411,Z1411⟩,(R Z2236 u111 111),Z3574⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5206,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z7277 u44 44) u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2530 49),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4351 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,Z5458,Z1102,Z1102⟩,⟨Z1856,Z7742,Z1856,Z1856⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z293,(R Z4755 u72 72),Z293,Z293⟩,⟨Z1304,(R Z6166 u64 64),Z1304,Z1304⟩,(R u56 Z2047 56),Z3317⟩,⟨⟨Z557,(R Z4866 u72 72),Z557,Z557⟩,⟨Z1441,Z6906,Z1441,Z1441⟩,(R u109 Z2322 109),Z3642⟩,⟨⟨Z932,Z5245,Z932,Z932⟩,⟨(R u80 Z1638 80),Z7372,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2579 49),(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4423,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z5526,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),(R Z7776 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2971 u42 42)⟩,⟨⟨(R Z325 u39 39),(R (R Z4779 u72 72) u112 112),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1347,Z6737,Z1347,Z1347⟩,(R u106 Z2170 106),Z3372⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5089,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z7011,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2383 45),Z3733⟩,⟨⟨Z981,Z5315,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7540,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2628,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4191,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1006 24),(R Z5368 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z1798 103),Z7625,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z2731 u125 125)⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4535 u112 112),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1204 24),(R Z5603 u112 112),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,(R Z7830 u44 44),Z1969,Z1969⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z4813 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z6832 u44 44),Z1395,Z1395⟩,(R Z2210 u44 44),Z3493⟩,⟨⟨(R Z747 u16 16),Z5159,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z7157 u44 44) u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2516 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4280,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u88 88),Z5429,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1837,Z7719,Z1837,Z1837⟩,(R Z2783 u120 120)⟩,⟨⟨Z249,Z4616,Z249,Z249⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5719,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,(R u103 Z2022 103),Z3198⟩,⟨⟨Z512,(R Z4840 u72 72),Z512,Z512⟩,⟨(R u12 Z1416 12),Z6858,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R Z2241 u111 111),Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5213,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z7312,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2550 113),(R Z3979 u72 72)⟩⟩,⟨⟨⟨Z88,Z4378,Z88,Z88⟩,⟨Z1114,(R Z5476 u112 112),Z1114,Z1114⟩,⟨Z1861,(R Z7747 u64 64),Z1861,Z1861⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R Z297 u72 72),(R Z4759 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1327,Z6502,Z1327,Z1327⟩,(R u103 Z2057 103),Z3328⟩,⟨⟨(R Z561 u76 76),(R (R Z4889 u72 72) u112 112),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6925 u44 44),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u45 Z2331 45),Z3649⟩,⟨⟨Z941,Z5259,Z941,Z941⟩,⟨Z1645,(R (R Z7382 u44 44) u64 64),Z1645,Z1645⟩,(R u49 Z2590 49),(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4435,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1154 24),Z5536,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,(R Z7799 u44 44),Z1924,Z1924⟩,(R u106 Z2989 106)⟩,⟨⟨Z343,(R Z4786 u72 72),Z343,Z343⟩,⟨Z1355,Z6750,Z1355,Z1355⟩,(R u106 Z2174 106),Z3417⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5100,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z7021 u44 44) u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2457 u16 16) u44 44),Z3759⟩,⟨⟨Z986,Z5325,Z986,Z986⟩,⟨Z1735,Z7544,Z1735,Z1735⟩,(R u60 (R u56 Z2646 56) 60),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4207,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z5380,Z1018,Z1018⟩,⟨(R u103 Z1809 103),(R Z7690 u44 44),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u56 Z2749 56)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4555,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5620 u112 112),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1974,Z7846,Z1974,Z1974⟩,(R u60 Z3067 60)⟩,⟨⟨(R u12 Z460 12),(R Z4817 u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1402,(R Z6838 u64 64),Z1402,Z1402⟩,Z2217,Z3500⟩,⟨⟨(R u80 Z756 80),Z5181,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1532 93),(R Z7181 u44 44),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2521 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1056 29),Z5437,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1846,Z7725,Z1846,Z1846⟩,Z2787⟩,⟨⟨Z267,Z4687,Z267,Z267⟩,⟨(R u29 Z1266 29),(R Z5745 u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R (R u103 Z2028 103) u111 111),(R Z3209 u125 125)⟩,⟨⟨(R u12 Z522 12),(R Z4849 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z6863 u44 44),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u45 Z2298 45),Z3616⟩,⟨⟨Z907,Z5222,Z907,Z907⟩,⟨(R u93 Z1590 93),Z7347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2554 113),(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4388,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,(R Z5501 u112 112),Z1131,Z1131⟩,⟨Z1865,Z7761,Z1865,Z1865⟩,(R u113 Z2921 113)⟩,⟨⟨Z302,(R Z4768 u72 72),Z302,Z302⟩,⟨Z1335,(R Z6599 u64 64),Z1335,Z1335⟩,(R u109 (R u106 Z2110 106) 109),Z3337⟩,⟨⟨(R u12 Z568 12),Z5064,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1469 29),Z6984,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2338 45),Z3672⟩,⟨⟨Z962,Z5279,Z962,Z962⟩,⟨Z1659,Z7495,Z1659,Z1659⟩,(R u113 Z2604 113),(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4451 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R Z5546 u112 112),Z1187,Z1187⟩,⟨Z1943,Z7804,Z1943,Z1943⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z347 u72 72),(R Z4793 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1359,Z6768,Z1359,Z1359⟩,(R u106 Z2178 106),Z3439⟩,⟨⟨(R Z693 u16 16),Z5106,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,Z7032,Z1500,Z1500⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩,⟨⟨Z991,Z5334,Z991,Z991⟩,⟨(R u106 Z1752 106),Z7580,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z2675 u120 120) u124 124),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4219,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z5406,Z1025,Z1025⟩,⟨Z1821,(R Z7705 u44 44),Z1821,Z1821⟩,Z2769⟩,⟨⟨Z218,(R Z4572 u112 112),Z218,Z218⟩,⟨(R u24 Z1212 24),(R Z5645 u112 112),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u103 Z2006 103),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z491,(R Z4827 u72 72),Z491,Z491⟩,⟨Z1407,Z6842,Z1407,Z1407⟩,Z2225,Z3531⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z5198,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1536 93),(R Z7241 u44 44),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2526 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4335,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z5448,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R Z7734 u44 44),Z1852,Z1852⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z283,(R Z4751 u72 72),Z283,Z283⟩,⟨(R u93 Z1287 93),(R Z5802 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u56 Z2042 56),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z551,(R Z4857 u72 72),Z551,Z551⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6893,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u45 Z2306 45),Z3632⟩,⟨⟨Z923,Z5233,Z923,Z923⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7354,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2558 113),(R Z3995 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4414,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),(R Z5516 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1869,Z7771,Z1869,Z1869⟩,(R Z2942 u125 125)⟩,⟨⟨Z314,(R Z4772 u72 72),Z314,Z314⟩,⟨Z1342,Z6720,Z1342,Z1342⟩,(R u109 Z2122 109),Z3352⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5079,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1475 29),Z6996,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 (R u106 Z2362 106) 109),Z3718⟩,⟨⟨Z970,Z5301,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7521 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2614 113),(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4471,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1195 u88 88),(R Z5572 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1948,Z7810,Z1948,Z1948⟩,(R Z3025 u63 63)⟩,⟨⟨(R u24 Z363 24),(R Z4800 u72 72),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1380,(R Z6805 u64 64),Z1380,Z1380⟩,(R u106 Z2183 106),Z3456⟩,⟨⟨(R u80 Z710 80),Z5118,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1504 29),Z7087,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2507 113),Z3774⟩,⟨⟨(R u24 Z996 24),Z5343,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u106 Z1756 106),(R Z7598 u44 44),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R Z2679 u120 120) u124 124),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4172 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1001 24),(R Z5358 u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1791 u39 39),(R Z7611 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2714 113)⟩,⟨⟨Z164,Z4519,Z164,Z164⟩,⟨Z1200,Z5592,Z1200,Z1200⟩,⟨Z1964,(R Z7820 u44 44),Z1964,Z1964⟩,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z434 65),(R Z4807 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z6829,Z1388,Z1388⟩,(R u106 Z2188 106),Z3467⟩,⟨⟨Z724,Z5139,Z724,Z724⟩,⟨(R u29 Z1509 29),Z7146,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2513 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4262,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1036 u88 88),Z5422,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1830,(R Z7713 u44 44),Z1830,Z1830⟩,Z2780⟩,⟨⟨(R u65 Z233 65),(R Z4603 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5696,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,(R u103 Z2015 103),(R Z3182 u64 64)⟩,⟨⟨(R u106 Z504 106),(R Z4836 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1412,Z6853,Z1412,Z1412⟩,(R Z2237 u111 111),Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5208,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z7284,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2531 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4352 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1107 24),(R Z5459 u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,Z7743,Z1857,Z1857⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R Z294 u72 72),(R Z4756 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1307,Z6255,Z1307,Z1307⟩,Z2048,Z3325⟩,⟨⟨Z558,(R Z4870 u72 72),Z558,Z558⟩,⟨Z1444,(R Z6910 u44 44),Z1444,Z1444⟩,(R u109 Z2326 109),Z3644⟩,⟨⟨Z933,Z5249,Z933,Z933⟩,⟨Z1639,Z7373,Z1639,Z1639⟩,(R u49 Z2587 49),(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4426,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z5527 u112 112),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7781 u44 44) u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u106 Z2978 106)⟩,⟨⟨Z340,(R Z4782 u72 72),Z340,Z340⟩,⟨Z1349,Z6740,Z1349,Z1349⟩,(R u106 Z2171 106),Z3382⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5090,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1485 93),(R Z7015 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2386 45),Z3735⟩,⟨⟨Z983,Z5316,Z983,Z983⟩,⟨Z1712,Z7541,Z1712,Z1712⟩,(R u60 (R u56 Z2633 56) 60),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4195,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1007 24),Z5371,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1799,(R Z7629 u64 64),Z1799,Z1799⟩,Z2734⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4536 u112 112),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5611,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1970,Z7833,Z1970,Z1970⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z447 65),(R Z4814 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6833,Z1396,Z1396⟩,(R Z2211 u44 44),Z3495⟩,⟨⟨(R Z748 u16 16),(R Z5160 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),Z7165,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2517 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4296 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),Z5431,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1840 u44 44),(R Z7722 u64 64),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R Z2784 u120 120)⟩,⟨⟨Z261,(R Z4674 u112 112),Z261,Z261⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5723,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,(R (R u103 Z2024 103) u111 111),(R Z3206 u125 125)⟩,⟨⟨(R u12 Z518 12),(R Z4843 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u60 Z1417 60),Z6860,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u106 Z2270 106),Z3613⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z7319 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2551 113),(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4379,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1120,Z5479,Z1120,Z1120⟩,⟨Z1862,(R Z7748 u44 44),Z1862,Z1862⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨Z298,(R Z4762 u72 72),Z298,Z298⟩,⟨Z1328,Z6538,Z1328,Z1328⟩,(R (R (R Z2082 u72 72) u112 112) u120 120),Z3331⟩,⟨⟨(R Z562 u76 76),(R Z4892 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6951,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u45 Z2332 45),Z3651⟩,⟨⟨Z957,(R Z5263 u112 112),Z957,Z957⟩,⟨(R u80 Z1648 80),Z7390,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u49 Z2591 49),(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4436,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1155 24),(R Z5537 u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,(R Z7801 u44 44),Z1936,Z1936⟩,Z2990⟩,⟨⟨(R u103 Z344 103),(R Z4788 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1356,Z6751,Z1356,Z1356⟩,(R u106 Z2175 106),Z3418⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5102,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z7023,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3760⟩,⟨⟨Z988,Z5328,Z988,Z988⟩,⟨(R Z1736 u42 42),(R Z7545 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u56 Z2647 56),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4211,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z5384,Z1019,Z1019⟩,⟨Z1815,Z7691,Z1815,Z1815⟩,(R u56 Z2750 56)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4556,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1209 24),Z5623,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1975,(R Z7848 u64 64),Z1975,Z1975⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u12 Z462 12),(R Z4820 u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1403,Z6839,Z1403,Z1403⟩,Z2219,Z3501⟩,⟨⟨(R Z776 u111 111),(R Z5185 u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1533 93),(R Z7187 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2522,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R Z5438 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,Z7727,Z1849,Z1849⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z270,(R Z4702 u112 112),Z270,Z270⟩,⟨(R u29 Z1267 29),(R Z5756 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R (R u103 Z2029 103) u111 111),(R u127 Z3242 127)⟩,⟨⟨Z531,(R Z4850 u72 72),Z531,Z531⟩,⟨(R u12 Z1425 12),(R (R Z6868 u44 44) u64 64),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2299 45),Z3618⟩,⟨⟨Z920,Z5223,Z920,Z920⟩,⟨(R u93 Z1591 93),Z7349,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2555 113),(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4399,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1139,Z5510,Z1139,Z1139⟩,⟨Z1866,(R Z7762 u64 64),Z1866,Z1866⟩,(R u113 Z2928 113)⟩,⟨⟨Z303,(R Z4769 u72 72),Z303,Z303⟩,⟨Z1336,(R (R Z6651 u44 44) u64 64),Z1336,Z1336⟩,(R u109 (R u106 Z2115 106) 109),Z3339⟩,⟨⟨(R u12 Z573 12),(R Z5068 u112 112),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1471 29),(R Z6985 u44 44),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2339 45),Z3675⟩,⟨⟨Z967,(R Z5280 u112 112),Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7500 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2605 113),(R Z4028 u72 72)⟩⟩,⟨⟨⟨Z139,(R Z4452 u112 112),Z139,Z139⟩,⟨Z1190,Z5553,Z1190,Z1190⟩,⟨Z1945,(R Z7807 u64 64),Z1945,Z1945⟩,Z2999⟩,⟨⟨Z354,(R (R Z4794 u72 72) u112 112),Z354,Z354⟩,⟨Z1360,Z6771,Z1360,Z1360⟩,(R u106 Z2180 106),Z3451⟩,⟨⟨(R Z694 u16 16),Z5109,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z7045,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2490 49),Z3764⟩,⟨⟨Z992,(R Z5335 u112 112),Z992,Z992⟩,⟨(R u106 Z1753 106),Z7582,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2676 u120 120) u124 124),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,(R Z5410 u112 112),Z1029,Z1029⟩,⟨Z1822,Z7706,Z1822,Z1822⟩,Z2770⟩,⟨⟨(R u65 Z221 65),Z4583,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1213 24),Z5654,(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u103 Z2007 103),Z3158⟩,⟨⟨(R u106 Z492 106),(R Z4828 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1408,Z6845,Z1408,Z1408⟩,Z2230,Z3564⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z5199,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨Z1552,Z7254,Z1552,Z1552⟩,(R u49 Z2527 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R Z5449 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,Z7735,Z1853,Z1853⟩,(R u127 Z2831 127)⟩,⟨⟨Z290,(R Z4752 u72 72),Z290,Z290⟩,⟨(R u93 Z1292 93),(R Z5809 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u56 Z2044 56),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z554,(R Z4859 u72 72),Z554,Z554⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z6894 u44 44),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u45 Z2312 45),Z3633⟩,⟨⟨Z924,Z5238,Z924,Z924⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7358,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,Z2575,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4415,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),Z5519,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z7773,Z1871,Z1871⟩,Z2946⟩,⟨⟨Z317,(R Z4773 u72 72),Z317,Z317⟩,⟨Z1343,Z6723,Z1343,Z1343⟩,(R u106 Z2164 106),Z3357⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z5083 u112 112),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1476 29),(R Z7000 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2363 109),Z3719⟩,⟨⟨Z971,(R Z5305 u112 112),Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7523,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2615 113),(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4479,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1196 u88 88),Z5575,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1949,Z7812,Z1949,Z1949⟩,(R u127 Z3037 127)⟩,⟨⟨(R u24 Z365 24),(R Z4801 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1381,Z6807,Z1381,Z1381⟩,(R u106 Z2184 106),Z3458⟩,⟨⟨(R u80 Z711 80),Z5121,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1505 29),(R Z7106 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2508 113),Z3823⟩,⟨⟨Z997,Z5346,Z997,Z997⟩,⟨Z1761,(R Z7605 u44 44),Z1761,Z1761⟩,(R (R Z2680 u120 120) u124 124),Z4156⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25487 ok25487)
