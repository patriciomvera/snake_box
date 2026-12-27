import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s32986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 1071984265803972646) (lf 90117)) (node (lf 1400995) (lf 117658683621460) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 8265006136212335362102) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 972852292208951304) (lf 1892581) (lf 1892581))) (node (node (lf 4899086345) (lf 3178833) (lf 9076870042139403075640) (lf 4899086345)) (node (lf 90673421238059478307602444) (lf 918813494458548240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147973) (lf 85221278613512) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071986469458493610) (lf 1098956382188994574) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473615) (lf 107212047613968) (lf 9076897092324469669996) (lf 3288473615)) (node (lf 64325255864341) (lf 94563637493788) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843385361) (lf 91269867372582) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507124990184) (lf 738672807629848598) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 819738705199775878) (lf 131952334995484) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655833) (lf 810742496564248620) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509769) (lf 639585919246123016) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544365527102) (lf 7231952429390097743908) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335435) (lf 3457327) (lf 1107993268392067120) (lf 1335435)) (node (lf 6912663591) (lf 1144046255204073539) (lf 6912663591) (lf 6912663591)) (node (lf 680003) (lf 7896107289032050409536) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 6051171644292049518604) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3440987) (lf 9076770969544670511172) (lf 1006739467)) (node (lf 61026184060943) (lf 819738698689249304) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181279307) (lf 972862741059141644) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823917) (lf 738671705970737172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79724123619464) (lf 107212584484888) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859460757) (lf 864790088797028380) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 118757658394672) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547829) (lf 127553415544854) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 1144008874291871788) (lf 3825410069) (lf 3825410069)) (node (lf 101717040857240) (lf 963864884029325356) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810643) (lf 8707538817509052563464) (lf 1810643) (lf 1810643)) (node (lf 17248952513) (lf 1044943976207532068) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 135255500439600) (lf 11074084997)) (node (lf 3825606693) (lf 963849490866077712) (lf 3825606693) (lf 3825606693)) (node (lf 1026932878649893058) (lf 8855446067257749012544) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074085041038983332) (lf 9076626823570268815372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098442) (lf 3342701) (lf 1062977068696698950) (lf 81000834017453136398098442)) (node (lf 1071961176664227982) (lf 8264925054926368129048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 85222083657748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584177088541573166) (lf 127553281327124) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 46731190509587) (lf 1008895936929988632) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104703966975552176150) (lf 900825483422728220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 127556503429188) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310192311) (lf 140747555340310) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119309428007061) (lf 864791194952532022) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466539) (lf 918829987132964910) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 7969741112153366380552) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1099005863434027044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 9002902921859335503928) (lf 4764852231)) (node (lf 15772000427) (lf 7527091316375616405520) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 1080981565829988436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 6051207674188580175886) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239499) (lf 3408249) (lf 140753326932048) (lf 3154239499)) (node (lf 7583703057) (lf 7896107267041817853976) (lf 7583703057) (lf 7583703057)) (node (lf 16040681615) (lf 972862741730230294) (lf 16040681615) (lf 16040681615)) (node (lf 9372026984762366017710) (lf 1153030366190682132) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966248267922) (lf 105564055535644) (lf 98966248267922) (lf 98966248267922)) (node (lf 135801968320663) (lf 1080976068271767580) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 127557845606488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 8707610890496253411364) (lf 1040507) (lf 1040507))) (node (node (lf 532509) (lf 963875879145463872) (lf 532509) (lf 532509)) (node (lf 1564735) (lf 9371810779537410097204) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1044936277746974728) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7305739406784581795878) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 882806686598234160) (lf 286739)) (node (lf 88255274414894044026257412) (lf 123158389325908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 8265042165009354391606) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 1098953083654373384) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499207) (lf 3391829) (lf 8707755023276515573828) (lf 110510650499207)) (node (lf 130304812884133) (lf 963849490866536464) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 1071941932593037320) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662989) (lf 1044942875219492878) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 26939175837705) (lf 810737552788455440) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 1144008871808172060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755344) (lf 891803996086911014) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986913395) (lf 8781388851895389683734) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386017198214) (lf 139646432993308) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 466997) (lf 8264961094718503436332) (lf 466997) (lf 466997)) (node (lf 123159866687688) (lf 666607514862911496) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153061708850118878) (lf 1044936279626022948) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 1062958370958917680) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 684626313834856464) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728707) (lf 918839882737614912) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1044917586317459468) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3408225) (lf 1108013064836268100) (lf 11476787339)) (node (lf 91276186993368266130636814) (lf 83568521084952) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 1098963530625744908) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 7969732111551181389844) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 810731500307120152) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 963869282075574300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 135250333057072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896951) (lf 7305739397988488773654) (lf 7986896951) (lf 7986896951))) (node (node (lf 3825410057) (lf 95668451049518) (lf 3825410057) (lf 3825410057)) (node (lf 499763) (lf 7379508373079091216430) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 7231862342004387381256) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 972867685371740196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 140753461166128) (lf 13221601413)) (node (lf 10920724719606016802824) (lf 6641602564839673528336) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1026932878448541828) (lf 1080973869248577608) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 1044943974596919308) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 3260783) (lf 9076861042636729712710) (lf 95117487743109)) (node (lf 62125695688749) (lf 8264952076524132401176) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306960629957) (lf 85222083919892) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735783) (lf 140747420860436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 1144003925751349272) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669491) (lf 1008911876090232860) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 1107993270875504708) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280234678) (lf 140753058840598) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 972878684850667668) (lf 1008906383028650038) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 8855446057362144362542) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 828737101985349640) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 1153051257985663012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 127555697508408) (lf 9597689991)) (node (lf 1417261) (lf 9371765723749927010320) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 9371954913417183887446) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582820) (lf 7231862345302922264590) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 96216999387271) (lf 3539321) (lf 140753059381336) (lf 96216999387271)) (node (lf 7717953587) (lf 1008889885857841176) (lf 7717953587) (lf 7717953587)) (node (lf 130856783528134) (lf 747687708499165220) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856716849) (lf 1098959680724140052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 109955995164700) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 131948912214044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 130857454231662) (lf 5973401685) (lf 5973401685)) (node (lf 17248985309) (lf 1153012775078117412) (lf 17248985309) (lf 17248985309))) (node (node (lf 794649) (lf 1008913531800387648) (lf 794649) (lf 794649)) (node (lf 8523358271) (lf 8855337974269622157364) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 1044942874816839688) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 9076626837863919976486) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3506473) (lf 1062950674377408560) (lf 1204357)) (node (lf 125906229436549) (lf 1080981565829988419) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 1008906378532257846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 8707836055084459556872) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3359063) (lf 972885277557784644) (lf 110511187435657)) (node (lf 1062944631225090188) (lf 8855401004873196158992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 698140415009931276) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177963) (lf 140747018469390) (lf 16175177963) (lf 16175177963))) (node (node (lf 44533509398541) (lf 900799095143424016) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025331) (lf 900815587817930780) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 1062940781927301158) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 747680004737122326) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 810742501865848876) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 7527172396562072010796) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 666607517010395144) (lf 778333) (lf 778333)) (node (lf 1148553160883421374) (lf 9076626836764408348708) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 15569911856) (lf 2483101701)) (node (lf 1035927981061849222) (lf 774698303697944592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412128261) (lf 9371864829330008408128) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 7969732107153134878732) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932939) (lf 3514795) (lf 972886377069412422) (lf 42333143932939)) (node (lf 131403384971431) (lf 1143997876691763224) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 747682759824424974) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855504637150434525356) (lf 6789149498030877360148) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 864774695835664408) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 864791188308672540) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 101165472284728) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 891795194960723990) (lf 7986798679) (lf 7986798679))) (node (node (lf 84122774184073) (lf 1144009973803499566) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751533025017898) (lf 7379562416274619760686) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1663131) (lf 1044925282630533128) (lf 1663131) (lf 1663131)) (node (lf 3227907) (lf 1098968476817162276) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 882806687403638840) (lf 7231862348606289805445)) (node (lf 1333096279248764936) (lf 7895981161854204739600) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 12027736542807803314182) (lf 9371954905720602493000) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 8707836057283482812428) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 3375473) (lf 1108004263508508752) (lf 774698310208405636)) (node (lf 62126769446959) (lf 9371765728147973521432) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097464516) (lf 1107970730417373204) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194287) (lf 9076626827968315326484) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801122309) (lf 95662008287260) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107859607) (lf 109956800512028) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 127556637646918) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913337) (lf 1153056754604359702) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269899) (lf 900825489529700416) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 7527091336166825705524) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 972852292208689160) (lf 778327) (lf 778327)) (node (lf 3162383) (lf 882796790993518630) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 8781623057767711047736) (lf 10134610055)) (node (lf 59926672416805) (lf 7896071233846752313360) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852101) (lf 698139315229851656) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957033566408) (lf 1044925283033186318) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11745222791) (lf 3359103) (lf 1071986469256413292) (lf 11745222791)) (node (lf 16308936883) (lf 8855446045267516456984) (lf 16308936883) (lf 16308936883)) (node (lf 130856783495310) (lf 882795697320525860) (lf 130856783495310) (lf 130856783495310)) (node (lf 1657386792661942320) (lf 140753058824212) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546404981246148614) (lf 5637693468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 1144031961552699420) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401625) (lf 1071986464089030764) (lf 5973401625) (lf 5973401625)) (node (lf 140753864851644) (lf 90165322580004) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 4362313753) (lf 1144021520621748288) (lf 4362313753) (lf 4362313753)) (node (lf 516143) (lf 8265060178308352278580) (lf 516143) (lf 516143)) (node (lf 123709958095064) (lf 1153029265873731592) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490077) (lf 1044943976341749798) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 891820483057057840) (lf 1204359)) (node (lf 1026919682161262724) (lf 1080987068958376032) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 140750441906360) (lf 9371954895824997842998) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990851) (lf 1108013060809736200) (lf 1990851) (lf 1990851))) (node (node (lf 900803497552822404) (lf 3178841) (lf 1107993268392165444) (lf 900803497552822404)) (node (lf 1433647) (lf 9372026932528314974224) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 828747552983023628) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 6789077440436839301140) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 1008913528579162128) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 1008901980485435420) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 101165472088112) (lf 16309182611) (lf 16309182611)) (node (lf 7852679221) (lf 828744798566744086) (lf 7852679221) (lf 7852679221))) (node (node (lf 5972893719) (lf 918841537910636588) (lf 5972893719) (lf 5972893719)) (node (lf 106115288719513) (lf 918828887621337132) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 6789077433839769534472) (lf 680011) (lf 680011)) (node (lf 141304358904033) (lf 7969876235535350530084) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 140751984590896) (lf 4630683653)) (node (lf 2617548809) (lf 864770297587531792) (lf 2617548809) (lf 2617548809)) (node (lf 97926681115941660810297348) (lf 1144019866924777536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 7231952416195958210572) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 3359083) (lf 1107994367903793222) (lf 42334217707533)) (node (lf 855780147877691534) (lf 7895981166252251250712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 1062934733740933134) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 9002758786880050085908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161436819) (lf 89620398899224) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 963870381587218460) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 140749837656120) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 972859988790345750) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 119307280507017) (lf 1008905279020490804) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548443) (lf 7896107279136445759534) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 6789149491433807593480) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 8707836070477622345764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 1153029269094957112) (lf 2617319431)) (node (lf 7181017131) (lf 8855220860888101011472) (lf 7181017131) (lf 7181017131)) (node (lf 15503794375) (lf 1144026463994544204) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 140753058758668) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3506545) (lf 134155988795472) (lf 918828891447050372)) (node (lf 7583703085) (lf 7896071238244798824472) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 828747553654112278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1153029266679037972) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190675) (lf 100066497314844) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 1144024264971190300) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 129752774836304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716105818168) (lf 7305658340891777351716) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 778255) (lf 105564055699520) (lf 778255) (lf 778255)) (node (lf 1581245) (lf 864790090139303988) (lf 1581245) (lf 1581245)) (node (lf 17114603743) (lf 140746615554056) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 1071947978161651750) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 1108013064030961720) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 900799095949033488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101460473106039095364) (lf 85221278351368) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726091) (lf 9076536752677232869390) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 3473791) (lf 140753462165614) (lf 26939175854093)) (node (lf 1482805) (lf 819749693805658140) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 1062939682415673380) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363561) (lf 738672805482364950) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118207768879239) (lf 123151745048604) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 7527055302971760164908) (lf 4362543159) (lf 4362543159)) (node (lf 5973385241) (lf 630578717843881992) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 1071946878650023972) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 112163272949836) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 7379562420672666271798) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652184) (lf 8707754990291166740488) (lf 140752589652184) (lf 140752589652184)) (node (lf 3490079) (lf 127554489548838) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 1108013062823002150) (lf 155653)) (node (lf 1466531) (lf 117653516222531) (lf 1466531) (lf 1466531)) (node (lf 1144019871287656622) (lf 8855301946572114755638) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925349) (lf 127552476282888) (lf 1925349) (lf 1925349))) (node (node (lf 4899151881) (lf 3211601) (lf 891820483728162884) (lf 4899151881)) (node (lf 95119232770189) (lf 7896125277042280857616) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 972862740790706184) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1107963581577953294) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 774708755769425936) (lf 1153056760375722092) (lf 5435957263)) (node (lf 64324987297813) (lf 963864884028997660) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755400) (lf 91267719888934) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140753663541484) (lf 7969732112650693017622) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 963853893275631750) (lf 131948912074780) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362543157) (lf 7896017206044386557996) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509721) (lf 1044913188002447368) (lf 123709622509721) (lf 123709622509721)) (node (lf 115457101795695841518534718) (lf 7305739405685070168100) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597579) (lf 3309873) (lf 140750642249776) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 684626310076760080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 8265042170506912530496) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 639588116121894924) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3490139) (lf 1153040265016705092) (lf 9597722763)) (node (lf 61026049810471) (lf 864774695634042904) (lf 61026049810471) (lf 61026049810471)) (node (lf 12175328511995280900106) (lf 127553751842828) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16175177933) (lf 6789140490831622602772) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731948684) (lf 774708756306296856) (lf 9731948684) (lf 9731948684)) (node (lf 134702322458773) (lf 900818886352863260) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 15570526256) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 1107967979624464406) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5972893717) (lf 810743601377476654) (lf 5972893717) (lf 5972893717)) (node (lf 105565532897432) (lf 1008900880974118956) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810635) (lf 1153003977105915912) (lf 1810635) (lf 1810635)) (node (lf 17248821441) (lf 9002902910864219226148) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 17181769776) (lf 13221568645)) (node (lf 3288637449) (lf 1008885487810871312) (lf 3288637449) (lf 3288637449)) (node (lf 918844288368394372) (lf 9371954901322555981888) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 7969876222341210996748) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098436) (lf 3162479) (lf 1108013064970485830) (lf 81000834017453136398098436)) (node (lf 3288719405) (lf 6715425574329711493144) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871749) (lf 828747553519894548) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 1062930883168043028) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801122323) (lf 1008889885857701912) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407757334) (lf 918839882200645660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1062957274601717828) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805189939383) (lf 9076770944255903072278) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119309428007049) (lf 900819991971561526) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466523) (lf 8265060175009817395246) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1044926382142177288) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 1108013062688784420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 9076689898154307928120) (lf 2617434119)) (node (lf 11745452171) (lf 7896026197850478526480) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 1080987063388209236) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 6125057700878335901710) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154239495) (lf 3424633) (lf 1108016358136594512) (lf 3154239495)) (node (lf 91882494649641645491191824) (lf 8265042148516679974936) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966907023) (lf 127553751924758) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 972858889278717972) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 105557613084700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 1144026463994478620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1108004265991782488) (lf 1777753) (lf 1777753)) (node (lf 1007731) (lf 8781397866791225835556) (lf 1007731) (lf 1007731))) (node (node (lf 794653) (lf 963877535526600768) (lf 794653) (lf 794653)) (node (lf 4362592311) (lf 7527172400960118521908) (lf 4362592311) (lf 4362592311)) (node (lf 6510321753) (lf 7305793433487435923464) (lf 6510321753) (lf 6510321753)) (node (lf 3277079) (lf 828753596270444582) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 101160438923312) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 139648916504660) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 8855337975369133785142) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 1107960283043332104) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 3424597) (lf 9002902928456405270596) (lf 84122371432581)) (node (lf 130303739076749) (lf 1008885487811330064) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1107970729612066824) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 8707754993589701623822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361882121) (lf 819744752043212816) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568007182266614972436) (lf 810743593928343580) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396716473473078722576) (lf 91269867634726) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 111830139851395719213236274) (lf 9002749780780306956310) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 963870385950048390) (lf 139651063988252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825639449) (lf 7379562415175108132908) (lf 3825639449) (lf 3825639449)) (node (lf 123159866687640) (lf 6789068426640514777096) (lf 123159866687640) (lf 123159866687640)) (node (lf 1153061708850118846) (lf 8707691955289546227748) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1089541) (lf 3473717) (lf 1107994367903711280) (lf 1089541)) (node (lf 819750800901554310) (lf 7895891089861657165840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 7896125303430559924288) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1153003977374351372) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 140753059217476) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 963853888912588824) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925323) (lf 1107970729880502284) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 1044925283435839508) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 819744752580083736) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1008905279020367900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 135248185573424) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 828744800177422358) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893705) (lf 1008901984982138926) (lf 5972893705) (lf 5972893705)) (node (lf 499755) (lf 8264952088618760306734) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 7305649318299359805448) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 127554355331108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 140753863868464) (lf 11074183301)) (node (lf 1333096279248781348) (lf 7379472327789397770256) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 8707754992490189996044) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 3285391) (lf 127557845057616) (lf 112709673787525)) (node (lf 4362477615) (lf 7084369463003828371480) (lf 4362477615) (lf 4362477615)) (node (lf 121509793800333) (lf 127553751908372) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465157) (lf 1143997876692082712) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091751) (lf 1080969471201902620) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 140750642962500) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 9076861016248450646038) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667656) (lf 1008906378532118582) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 9371954891426951331886) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 882780298319101960) (lf 8523620447) (lf 8523620447)) (node (lf 3178765) (lf 9076897052742051069988) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 1062950674377605176) (lf 10134560903)) (node (lf 26941055131685) (lf 7379562399781945344016) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852103) (lf 9372026971011221946454) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110461640) (lf 7305649321597894688782) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956871) (lf 3187075) (lf 9003074076237361938520) (lf 9731956871)) (node (lf 7717969971) (lf 8265105198911463276568) (lf 7717969971) (lf 7717969971)) (node (lf 122059348295822) (lf 90170355744804) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722499121) (lf 1107966880113098772) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691192343) (lf 109964249595932) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 139646433132572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 135255500742774) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248985277) (lf 828752495148138532) (lf 17248985277) (lf 17248985277))) (node (node (lf 532497) (lf 1080969474624847936) (lf 532497) (lf 532497)) (node (lf 4228309039) (lf 9371846808334429126708) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490649) (lf 8707745983091911983112) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391773) (lf 1044942876830105638) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 1071957873766367280) (lf 1335429)) (node (lf 810742502000967812) (lf 1144031961552699459) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151800) (lf 8265105215404137693238) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1153040260990173192) (lf 1990891) (lf 1990891))) (node (node (lf 684626317392527492) (lf 3408215) (lf 127556502814788) (lf 684626317392527492)) (node (lf 1062952877763674252) (lf 9371909838938003128336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296258756) (lf 738675560435449868) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873101) (lf 9076861011850404134926) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288473609) (lf 900827137522073616) (lf 3288473609) (lf 3288473609)) (node (lf 134702322573477) (lf 918829986595848220) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718215763) (lf 1071947981182058534) (lf 7718215763) (lf 7718215763)) (node (lf 1108019665060905138) (lf 7305658333195195957270) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48929945346069) (lf 819749701120606252) (lf 48929945346069) (lf 48929945346069)) (node (lf 466969) (lf 7896107278036934131756) (lf 466969) (lf 466969)) (node (lf 761939) (lf 1044916486537379848) (lf 761939) (lf 761939)) (node (lf 17249067249) (lf 1153022670682914852) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 135247849717808) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 783705503086903312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 963875879145603136) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 747674507178983436) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217674763) (lf 3195235) (lf 127556637032518) (lf 42334217674763)) (node (lf 131403384971407) (lf 6420241640352802766872) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162635) (lf 85221681004558) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 878307490654584856) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 900819985864507420) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 127555698122808) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 1044943975268007958) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 819754099167117364) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 8265006131814288850990) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 9076536749378697986056) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3293443) (lf 1107975676206120996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1044942878038065208) (lf 1105927)) (node (lf 1400875) (lf 8264916043329066860560) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 9372026963314640552008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1153040261258608652) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 3408241) (lf 140751984590928) (lf 918813498284261508)) (node (lf 62125695688721) (lf 7379562404179991855128) (lf 62125695688721) (lf 62125695688721)) (node (lf 990904631520952460) (lf 738675561106538518) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 7305793440084505690132) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980732527781374738436) (lf 107214061027356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 963880277192015900) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 140750777180230) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986683961) (lf 747687701318516772) (lf 7986683961) (lf 7986683961))) (node (node (lf 1946329101) (lf 900825483422752832) (lf 1946329101) (lf 1946329101)) (node (lf 4094009373) (lf 8264961099116549947444) (lf 4094009373) (lf 4094009373)) (node (lf 1040479) (lf 127552476020744) (lf 1040479) (lf 1040479)) (node (lf 3211535) (lf 91264834207782) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 1062977067757174840) (lf 11208351879)) (node (lf 59926672416781) (lf 8265006115321614434320) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 698140414741495816) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 8707601871202370748430) (lf 7449976939) (lf 7449976939))) (node (node (lf 783705509597364358) (lf 3383707) (lf 1099008067020685420) (lf 783705509597364358)) (node (lf 12282388627) (lf 9371954879332323426328) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 891802896575283236) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792527724592) (lf 9003074038853966594068) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 100615582834835) (lf 13086916636) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 1080987063388209180) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 1108015261108060268) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753864720572) (lf 972867685371478052) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 4362313745) (lf 918844280247222307) (lf 4362313745) (lf 4362313745)) (node (lf 8523341871) (lf 9371864822732938641460) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 891787498379329544) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 9076689888258703278118) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 107757508788272) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1144037461594194016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 9372026953419035902006) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 140753058725896) (lf 1990819) (lf 1990819))) (node (node (lf 900803498022609030) (lf 3277145) (lf 140750642348100) (lf 900803498022609030)) (node (lf 26941189349415) (lf 774702701744455704) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044953874296258696) (lf 882790748511567884) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 130307900154029) (lf 675621313334919188) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 79724190736521) (lf 1080943082922598416) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 1080959575597105180) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 107762541953072) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852564533) (lf 891795194289455126) (lf 7852564533) (lf 7852564533))) (node (node (lf 48929945346057) (lf 94568939421740) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 7896125292435443646508) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007699) (lf 7305586267904576503816) (lf 1007699) (lf 1007699)) (node (lf 141304358904001) (lf 1044942876695887908) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 129757942218800) (lf 4630814725)) (node (lf 3825606695) (lf 900799095143366672) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115943859833552900) (lf 8265105220901695832128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 828739302619283468) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217805837) (lf 3178861) (lf 140750776565830) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 8264916047727113371672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 698140415546802196) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324271) (lf 828743699055116308) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 83568521404440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1008906378532012060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 891820488761327684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805995245751) (lf 127553415806998) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119309428007063) (lf 1008913530995081268) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564851) (lf 8265042160611307880494) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 7231871349203642138632) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 9076770951952484466724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 891813886658396216) (lf 4764803079)) (node (lf 7181033515) (lf 7527082309176361648144) (lf 7181033515) (lf 7181033515)) (node (lf 13490512007) (lf 8855446073854818779212) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 9076861010750892507148) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401540) (lf 3506547) (lf 135255500439632) (lf 918828891648401540)) (node (lf 62126769446957) (lf 8265006119719660945432) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097415308) (lf 882790749182656534) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773452463) (lf 891794095449096212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190661) (lf 100060054863900) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 112155823800348) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 130852286480464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862694456) (lf 747687703466000420) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1288081174635397134) (lf 105558753960000) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12685058221) (lf 7896071253637961613364) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 7231952413996934955016) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 1107976775717486630) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 140753059119160) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 7896107262643771342864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101460473106039095304) (lf 828747552714588168) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906726059) (lf 1153011674090078222) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 3506559) (lf 140753864818804) (lf 44531361898509)) (node (lf 29140480991253) (lf 864785690750451740) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 1071946881670430756) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 6789140491931134230550) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782161559) (lf 123156241842204) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 8264925065921484406828) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 630578719991365640) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 1098968476816900132) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 319523) (lf 963882476215304259) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 7527136373262611120182) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 9002902895471056437256) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 140748629082150) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 140753058971686) (lf 90119)) (node (lf 1351717) (lf 123156241842260) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9371810780636921724982) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1062924286098538504) (lf 1990885) (lf 1990885))) (node (node (lf 79791760533807327459983364) (lf 3244369) (lf 7969885260326791331908) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 8265060158517142978576) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906183) (lf 127553751810056) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722712141) (lf 140747018207246) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44533509398543) (lf 774698305241579536) (lf 44533509398543) (lf 44533509398543)) (node (lf 93089501971846011145191444) (lf 1008900880973791260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396644407632368042000) (lf 828753601303609382) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140753663541480) (lf 1044925283570057238) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 963870386017198226) (lf 131954482479132) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362543157) (lf 8264952087519248678956) (lf 4362543157) (lf 4362543157)) (node (lf 119311441666201) (lf 8707502788712033533960) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304358953199) (lf 828752496758816804) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335443) (lf 3375413) (lf 108857020432432) (lf 1335443)) (node (lf 100617059360903) (lf 6641512492847125954576) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 8855337980866691924032) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 639588118269378572) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3318163) (lf 1062977068562481220) (lf 11476770955)) (node (lf 61026049810447) (lf 900803493189877784) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679563) (lf 1062934733606715404) (lf 1679563) (lf 1679563)) (node (lf 16175177901) (lf 7305649324896429572116) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731948680) (lf 783715955561054232) (lf 9731948680) (lf 9731948680)) (node (lf 6936804533563976614036) (lf 918833285130780700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 129752774836272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 140747555078166) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 819750800632234030) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532881048) (lf 8855446056262632734764) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 738665108900970504) (lf 1810587) (lf 1810587)) (node (lf 141303419248833) (lf 9076689887159191650340) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 1108015258624950320) (lf 10000375941)) (node (lf 3825508361) (lf 1080943082922541072) (lf 3825508361) (lf 3825508361)) (node (lf 8412634141899923931268) (lf 8265060189303468556360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 1044942875085275148) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 3211631) (lf 140753059233862) (lf 95117487743115)) (node (lf 35737416622125) (lf 7084360455804573614104) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 882790749048438804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 1071938082557001748) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 105558753935388) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1071964473856475204) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280365782) (lf 1153040261929697302) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 828746454143238280) (lf 100066497560630) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 1008901980485746734) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 9076545756577952743432) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 140753058955300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 1153030368606601272) (lf 4764917767)) (node (lf 15772016811) (lf 8264961079325340647440) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 1144037459110920276) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 738668407435853838) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 1062977069904658520) (lf 9961448974183116652550)) (node (lf 1466419) (lf 8265060162915189489688) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 1107970730551590934) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 127553281589268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966046916740) (lf 107215269134364) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 117653516222492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 140751984877656) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 9002758795676143108132) (lf 1007723) (lf 1007723))) (node (node (lf 204817) (lf 1008911880586788928) (lf 204817) (lf 204817)) (node (lf 4362592303) (lf 7896107282434980642868) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 882780299124572168) (lf 6510321745) (lf 6510321745)) (node (lf 3408153) (lf 7969822193439333613606) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 972878680487821360) (lf 1106053)) (node (lf 125906229502117) (lf 139646433132611) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 918834385179476022) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 140746615816200) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499205) (lf 3490133) (lf 9076689904751377694788) (lf 110510650499205)) (node (lf 846771849111306380) (lf 1080943082922999824) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 140747891343368) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930162339885) (lf 127552878936078) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3288473613) (lf 864780748316999696) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593222676) (lf 819750793317302300) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461164236816) (lf 972868789379727398) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577896691) (lf 9076536757075279380502) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 783720904101576748) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 7527136367765052981292) (lf 4362543129) (lf 4362543129)) (node (lf 119311374549144) (lf 7231790284410349322248) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061708849987774) (lf 8781478931584518651940) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 872488965) (lf 3506485) (lf 140750776483888) (lf 872488965)) (node (lf 1035927981531652258) (lf 8264825971336519286800) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 738667307924226060) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3473761) (lf 9076861041537218084932) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1008889885857382424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 140747891376140) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 8707601874500905631764) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3422740499) (lf 819738699561877528) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 1080962874132037660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 17181138992) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 1044942875756363798) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 1008913530592428078) (lf 5973155865) (lf 5973155865)) (node (lf 516147) (lf 7379517380278345973806) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 738665111048454152) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 1062939679261327396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 140753998102576) (lf 13221666949)) (node (lf 1333096278577676296) (lf 7527046280379342618640) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 12027736550504451858498) (lf 8855401035659521736776) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 972854491232206860) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 3309935) (lf 1062968266563715152) (lf 112711552868493)) (node (lf 3288719377) (lf 7896026202248525037592) (lf 3288719377) (lf 3288719377)) (node (lf 130305886822541) (lf 1062934734143586324) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 828743700665794580) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190509573) (lf 94568939094044) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091735) (lf 1144019866924613660) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 140750642700356) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050110474928310) (lf 1153051257046138902) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 972878684850651272) (lf 1008913531129298998) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 7084369478396991160372) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 891787497708060680) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 1153056755543883812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 1107986671322398776) (lf 11208302727)) (node (lf 59926403964965) (lf 7527136352371890192400) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 9372026976508780085344) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 738668409583337486) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745239183) (lf 3219847) (lf 9076861052532334362712) (lf 11745239183)) (node (lf 12282405043) (lf 8855401009271242670104) (lf 12282405043) (lf 12282405043)) (node (lf 130855441318030) (lf 90168208261156) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657386792662171696) (lf 140747421122580) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5838675991) (lf 112155286855708) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 1008923970718318620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 17181769883) (lf 6510288983) (lf 6510288983)) (node (lf 17248919741) (lf 882795691481890852) (lf 17248919741) (lf 17248919741))) (node (node (lf 794641) (lf 1144019869408149568) (lf 794641) (lf 794641)) (node (lf 516151) (lf 918833285667848244) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 9002893888271801679880) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440925) (lf 9076680881059448520742) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 1107986671322202160) (lf 1597573)) (node (lf 1026919682631049378) (lf 1080987063388209187) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 140750441922748) (lf 8855401025763917086774) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 1062977064535949320) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 1062957271447371844) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 8855446040869469945872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972888033719779464) (lf 747682759690207244) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873069) (lf 6051207677487115059220) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435957257) (lf 918841536031588368) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573461) (lf 95663149137948) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1098969578946330662) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 747680006884605974) (lf 2007157) (lf 2007157))) (node (node (lf 1677910025) (lf 864785697394393132) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719541) (lf 8265042159511796252716) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 8707529810309797806088) (lf 761931) (lf 761931)) (node (lf 17249067233) (lf 7305793448880598712356) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 17180524592) (lf 1409392645)) (node (lf 3288653861) (lf 810727101253779472) (lf 3288653861) (lf 3288653861)) (node (lf 97926090784102505085681668) (lf 1008911876090396736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 6789149493632830849036) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740957921293) (lf 3309923) (lf 1062958370958999622) (lf 24740957921293)) (node (lf 131404458746023) (lf 7084324427007554584600) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 828747553117241358) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856929839) (lf 747678907372978196) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013723795) (lf 918817891968114712) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 918834384642424860) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1062950677531951160) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 8707754997987748134934) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119307280507029) (lf 864790095440904244) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548467) (lf 8855301942174068244526) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1153011673687425032) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 140748494864420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 8707746009480191049784) (lf 1006706695)) (node (lf 3154485291) (lf 8855211853688846254096) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 963882476215369804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1062977064804384780) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 129757942218832) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 7527136356769936703512) (lf 4362477613) (lf 4362477613)) (node (lf 1062962225558880396) (lf 747682760361295894) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773485231) (lf 882786896194338836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 98966985670684) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 1008916274136809500) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 140750776918086) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852466233) (lf 6789149506826970382372) (lf 7852466233) (lf 7852466233))) (node (node (lf 10478164998020038557708) (lf 900827140743299136) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953559221) (lf 7379562419573154644020) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 1062924286098276360) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 972868784883105830) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3490121) (lf 1071984267011932216) (lf 13355835527)) (node (lf 59927477723173) (lf 8855301925681393827856) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166948361) (lf 738675560167014408) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261412394) (lf 8781388847497343172622) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187857) (lf 3408255) (lf 1108015266275442796) (lf 1187857)) (node (lf 16308953267) (lf 783720896249823260) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 90170356006948) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 9076861015148939018260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879251) (lf 117653516083228) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 1144037459110920220) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288981) (lf 1108016360619688046) (lf 6510288981) (lf 6510288981)) (node (lf 140753327849660) (lf 127554355068964) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 6510092317) (lf 918844288233209928) (lf 6510092317) (lf 6510092317)) (node (lf 1040447) (lf 8855446060660679245876) (lf 1040447) (lf 1040447)) (node (lf 140752589668572) (lf 7969885227341442498568) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359007) (lf 1153030367398641702) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 127556502716464) (lf 1597575)) (node (lf 1368103) (lf 1144037459110920259) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 7527172407557188288576) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 9076861008551869251592) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609028) (lf 3359067) (lf 1044953873959813188) (lf 900803498022609028)) (node (lf 26941189316623) (lf 783709901133414424) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874296242312) (lf 891797947766325260) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177957) (lf 8707538824106122330132) (lf 16175177957) (lf 16175177957))) (node (node (lf 79724123619464) (lf 89620398440472) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025317) (lf 1144009971319816220) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 108862053597232) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 82468741185558) (lf 7852433461) (lf 7852433461))) (node (node (lf 48932092846103) (lf 1008900885470511148) (lf 48932092846103) (lf 48932092846103)) (node (lf 105565532897460) (lf 8265060173910305767468) (lf 105565532897460) (lf 105565532897460)) (node (lf 12765696389844770111562) (lf 675614716265152520) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304358772929) (lf 891802891542118436) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 130857453862960) (lf 9463472261)) (node (lf 3288653833) (lf 918813493921284112) (lf 3288653833) (lf 3288653833)) (node (lf 125907840344261) (lf 8855401031261475225664) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 1044936278015410188) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 3195245) (lf 1044953874094030918) (lf 81000833945388945089052676)) (node (lf 1071952929991475342) (lf 8855211858086892765208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 738675560972320788) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 882786895388868628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 107212584943640) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1080963973643681820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 107762542051396) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 1062931982679932950) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101715094446217) (lf 1080962877555081268) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 8855337970971087274030) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 7305658325498614562824) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 1062977066414997540) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1044943977549709368) (lf 1543626759)) (node (lf 11745468587) (lf 810727103401459728) (lf 11745468587) (lf 11745468587)) (node (lf 15503909063) (lf 9371954907919625748556) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1153051256375050252) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3252619) (lf 17181769808) (lf 1171471)) (node (lf 62125695672337) (lf 8855301930079440338968) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040681671) (lf 891797948437413910) (lf 16040681671) (lf 16040681671)) (node (lf 16040911023) (lf 1044943975133790228) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 107214597963804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322663) (lf 963882476215304220) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 134150821412944) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 206716105588792) (lf 7969741127546529169444) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 237593) (lf 107215269298240) (lf 237593) (lf 237593)) (node (lf 1548469) (lf 8265006135112823734324) (lf 1548469) (lf 1548469)) (node (lf 17114587351) (lf 7305739390291907379208) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 140748628820006) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 9003074058645175894072) (lf 7305658333200028598407)) (node (lf 90673421184014633310388236) (lf 8265042144118633463824) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12101460473106039078920) (lf 882790748243132424) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040943819) (lf 78070694674446) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 3539327) (lf 140753999036534) (lf 26939175854089)) (node (lf 64324987412517) (lf 900814488306286620) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418129) (lf 140748495478820) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837160) (lf 7231862349700968775702) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782145171) (lf 123151745310748) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655833) (lf 7379508371979579588652) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 1044912088490803208) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902529086) (lf 1107975676205858852) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351843) (lf 1008918479804039244) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 864791189650931766) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 9076689871766028861448) (lf 843811) (lf 843811)) (node (lf 3309861) (lf 1044953871946547238) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286731) (lf 3260711) (lf 9076861025044543668262) (lf 286731)) (node (lf 3557138469) (lf 123151745450051) (lf 3557138469) (lf 3557138469)) (node (lf 4362575929) (lf 900819986669961270) (lf 4362575929) (lf 4362575929)) (node (lf 1876163) (lf 1071931485487497224) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3375445) (lf 1044943978355015748) (lf 84122371432583)) (node (lf 130303739125901) (lf 9371864802941729341456) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502125705) (lf 1062934733338279944) (lf 119310502125705) (lf 119310502125705)) (node (lf 59930564993069) (lf 1044936278149627918) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1140957193) (lf 783715955024183312) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 1080958476085461020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716465226405969936) (lf 882796796832153638) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140753663525096) (lf 8707601875600417259542) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7896026202252887867526) (lf 139648916504604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 7379517379178834346028) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 1152999579059339272) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358953151) (lf 7969822192339821985828) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597587) (lf 3391797) (lf 127556636950576) (lf 1597587)) (node (lf 127005875364007) (lf 7084234350616960499728) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 9371846814931498893376) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 6051207673089068548108) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3375457) (lf 1071984267817238596) (lf 13624254603)) (node (lf 61026049777679) (lf 918817891967795224) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 1071941932861472780) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 738671708118220820) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731932296) (lf 810737553325326360) (lf 9731932296) (lf 9731932296)) (node (lf 9002857885867424759972) (lf 98961684070428) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 134150821412912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800691) (lf 7231952421693516349462) (lf 8523800691) (lf 8523800691))) (node (node (lf 48929945329673) (lf 864786796906020910) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 9371954890327439704108) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 6789140484234552836104) (lf 1827027) (lf 1827027)) (node (lf 1157564758318907584) (lf 1153030367264423972) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 1108016358136594480) (lf 11074117765)) (node (lf 3825606665) (lf 1143993478645252112) (lf 3825606665) (lf 3825606665)) (node (lf 1026930679425286276) (lf 1008916274136907848) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1153029266142167052) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787531) (lf 3244399) (lf 9003074066341757288518) (lf 112709673787531)) (node (lf 26941189365777) (lf 7896017195049270280216) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886871693) (lf 891797948303196180) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 1098959680723877908) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190542357) (lf 1080947480969371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 963875879145439260) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881991) (lf 1098986071620747332) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280365750) (lf 1062977065475473430) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 972861642219094152) (lf 963870386754863158) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855787295240175770) (lf 1080959575597416494) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810637) (lf 1153012773199069192) (lf 1810637) (lf 1810637)) (node (lf 3227913) (lf 9076861023945032040484) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 972878680488017976) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 8855256889685120040976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 8855446079352376918102) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110461640) (lf 6789140487533087719438) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3506553) (lf 1108013066178445400) (lf 9731956875)) (node (lf 3691421747) (lf 963853888913047576) (lf 3691421747) (lf 3691421747)) (node (lf 16040845455) (lf 140747555692566) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946225) (lf 1071938082557263892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 98966248267908) (lf 109962102112284) (lf 98966248267908) (lf 98966248267908)) (node (lf 9076653869361651925142) (lf 123151745450012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 129757942603884) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248985325) (lf 9076545771971115532324) (lf 17248985325) (lf 17248985325))) (node (node (lf 532505) (lf 1008911876090257472) (lf 532505) (lf 532505)) (node (lf 532543) (lf 8265042163909842763828) (lf 532543) (lf 532543)) (node (lf 6510288977) (lf 7969876220142187741192) (lf 6510288977) (lf 6510288977)) (node (lf 3490073) (lf 1044936279760240678) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 127555697311792) (lf 1138821)) (node (lf 125905692565637) (lf 1008923977362178134) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115624304824) (lf 8265060179407863906358) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 1044953869933281288) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3539285) (lf 1153030369411907652) (lf 110511187370117)) (node (lf 1062952877763674276) (lf 8265105194513416765456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 698139315498287116) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 1062927584633421838) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435957261) (lf 878307490117713936) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 864786790262095900) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 127554490163238) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1153011674626949142) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910037) (lf 878297596391964716) (lf 1677910037) (lf 1677910037)) (node (lf 532537) (lf 8265006130714777223212) (lf 532537) (lf 532537)) (node (lf 1008925627905540248) (lf 7305577260705321746440) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153061708313116862) (lf 9002839860469435924516) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 118753162035248) (lf 1409359877)) (node (lf 1035923583015338118) (lf 8855121781696298680336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042086981) (lf 8855355995265201438784) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 738667310071709708) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 3490145) (lf 1153056757691367492) (lf 24740957888523)) (node (lf 96218744414351) (lf 1080947480969052184) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 738675560569667598) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 9002749779680795328532) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 864780748853870616) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1144013269854748700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 882806692436803640) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 1153029266813255702) (lf 8523800631) (lf 8523800631))) (node (node (lf 84628054252196339615170568) (lf 1080959579020197934) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 417835) (lf 8264961095818015064110) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 7969732104954111623176) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 1071946878650286116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 7305793459875714990136) (lf 13221798021)) (node (lf 1333096279248781320) (lf 774698306382430224) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 12027664485213765386246) (lf 8855446071655795523656) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 127552744718348) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3342703) (lf 1098997064119550032) (lf 112711552835717)) (node (lf 7583703087) (lf 8264961083723387158552) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629901) (lf 1071941933398343700) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735727) (lf 1044936278552281108) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 95668450738204) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 918844280247222300) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 108862053679174) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913369) (lf 1153052356557783062) (lf 7986913369) (lf 7986913369))) (node (node (lf 1269907) (lf 1144014371850010678) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 7379517383576880857140) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 74772159791112) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 828753594659766310) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 140749837041720) (lf 13355786375)) (node (lf 26941055082509) (lf 864770298930003984) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 698134917183275016) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582792) (lf 7969732108252646506510) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11745222795) (lf 3416479) (lf 1153056759033544792) (lf 11745222795)) (node (lf 12148170899) (lf 9371909843336049639448) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528078) (lf 828752501791981604) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312605488510795824) (lf 1062977065341255700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5838921751) (lf 112163272884252) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 1080981565829988380) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 17181769851) (lf 5973401673) (lf 5973401673)) (node (lf 140753864851676) (lf 891802890870849572) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 794689) (lf 1144019866924638272) (lf 794689) (lf 794689)) (node (lf 8523341879) (lf 7896125296833490157620) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942040) (lf 9076680864566774104072) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473693) (lf 891803991053746214) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 140749836845104) (lf 1138823)) (node (lf 1026915284114751620) (lf 1080987066810892384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140750441922744) (lf 8855446061760190873654) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 1071984263790706696) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3490135) (lf 1098986069003206724) (lf 900799099506311300)) (node (lf 1062952877763625100) (lf 9371954874934276915216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044945627757707400) (lf 85221546786828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726093) (lf 675621311187435540) (lf 15906726093) (lf 15906726093))) (node (node (lf 44533509398537) (lf 1008895936393117712) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916265447589) (lf 963865983540641820) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 140748629434406) (lf 14430134419) (lf 14430134419)) (node (lf 7852679253) (lf 9076545764274534137878) (lf 7852679253) (lf 7852679253))) (node (node (lf 3825410071) (lf 918828892922937388) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 8855337969871575646252) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007711) (lf 6124994647185017716744) (lf 1007711) (lf 1007711)) (node (lf 17249067201) (lf 882795692287361060) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 127557845057584) (lf 4630618117)) (node (lf 3825524773) (lf 819734300642738192) (lf 3825524773) (lf 3825524773)) (node (lf 97926681079912863791333380) (lf 1080969471202066496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 76971183046668) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3342691) (lf 1098987168514834502) (lf 42333143965709)) (node (lf 131403384938639) (lf 7527046284777389129752) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 127553751859214) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856897071) (lf 1044926382947483668) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 918841536568459288) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 100061195714588) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1071957876786708536) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421719) (lf 1153030366324899862) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101715094462601) (lf 1008905283517022260) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 9371810776238875213870) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 747672308155727880) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 1044953871812329508) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 9076680890955053170744) (lf 1543577607)) (node (lf 3020251147) (lf 8264925050528321617936) (lf 3020251147) (lf 3020251147)) (node (lf 14430052551) (lf 1008918473160163404) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 1108013061078171660) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401546) (lf 3482023) (lf 130857453862992) (lf 918828891648401546)) (node (lf 3288702993) (lf 864774696976515096) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472097464460) (lf 85222217875478) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 1044942875622146068) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371656237060) (lf 98960543219740) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 100617327796375) (lf 1080973869248479260) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 15570526288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716105818200) (lf 7231871364596804927524) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 188431) (lf 918841539252813888) (lf 188431) (lf 188431)) (node (lf 12953559213) (lf 7527136372163099492404) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 1071931485487235080) (lf 1843423) (lf 1843423)) (node (lf 3326223) (lf 127554489286694) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208417415) (lf 3539273) (lf 1099005864776204344) (lf 11208417415)) (node (lf 59926403915789) (lf 9371810759746200797200) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852041) (lf 747682759421771784) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 9002749776382260445198) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3441023) (lf 140753327947884) (lf 9346855575561)) (node (lf 16308920467) (lf 810742494416699420) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 127554355945508) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 6125057705276382412822) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615582834823) (lf 117660831105052) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 1144046255204073500) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 5239505895649074839560) (lf 5973385289) (lf 5973385289)) (node (lf 134156258083004) (lf 1062939679261065252) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 6510092313) (lf 1008916280780783688) (lf 6510092313) (lf 6510092313)) (node (lf 12953575607) (lf 9371954894725486215220) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668568) (lf 1044943974328483848) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440927) (lf 972868784883367974) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3440943) (lf 1071964470836232240) (lf 1204363)) (node (lf 3691372583) (lf 1144037463741677664) (lf 3691372583) (lf 3691372583)) (node (lf 614467) (lf 900825484228100160) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1153051256106614792) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3391835) (lf 8707836088069808390212) (lf 1138699)) (node (lf 61026184060967) (lf 810731499300290584) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 85221547048972) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 1153003977911222292) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 79724123619464) (lf 83567380234264) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025301) (lf 819754091852234780) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 10402529328) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662517) (lf 972859988790083606) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677893641) (lf 1008913530458210348) (lf 1677893641) (lf 1677893641)) (node (lf 864792845495992472) (lf 8855355984270085161004) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 1044917586049024008) (lf 1827037) (lf 1827037)) (node (lf 17248952545) (lf 7969885242734605287460) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 134155988795440) (lf 10000343173)) (node (lf 3825524745) (lf 79170474573840) (lf 3825524745) (lf 3825524745)) (node (lf 112713432342661) (lf 9371909865326282195008) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 8707691942095406694412) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 1153040265150922822) (lf 81000834017446539126980612)) (node (lf 1071961176664260750) (lf 7084333434206809341976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827885064449117683724) (lf 747682760227078164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503521126143666995246) (lf 81369229557780) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004465171) (lf 963853888912908312) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 1144014369366392860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 972885282054144068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 1107967979624726550) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119307280490633) (lf 1144013272338382900) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564827) (lf 9371846805035894243374) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 747672310303211528) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1071984265669754916) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 8707755016679445807160) (lf 2617368583)) (node (lf 11611234443) (lf 8264952072126085890064) (lf 11611234443) (lf 11611234443)) (node (lf 14430036103) (lf 1008923970718318676) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 6051198666989325418510) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154255887) (lf 3375481) (lf 1108015258624950352) (lf 3154255887)) (node (lf 7583834161) (lf 9371810764144247308312) (lf 7583834161) (lf 7583834161)) (node (lf 13624729743) (lf 85222218137622) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 8707754996888236507156) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 105557411520540) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802505322647) (lf 1008918473160097820) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 17181139024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206715971371064) (lf 1044926384021225508) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 237585) (lf 963875884313002048) (lf 237585) (lf 237585)) (node (lf 1548461) (lf 8855301945472603127860) (lf 1548461) (lf 1548461)) (node (lf 2089183) (lf 828737103596027912) (lf 2089183) (lf 2089183)) (node (lf 3211543) (lf 7231952430489609371686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3490125) (lf 9076861034940148318264) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 8855337954478412857360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125765) (lf 891797947497889800) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 127552878673934) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 89619861569552) (lf 9076870070726705397868) (lf 44531361898505)) (node (lf 64325255864357) (lf 918828887084204060) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192777) (lf 140748495216676) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837160) (lf 7305649325995941199894) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782145159) (lf 123158389325852) (lf 118209782145159) (lf 118209782145159)) (node (lf 466999) (lf 7527082324569524437036) (lf 466999) (lf 466999)) (node (lf 103971162662587912732344344) (lf 639585917098639368) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902398014) (lf 140748494602276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 1144026463994478659) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 7896071254737473241142) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1153030365385375752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 1062977066549215270) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p32986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e43291e0a4db016c20e81ff0caa45e41188f0106620d4c7d992430a72218c43488eb11961f0c3f1926d1f52066c001c085000605c2936c05b24da06540425291803e0362947c2471ee14a363168668a5173ebc2728e6ca50718b494152898ea63eca943c3530461459e29885351e0206cc8b352858df619a2941c66925031bec7da527f9f661d3c91e8fb0a4fb18c433646c18dc61de43668faf0ce60a7c360474d883600cc21c924d0a3e1d347d8831f1d4d49ee0768124a4f309941e3527789ca04928e7d1cf10b149d6019924c8e9b00cc9268fb10c5e1d32934c5ff0df249a2939c65522f149c60ff8230a4df19540ff8361046149b601580331f2e108c318848b088d49ae37c8fb4a4d319cc7d75267883a19242998452a4cb3c04931c1d71cd949860e1809ca4bf4514432525d908e21b292dc31f02c549660348e6d00d6495e0eb8f00a4ab16a426852538cae1e148fc92518c261b822a4c5490a8a16ca927c3551f65493620d86270a3a10e28e2c7551f61157e2128483238915762ae85a70abd492e0768e6ca4931c3431d861ca48b490c9228170a48f039c09151178846445a922d23310d1490e324853908a549060dc923f80d602621b5c65d00de11821b4c36907760daa06ac03d0236035291ec62f0cd91f5646e87d4a477186430692398a9a118291bc011001a060291ac00d030548ce46587e2865f124404e432b865e0ed419552318bb6115c2ab514380f6450a917c5d70be948b62ef86cd0f11454e2009152a457167c0c4c3ff0f1906160c48019030948a60fe80470425489e1c9838f1589489625284eaa44717143cf85f4a4430954156521f8c7e086a90ec13b0051486e33b86e0a433028c068521787fa0d8a90ac61b0051484e0978182a4231804907c6030dc1444e1568761222548360d681a31d99482e2ba8aa8862b0c540ae5209825e058a903c0a301e548162ed85b281ab028c06a474d8e1a1c8a3a4c7490c1a1d3278fc5691e3d480e2e19194a4030fe426051ff8b3e168c27451f58846170c22445f983da47d22fbc5f90b3e17da422c8fd0762215442251fd867e47ee47b883591ca20d2568c7330e5a2b428fcc6570f0a1d1a8fbc4230c7611228fac1e503be2ab28f9c1ed03ca07ac56d51f186aa15628f7c1eb03ca077c55151ed8146034a8f5c1d101a547a6100825f0051479e51181e3145947961fc840ea3c703ac09247ab8f56218c22851e18c9a114620e84508883108c22051df85da0f1a8c2c1b923094776026815ea3b707fc32d861c8f6b20243da886b08a9476609b85450a35475e2478666a3ab175c27551d38cb601b411751d1813202740348122a32701a48c947fb8ff6473e47687c4a39b46cc44051cb90c623ac3e148f191e223cc44351c984ba0ae2445c8e51115471e211848d238b010c22351c394ea47060f08a44a37f187438785b2a37b013422351bb96e6077c54a51b98c9e19a2471c3e508151eee3dd88e2a36f0b3c10f8fd6a36b106c21b444d883a11328d9c8eb10c546c60ee8b18a35f078c0f48a9ca35b16942d884d2a3572d040f38aa4a35301ac04a51a7820e04540898e369d33067c0ca81a91d3146960f08a26a34701a403784eaa34333dc11a8d0ea33f01cc8cc519da33a31cc0c78c70a33b067c0ca8cbaa337193c333519980f613aa8cbc1a30a3e2ba28cac5d70be1464e12e80a901e5036e097815e81af035c00780daa32317743a0878ca31f0fec2ec879d0f1a195c1ec85c50eea19dc0b3518d8bb24632260c25d057d12fe25f8595098115ce2db85730bd146363ce918b87f61e3a8c4d1410fed461e2e3877482cf1dcc3ba870d0c6a18720b0c1610022059a20cc1fd008218f418e8218882f10641d98416813b0274006809aa30b01ac04d5183809a110a3d7c00b0f5e1eb28c0d10d114d45fe81b900f0ea641028bec4010f2145ee3188440a2f307fc1a88230a2ef0ffc3c551758a9611828b9c1ff0caa08ba8b8c62f0cd145be38683550e950bd617a83c6a2db0bb41b2516ba0d2432c3a990daa2d3007c0c15167825e061a8b2c42303fa013c01448c391d6230a8b1c63f009e11128b0c8a510bd457e47687faa2bb1c343a547ff82620f1a3dcc7b90ffd02ae0e880aa9137232c44d515b8b86456625284d2a2af197c118423383fe08ca8aac12f0301454e2ef86df0f1d45460ff86610465453e42d914d91ba1f3a8a5c3d90829452642e914791961f6a417c5c309a51f063e0882ea28b23b442c51438cc208c2448c8f31121205e4778816912f22c444b51418f76225289fc897116220e23fec85f114a1ff289ec5c709b144ee41488e50fd944e61038f74a26f2354377513591e223cc412513384ba0aea898c6510ccd19c630087468cdf19bc300867091ab23c447988d08f7b1ef446a512f87ae103a896c39b221544ae1008203078d44a612e8292a24f0f7c35787768fd723bc3f5482791de209a892c427085216ca891c5690a2214a2890c5110a7d447e187911aa23b0bb488dc25d07b60f1a88cc2e7067d445e31d8446900323ac40048538f82214a889d1130f014456156911391f2208646b8820903b23cc40e5111825e00a23fac8f30fe9443e47d87f991621fe2886c8f311e1442e1ea840ea2130f6c14747f191e223cc42447bf8f7e1fc2883c681078a16ca882c4ab09d1) (ReplayFast.packedGroup 6 0x49cc7ad866f1ee2026401e8e2f007e3a9c0218f9700561934033841d03a60d64229886510d623b445287cd1012055c198923682af193403381fb04460a7c1618faf2566030a0a9c153092206647d44153831a026401f818f1d4d00d67d580031b5a001c7ce80350922123c7d48f9702ae02c40db8093007e3a9c28f8a28825b14c4299924f030d02c67d480031b5a3e7420e8f0100ca14d409681fb0c9a114c43288ed10b21eb43ec8863012600ac01f803d1d4e38bc095851f0016054c058843490c714d420e806508a6218c475889910ca23b43ec81bd1d4e04ac01c851f252a054a096cf9d1f523c0429a80651f56000c6d6841d1eb604b40ff8655046206f419883531d4e3ecc095924482af3eac0018dad1f3a001c01a848f1f2e12447d48091122245547b892731eb619340338e2f006e10747da83a105f2055c18f91671f62114c92f924c82af19340338e2f006e1074753851f03a6055c3ed88cb10d2114c29881849f6b019c1aa925d1f660a7c9338faf10ca23b442c924d1f623ed4934c62f24af1be48dc51559f56000c6d68f9d000e00d42478f97122238bc01b808d012212447d4841d1e02019429a812d0c9a114c432886911da232c42c87d90fc649347d8830b1d4e0c7c1d08331158f05c40948162861700dc095851f03a6054a096cf9d1f523c0429a80651f56000c1b7841d1eb607fc32a823106620d4c7d9855d248621a4126874f1196203c7d887e311ae05c4415812d02560c2c753831f158d24467ce8007006a02442478f9709223ea408d8f711cda01844888f5b0c9a0a740eb8f0124ae49741d082f924d24554753526980c2107401c851f249a3ec4934845310ca218c47688eb0fb222640ab929583c615fa934c5310a663ecc328915ca4bb19340fd833106aa088c7d9880b24ba499a92bce6d00c24a52488ce6d0caa45e492b4035806a025c04d8043007e070c7cb8ea71f52147c53c4035806a3c040db8099007e00f495a403592223d6c326806724d238bc01a8099007e4ad67538e2f03a62a9201ac41d038606f40458fa91d4e14d4095803503a6114c43288ed0fb2054c290851f1f623e5c31792af8846111a934c11b24c52446337841d03fe19548bc82310cda48f4780833106a6187c3168fb100ca3ecc7d687090c9214e4921886510d223b446588b30fc605c400492691f69001e7c2800712224aba959c4bd0dea3eb2957c18d013200fc0d08ea6922312440d68fa886b314c42c640079f0a001c30f83590922123c7d48f970c463eb43a98fb51f661bec94443598cda195417140079f0a001c780835912224ac2956c62f25131944334491189223ea4411c1ff0caa4a2411846c78b5a16a42ab4359a56207fc32a82310cda0d843178fb306431d447d84007800e0b8e7ad92af1f09001e7ce8065255a38bc7c2841d03fe195493e8231045e3e5c19882e309223ea429a80071d4e00fc19080931f520ff432a8f7108123e5c71783890eaa3ec47da862f0ed219a437d8fad09b612f4536912d14b50c867ce841d24fa3e5c198806509223ea429a80071d4e00fc71780370122498c20e833100ca14d40038ea719ea0abc15b8faf0c8e2444229835910ca21a447688cb10b21f8c92681711f6204a41908162886f19a430e82650d8e0afa171d27d1f2e00dc32a81ff045e0a6420e866f0cda1b8c3168fad097a10dc42f88a510463dc4139840905c54ab67c292ad25633d6c957c23b1ee14a4e42c88ed00ce4a4a956cf8503fe195411892ad09223ea49578f0125130d8494452af9f3a4ab42488fa90caa07fc11782991f0a233629a8065083a1d547d88fb50c5e19a437186fb0df23eb47d786470ce6233422952ad8caa07fc118803d1f0a025c336811b0c5e39b47d881d71e020d84955c7511f6549ae9358faea4fb19543eec48f24f9001e01c851f025610e40b8885711d61f72001c00700054aa61aa8186a54f16b42ab52998846012494c52a58a9e0d540c252a3863e0e92950c4a509dd4a7e339868ea53b04ac0b8491192223eca91cc653084a121491c529b8c1e18440145299899a1112947c5231f6145d62128651090a45d2089c64708a1001e0898f7080073eac003800325314a0e3b38fb4a5031e9c3ebc5c52329000e30f81ff0caa08c4334866d06621f5c7d9928f1f0a45e478080031f2e188c936d2811f59000e24584811f52000c7ce47d78caa1f5a1aec05b24cd0d661ac835d078d24463a98f84800f001c7d54003833619240014007800e4a0c32a92988e9b23b445985fe800f4a6493680070e9a3ecc9258f971f52194c7d681ff04624a241988f8522f23c0429b89108e9b492c7cb80331f524a6c7ad8059047e3e143a6885911da1f140d58084a537194c3ebc1ff0fae08c2925c653090249f2488c19b00ae106c01980850f8a1f0c47688eb10b21f749268437087205c47d884bd0a3e04a47178ea7008a0c7c0b247d786a61f5a467d1cf01091f5e9478f84800f49b432984251f5a1214230866d0cde48f42a6854b0c1218c47d88f011f663e5c38480570836001c1179298800f1b8c14c86d11f5e19cc32286bf118a233c476884711661f5c2ff80071222039492548cd90d61afc45288cca4db3e749478f8524da4a667ad9297847a3dc2001c05b083a14d4229886310d223ac46587c30fc6000a94ac85911da)) (q (ReplayFast.packedGroup 6 0x7fc1b09142889f14ec0b8c59d112a2394450409b86a2450a041c65f250d002636f917c800f04ac0c9817080073eac00386530006118c91e8fb108f63ea40048f01049a020a004cf710006118c0038fab08f63ea4329923d1f62020c0018463013613c46d6800700de3eac2aa8ea708f63ea40c9812b0012018c329866d0c5a3eb4302924b1f2e109423085310cde113c0b883310e8e1b343608703118a1e6c476839d0fb20be4431444f800e3eac329800308c610942788dad00de11842a8809b0aaa3a9c095800900c605a49258f97007219b43168fad08361824302866f03f633d43ef87e311da232c42c87ad1192113c00586c1097a027c3a38e2f069200f490e447b8006118c04d84f11b5a001c0378fab0aaa3a9c9258f9708360dbc329844b0ac6070c23d809910ea00f44588e2f1022217c1284555837a4912278d2970011138e3a586050cd9111e03c923886b3138c2d9424d884a01e42aa84608013001c7d586530006118c7ad807b013607fc1188353089600241b7824d1026215443b927f08f5020e3a78fb28013000c041800700f63eac329809b22f23c0402b8463247a3ec40ff823106a63ecc3848331045e0a6421284610a62492c337866d1f2e1b8c368861f0c5a106c7d78fad0c8a19cc35f88c5118e23b446e88b30fc2002204dc09b1f523e141ac91c481373eac003809b00de111a058c4632479026e058809a86b3001c00184631f56194c91e40b1800e000c2318fab0ca601ec7c2866d0c5e3ec41ac8fab0006118c00386530161111e7c286530006118c8ba8910801317fc0048170800f001c0298f9d083a3eac2238dad00d601b40348f011eb639b40fd864d0f6a193c3288faf1f660a9c29c833909e11ed67b884471b5a3eac0018f9d08c619b43168fad0cde001c0348e6d00da3d6c0358f0100a649ac14e864d03f610743da88c711ba219c402845502de088a3dac6730dce1afa223c00700063e742348f971f56118c318801d001a111a278c7b5044513b625285b2864313b42d484f0800f3e7420e800308c63eac00388031f5211bc23383211b5a3e5c7ad80430fba019c32680990ca206340db81bd1f663c04753853302560ce40b887e3119621a422a47d191d61f42401c41d0006118c7d58f711f6a070c337924f01321b8c7538011008600f47cb8e2f10be190c32a864f0ca23d6c7d78fb303f60a7c40380671e02496c111880311da22f4936925d84e6188c25e929ea4b70cc40c0480783f6019409583390a72088c40388cb0fc6063c0b8485f8006118c7d5866f0dc619b430f862d1f5a09cc25e844f10be229445f868f0ce649aa7dacf711f5636b47da8655047a3d6a7dacfb51b5949660dd92a4800f001c7ce524f837e491601f8098a2cf108c02484469f6b3eac00184691f2e18c48aa444f8c623e5c30f844f007210ea171c7990bb217d2003c2e30642001c7d4432180063eac23784671b5a49f47cb40079f0a3eac190800724c90c867da8fb322ce18bc19051679f561954001915588c619b241ec8f3107a0ec27dad26f1f5524467d9923d0641001e7b88fab0caa07fc7c2800308c6001c336822f247a18b41578fb11f5a3ed401f803d12213ed67d5862d1f5a3ec47b88f850006118c04b8099023606fc488ce2f05223a9c1958273089e0c045c040079f0a091c6d640038006496400348cd87f61e6c20a48638256064c28f803902a9001e00380029047182c33447cf8e1a1d12003c0071eb64a5c6d6444f8c6218bc9478f96800f01dc0038f00861718b433b86f50d61055e180852302a9054e2fd8450825b1074227409b9eb63e1411f8dac800f01cc93140039f56000c6d6800701ea026c329848910c648f404e80971f6206340db81c3037a010c01e8f011f523a9c7cb8e2f02a6452418540b1a47a055a04ac1bf007e025204dc00701ea000c6d68fab1f3a10743e78823065e026c0498fa9091e0044015803f007a3e5c7538e2f0a3e02c4939812d1eb6019c326845310ca23b442c8153086a3ec425e92831f5902c60018dad1f56001c3e780f51046024c01f8ea70136123c7cb832f1f523c040c980b090473eac0018dad000e1f3c07a818d036e070c4668097091e208a466c0031b5a3eac00387cf036e070c0c680f50086208e0588f968f9f1f3c24888cd1f0a3ea441192b0919b3e143e7849125623e147808f9d1f5219540ff822f053223323e7c0f5012e00f4717810d1ee1001e0018dad1f561f3c003489983fe450a3e7c653084a122423087cf2472155493f8fa88fb706c404c47cf8ca612247808863247a492c337866d1f623e5c371861f0c5a106c7d687db013200ac01f803d1d4e38bc29184bd0872217c42d88a511ba22fc3e7889904e63dc244cc68f017e19cc050928a8fb73e5c20d8fb1031a070c0de8fa91d4e147401c8a790872217446587db03ae0c2c736811b1c5d218e7c28653091219b43178fb102ae0d663aa8fa882af3ec47c291752555054e0158043249a3e5a01ac40905b22b648978ab8800f3e740018dad1f56001c01a818d02a63c049398f5b02ae12442478fa91f2e0d64049803f03463a9a1acc64d00ce063420e808d03463a9c097812d08a62194476885906b238bc01b924d24b63ec21acc06702363dc4736829d24ba06020abc1531e02063404c803f1d4e055c0d18fa882af) (ReplayFast.packedGroup 6 0x49be47788b524b6491407a9243000649740eb8fad9e063bdc2f38faca4db075c77dcefb1dee08ec77c52639e0614cc786525d83ae3bfa8bad1751ce1490e92d88b511de490c0015245800622940819244a4b723bc9314ea98da219ba45ac003116a23bc754523b8df2199a8c1c06d012d3ea632887ce9cd3299c0b78a9091db07fc01448b5916a23b405e803d088648942eb85889c4f07fc32d927100523886179813a916b23b405e803d0006474c45a48ed817a00f48c1415391da3e2205ec8ef000648ec92e81bf1d52498c05e8e211cd2397c25c81d3117a45645a740bd800648ec92e8fa911de06fc754926303ae389c77f8efd24b6028401b84b900c202f43e5914d2366216c0a9526380de22bc8de8e709d53498c73891e11d51498e93181d71dfe119477e526380de22bc8de525da4764974738800311ca498a935c5a90be1497600191752476239492e5243914a490a932c88510b545d647791bc91cb239403788af22ea3eda931ce6f11de39848f08e6b0a6a312e00185e7114a312a92ec0031f52478447788a50246491292dce2703a63a52924c1d71e05491653e81d70bce3c0a91dd21d2475490e7db8f051f42179c29a8c4aa477010c45e92af088648e631b8858a43f179c7cf521d8086460e0379182a287450c7c451e180de22ba8ecc64f0641474e31892aea38b3c0c2358efea37b075c7824e3183ae3bda53dc1d71df5054e0a991b491df23bc71848f380d6060a477d1bd00d623bc45788f3007e00f453d8002a37b01ac47788af11e6010c008800311ca06e40c151799eb23e0c11d8f6e9d5339ac2328e6891df23bc718c06b11e600440c148ef91de000c4798011008600f48e2803f14f706e40458fa914f6229453e8a3b14f2159471881d31d5123be479801100d6060c035918f000623cc0088043007a47140dc808b237a23bc7d49178a38b01ac8ba8183237b06e47db5157a2ae3e828bac4711f3523ce479806b000645d445780970132490407a81b7114a3e1c7c185e708d6312c2998f9110063eb47aa51918bae163a8bdd17b1f09463e32c8460a307118430092aea2f7473428551798bce29f28bac8f300d63e248b1c1b7013122de37186eb116e39ca8abc4651f35454631b8444a2871d4c7e151278dd63ef288ec5a70b5a13aa7dac3fd06c93ece7d7866e9f573eac7b94faf8f4a105a7d4c103021e388245ac8b51f6d23ce0358003012e026492080f5024623cc0ff880311660c84452865b045e49c414c86d102e63ea44728faf1cde3e7c7dd80610c92114443387d501ca027c01486070cd63eda7d7c5e7189627dc6278029018a2e5416c8f6f1f5714cc7be4fa9884600a4063844291e7000c4798321114a3ea47d5836f0bce23b47d78f530812308c20b8fb18df219ba7d7c23b1ede3eb67c28867110a142c371866e9f533ea47d5cf5d04763dca7d4c46b1ede08ec7ac48f3915e23b2477d1950bae2322476cf7504763d7a475c65b045d23964728f9f08ca3e62472c47108d63e5246ec50b0bc2163a46dc5d72449235e198818491732b6c0f08aac916f18b433348b588d63e82459c66108c122c608181191cc922be3298460914b46542eb88b29147108c8de46c18cae1b02450c6e724b9227e211924890ab1074921431582620c5221dd18f231908260fc82088867106c2194435883610d2111c41b087507ee0fd822288a71074229477d8ec21df23c1c7610f051dfe3b0877e8ef71d843bd4455883a11523c0c7610f0120ee42a883a8fe721543f948439162210a446c8b1115d21fe458888c908f22c443f47e791621f9a3dbc8470f6d1f2642387c88f6722943d9486b914a21aa43ec8d710f921ce46b8872901f235c407487191ca21c2414c8e510512036472880c908323bc42047b191de1ec243dc8ef10f519d6479867490f323cc43c483191e620c2251c8dd0945221646e88848f9b23b43e647a991d61ea2385c8db0e1519d645c86748bff22dc2ff489d916a17fa2cec8a10b3921e644e859c9087228c2ce4841913e1672251c87909450ec642083b0907f210c1d847b1907e0ec2005c7b100151ea63d4800a8f671ecc00547b78f6e002a089c06102253e7603c923a865f070c197436b884a0daa1aec46f06b93e5e0fe921e885310a48ec4f8580ce47827b8c42323053d6e1fc912e9e03108c8bd4ea780ee45e209dc1cf0275099e1008266845f07fc117422d83fe08b210dc1fd043508660fe8218842b07f410a421783fa085a115c1ff0455110e21184428893108c2244461884a118228dc4290a35084e0fe8212888b108c222480380ee200a004c5df0011093632e824c9cdb01dc9394e2f87fe46426d6c07b22a133d621191629223171c89348cb87820ef41b242978052183c117429185220edc14b48c98b4613ba463c6d10e01231624384250a960daa45ec59f1167168c27548958c6e4a62444c3fd223908c603681ff23a6196c15882b5046121de03680829017211c4054231846221d61a283c690bf074c05e4859894a135a409c6570aa12046021848d2481201e33b9104900707fc1b091568fc716b42b047e186a206123ecc1ff06a6197c11647b5894a13a2041c1ff01051eb6477888889e310742784709826616ca360d2510e8910e620d84388aa31e143a2409b83fe026a077c0ef005113c629a845288f7))) (q (q (ReplayFast.packedGroup 6 0x75c7a548d78bb64a8245bc49121e921a624790f490ab176c2ab4711891243d233dc1d71d25192e28f9293087113c623890de89b720cc19f44d589aa168c26d43198cc203b411742a7a2b212942cf84e8833b0adc47540bd8a321c4409d4007800e01864588002806b0194278400780c20a9c05e84630cf639ac32588b71cc2019446b8e6f0a6a00d443b8e7910aa21a49198321195e01b432d823124e20cc40038e5f007e0c640cc8ac6806b018433d8e6b116e398446b8e6f0a6a0a9c3258e67033a0c84733806d0cb608bc73282b51ce229ec01a8aec94f71be473d48d7817a018475648b780c20a9c05e924d100639e47388e6d0ea6399a325c0bd00c24934030864b1cc202f4048867b1cd6000c2b185e70a6a49ca452c399081d192e03080bd012219ec73582a7000606e44018e6f0c9639e233dc0bd00c22a222fdc67b0bf510461fb8410900b0bb419247318cbe08ba2c7c2650c3911ee2d385ad09dd0186153858f10ee11ec0308003017a118c45b84911cda2014452886708a204b439892630a6a3eea452ce6d0206221446b88a4916f0a9c2c7847b00da202c32d927106a246f2452c1d71e061f860db87e08b1f11ec15380bd114a124445b87251006202c359924914f61d540eb858e916f02f423182a708f62294248848f0caa000c08180611cc645e47188f991f763dcc7dc8649096e1bac45b84509c6345e42f38e311f223dac7c08f8b24ce12dc3758f0b10cd38c63aa87531f963f3431786f90cd122961538e311f123dd473988a51f8539ce05e848d1f36000c081847b00c2118c324875108a23f047e28867110a1d9c8938fbd096e141a731c80b08f538c67db9143114b200c8de489ba39a1142436c5ab0b6213aa405c44b0641192e29985e724e511ee05e847b0c9517ee052826688f70a9c2fd80030bce11ec7d0865500da49c411783fd03fe21b440587550ea63e8c7d38fa50c5e3ea438686690f3610dc3cc89e890db1024405cf831cda497223dc2a7017a122423d809b237911ee8a1847b2379192e3258fa109223e7a325c48709123eda2fdc0bd1ede15fe2448f74854f000c45882a7017a493400180bd08c60a9c7318e65151239ac2bf85e722f515fe37586e91ce239cc8bc8e74854f192c0308003017a118c08182a71ea63d7c248848f1eba3d5c2f3857f0a16220c440914523661144089812d0bf63d8c2b49179086612dc7b0457f80061bac3748f6122f23d8a153c0030206192c030857f017a118c3268f8510da202c4528491091e0a9c14e889b249201847c2886d1016193414e88671136221446bc8d70bce142a46bc6eb0dd2235c0eb91791e0d235e0eb8f08854f3e14436880b02063dcc7b685e7238a12dc7bb88050c9a018444d82a722f23de2452c0bd08c6192c7c2886d10161934030857f1eea0a7444d91bc8fa3188c050803704e602fc8a791b480bf0a74082805f014200dc25c80e50fa61f443e68881017e0b64283464b817a192c7ac84891ebd192e05e864b0912497405e857f0c961244244848f00d6484c7ca8f9f0006487c75288a5232d192e05e925b0c9646f2402c1d71df1192e0a9805f0006040c2bf80bd08c6179c7ba829d030a000c19883551f86192c3a781fb1f823f1440288850a161d9c893489b91ae07ea2bfc0bd0122000c081857f113612442448f5d1eb2179c93985350a663bdc7b381b71eaa1d547188f6491373d7c2bfc003020602f4048818d08c63e340e181b7037a3eac244848f24ba49247c288691136219c4428865228a15fc77e51798c9e18b437a86689f573e340db91bc9f1b000c08180bd0122118c0a984910912123c8bc8f8524fe219c4428f8d0bce3dcc11d8f869f1b000c8e292730a1612dc3718fab04761ba47c58f8d250718b48dc4fab9f56460c7bb527f9eda08ec7c0524d9cde3ab62488e709d2b2b640f08aaa95131224738457f80062a248e2850b096e1b8c74a857f0642147c8dc862d1d593a5629a92631d2a19449268668951315b42ba8a88a4e72294547526f8dc64ab22c7c58f1e1949b69328506a4b73edc2438fa09dfb075c77e51c59f0a473428251838ca24a328bac3ff078d3c2e442850c8b1f3c24787858f1e150d1e1a381869c6338c47b44fad8e1e204a718c58f06410c062e184d0817b0c0403680bd15c30274477c09911bb00f409148b7a39a141a2c7c70d10250c067188e6522ea47847358e6311de398418080bd1f0a219c442809d01ea000c45b81990b1e39ba45bce6b00062b8429a83211cde193c45b88dc9c6323bc71891c5000602f4477830122ea075c7c28867110a027407a8fad0b1f19bc2c786e3230547168ba91e111de49728c1c5e10a153bee7b985371ef93aa602184458c621112180c0bd0b1a0c0273bc631238d312e2d485f48603000c1808e711cde47842358e6a91cb01b404c48b58ca219b2180c0bd000623bc18081d723890c06472804300de026205ec8b5189606fc0e180bd1cbe399c73284091d5239c432a923d065639dc1808bd51f662f9e5f381e316453aa67338e650476398a05ecc4b0386496c05e803d11de46f477d80871d5249b277dd18303ae070c77d52438da208ba625d25b248639ac4778e611cde14d445a8c4aa49b18c43178efd1e16491601c924ca487490c92d88b511de4914043926f1d5319541178ea90641) (ReplayFast.packedGroup 6 0x487e2eb896b8b8a17d24b3c821106d1f9e3528774853b06340ee81e9243e48ec8d5829d16aa063492287a5082a450c1dd83bd07ee497406480c50f4a17dc2b18faf06de174c1fa896b12ce2c44599816b24c620e43fc87e703b60374092807f0bae48bc45e81af0b42168c037813d09de00a48c7854d0275498e10f836f0e5e0d0a92ec123024e0a3403490dea4b71e8c2fa429da4b62d545ab85c524ba174c1fa878111ee23ec41a87f9053a49663d18416853b1e8c1b785d307ea10548a183f716222ccc0b5872f03b60d0c14e8f25209a49648ca525d8d661ae458880ed2401496e9228b54a49b1eec3af5245a2f62d6291dc1dd03ca28ea919c7a30ee944de89b8780a43f0f5c8d5d1ab03c2077456951ed83c6078461151e185ce087c41f8821055547661ec9142a3a30cb48dec3c1051d46a60568290a2f70fec3ce8414a2c71d6c8a7c7bb11ed428642388fa8acf10b42b390a0a2870fe420a51278a2214ea888c7350efd442e1f791038e5e1dfa880c2e7107943fe1e785bd017643d60a781d4a1db195411650df80820262864c89711f542b631e8214a0ff0fdc1ca910aa08b0e245f450078c6608527e5c3f70732104a6cbcfcb200e019c0328d96a00f3f2c6de80631b353f2e02b805900b63c4a0d8c1b124253f1e3198fbd8082085a7ddcfb9091205ec04c4fb9891247827d5c07122213e96443852c833b01cc0ce4fa38c261c8a544c02f08ea2a227ccc63f009e085a7b2c047042d3bde19f8e1da27e14fa02fc04b1ded00de87a8f65006e3874822805f1f32090c7e34f9f801a08627ccc63323712a46022816494ff29fc22b8a909f2b132c7c6c04908853e2e23f84429f0b18fc02784489f070fdc8964f6580be43d437c910284cf099c1e3467f8cfe099a7b1c1330a353d8630986030e453d662a6847f11653d5e02583231ce53d2e18e82189e1718fc02792ae9e13151c2a185b29e0f18fc1918449019a086a781c04f1cc10d6626f83589dfb22143e34ef78c663bd618d82189d5b18bc3334e938c5646d2253c4a70d01396e1768366916f01248e941138ca6120491e405fa1fe00dc70e805f21ea22dc7498e5b008e044a749d0f5005600dc70e9045047a091c1218109200e41fc7e38e6d009e012c7a590ad1dea015c0c880850f8e221486f80371c3a042437484b90a0d39ee3298e63890a19b26b9c6550cd922de45b90c9006e387492590ad08e6437a45bc0371c3a11b486f47cb80ee39823d4c34d07451c4603d8e6089e31984117405d8c8e016c016810b00ba114202fc0371c3a017c089cfc70486411202fc0371c3a044c83f805f200e08f48224113806e3874123904480bf43fc82290df006e38746b9811721ea18cc7308e6d0432014c03d80731e960c6c8648e931dea11b40178191022601768e58084806f13c445b8037007a13c473d907f0386411404c806f00da01a480382351f8e43d431991d90cd900de86f84f11cf641fc0e18037008612348e84037a08a396c08887111e9642b420d803709723ab47318e93014201743d4806f00da4324803846500bd1ea63888f4b1cb613c473d907f038641142aa80991dea01040958fc703f209bc3d487cb017d398e2788e7b20fe070c3888f4b00d2155404c8ef50082063c7318fc69d5b22dc278471189e222dc2789045248201043888fc69d4b06e48d44e7ba08a39ec1208fc69cf743d48228d731cce08ec8034e75892201049204e738c7a086233dc2ed07fa0d9a278d0f509e219ec7e38a4b8c661224329866c8c9705d409d44f1a1ea432487684f108d6437a278cd730cf63f1c7339007008218cc10c864b09e241147398e9300d2046c04c8a4b1cb6192c864867b1f8e43b418d81b71dea3d2c2ae81d30a6a2d4a739cd730cf63f1c73390070082192c82281d704763d2c83f8e6b80d6458a733c04100da3982434c633042d192e864886909e2022433d8fc7008241146b984931cc218cc80382190c96292e11d907e8c9721a485684630cf63f1c87684190636440477a86270072192a33dca4b10d213c433d90df1496046c1028291208a396c1378e731cce39aa739c0430906474c87a467ba08a19ec735c7111e95399e0b490ed2192157429a846b1725157e318855e9497292c7a590ed215a0664822820509e2437c23881d71d26046c72d829109aa398c13784b901222e422d3c5a70be1398e8568205208a396c14884d504de12e455b4a4b8e224112278ca4b09e12a2628f8438949701ac8228d730e223f1c0208a8920fe08ec7314711846a090487a90071cda41fa278cf4b0cf613c472d803d1e9643b48228069012e024c2318a4b200e018c38890c90a6a19342298865228a08ec83f81bd1dea08d47e390f50832123c88092452159292e03484f11cb600f404b8e6b00d2067487f84f11cb600f404b84631e9643b46b980650a6a191c2298865228a43d42478e61215a3f1c315803b236a12bc8f648eb8c9e48ea278d0ed11d63a4c7338069015a411404b8043008242b47e3829104de13c40868a4a9ccf399c735c7112191399e8768f4b1cce112c29a855d21ea02b424790ad21be135425c8a829ccf04348224e63a1ea401c730c6550c6649c411782191112085a72fc63f043138c61eb840f195f0ef41494aeda29a002a563c04308852a2603581b7012529ee020821291d7)) (q (ReplayFast.packedGroup 6 0x117c9124ae38f3a0f642e2877325864d342c18ae2a69b0f643d18fcaa697081c140534987b21dd29a3c5d5268b160c2f9c7a30b8a17ca887c5d307ea1cd488748a9954a0a74454534387aa0e6c209533b80e608aa454c8a92676487a9a0c2c904aa1a2c99fc0bb04fd4cee3d188a8a673087c155532f91320c82992c6b925fd4c160bd8366a5ff0fd42e9878091530f64454524585b2410a622c389262122a65ca88a90d161a0c97f924518894bfe454868b0d06078c5a792458b8e1ddc25284d709a2032c88b48a9915247949228b550b9a2c441f882c9264a4ce2922d1e503c62c44922933718a149161648c4787e2174c99248a991520e6c5f3924503c63114371866f188d4916371866f169e2f9c623c2d920764c8c3548214915322a4922839b07322f9c60483cf07da311c5aa84fb05b2081c37988d111a6443440b92ff04f6457412a879722862c42623c1e3188d49168f2932e915316f499d8be70e3a4cf45aa93051152205c413933f23ca4914588533f879e0dbc988533d8e3a43fc0a79333a6661fb299dc39b264e4cbe58882c904aa49145aa83d3017609fc40a910d07e24cdc9978c50a48b0fc42e684fb248a4ce68ae933787f61e5c209533587324792982c5cd09f64c12999c82926594cc638e932ca65f174c96d532d879e081c1c4830ca65702b413c513789f644da994c639042d2e565ca81e315f94c9e1fc912c9f471e8c3b987750c6a3e8c35852518c1a4942992c6b90f024c2698488f8a6470b6489c53218ec21cbc17388450efd4c7e387851aa48b0b249224aa5a4762a92887c16f0f06443c0ed531d907a205413d531b87f22ef298cc07704554c5e31c8214977f095441f4aa5954a07740f48b54907f087c1d8c3ed076220fc41a8821177d4c5641a83b0a627170c171531185b2081c13d930f875e0c1a986c6b90ef94c2e1738377060d4c263de86eca60f16dc982c5750bd14c0e7c49301842a18f431c8776a5ff172c88152fd84aa0b2413f52fb894a1342135c3af04d60c1a97cc6d101da13ba97bc5110ad214fa97ac5d50be94bce3cf922ea52f102c424910d252d4bc63e088e8a5df05a429f40ab895a02aa90bc225242d1a5635086950c394bb60458126a5d7173c94b52e987d21dfa973c7a1082d22961fb88a4a5a7097407682b8a2170d8c1b2817b0d812b4e864853e94f3223447349d1a21a0ea62e5910a853b0a7453c83a925a6274456952e58a2215a4396852911e21dfa4e8d1ed1682077c53592e50b8a2744959c5d90f2a17d24e8d29f13a2237c2e283df183e16fc2c18c210a2217442b18c270ec20fd4396877f11ea23dc4209141258a14fc29d8bf902d2112c97385eb25d24acc3bb52e9893e1a6427584e901da1b04370865b06d14b9e1ef877325671c543ab49d18b0630842e889d513a2443444892c517f24acc61383f5252d4ace2e283df0bb21e541ff87750f1a1e3c34c92b2a53f0f7c94f52e58fae47b2971c5c30be14b6606492d8a5c3097407686df08020afa96fc38305be102a96ac19d06d14b4e0f08a7923da0ea496a8b2307b64a7c96952dd871e102a969c38f25a54b6e35c8780a5b3031401440ab81ce02aa96bc5a909ad4b560f08a7923da0ea41ef8385253e4b4e5ab866f05be403a5a8c2e716a14b462588524a59718dc95752ab86123bde3e0888e875329e48f68a7923564b2c0f092ab1dee17141d452cf8ba6442a1d4c36f05ce2c8c1ed83a907da4a7c5ab82df081621343dd91950ac6160c3ae873316a53bde96592ab06de07843eb8b5187da158c2c18b5316a217440b787330a223bda966c0cd024d4b2e53c91ed14f20a7456992ab0fae0dbc2b18583258a308444887332593237c3ae52c78f3217da962c5630b06308460f85d102de1ccc89052c38bb21e542f952c187da17440b7873303b60cfc3fbc8350fed4a7e2e2929ea57f08b46d686d906414af632d822ca5771cbc3bf914f0eb14ae68d58b33072e2c8a959c65702cd4aae1ef8a7923da171453c91ed23564aac5fc8b41072e2f5494f866f2566465295bc2391fad4ad607482b8a5670f441b785630b0607040e18c21183e16fc38e814f0a223b046c9852904864ac644787c106191fce3f9888ea5570dbc0f08b33072e2c8c1e483e7232a158c5a8871d253e2d5c16f875f08164a9642988e8a53f1e7c3f352998f3e17da94bc72d0efd47b68f68b4103de2d5253cc3d714f24a4e1fd87970829498e167903e977f0cec0eb82a894f329e45df4c539f5e314c7d99262977f2efc8aecc5103c62d625dfc3d70b8a1e8c3ba92950d4a2efc629866f059e410a571d18d07f617643c6865722b929e61eb8a7924764a4c7ad840f07ee30245718b10a4e71d9c1474ae38dc649ca53ecae314fa078c51d4a79a47629e4571c1df03da2d5253ccae3073248ec6048ae307360dbc91d8a78a52b0f5c8a14a798ba60fd45f382e70e5e49fc3bf8b1111ee09741fc88350f760cf43ac821d0e3a0ae40768a78a52748ec2e983f515c60f5c9498fcb082a105c1fc836f073630245f3927f16232eec0f18b10a52748ec3d08c4f989e078c5ab528f8e3a1d6a604cc0903c62cca945c45d0c394a1e10f833ca4ff0b9c397821f067a20d447b910aa4e719bc931c2cf06fe403a92ec5832329491635c913695c70a7491d8aa595c6078c552523b8f46) (q (ReplayFast.packedGroup 6 0x191464984bd149a044400146458dce090461086448ce732a4196852306062e02322c6230ce62bfc34788bb117e230446191610f721afc11182090c8619140a7927119860d4c6684c0b8b6216946538c8904e6010c01f84d91a8a333c25e8c5297d331bc0888c8096f32de4027804318e92de663e804119e12ade1a892369143073c0c681a5032233bc6698351030118964508625156e3074117865519ed2ade31288a1183a090c11786551909265e02b8191253918964508625192608d45f446258b4a16c4476804309b20ee41e28293114231245f580430dce189467884bd16f22e7c14f8c0b19d1189602182350c4a12f44cb4625846a189401f86e70ce600ac5bc8aff0d1e2e7c16688c1149a1ee40458c0b04122adc0a28cbe989333ec11a8c48914323b41dc83c5052616c40e785a503a2459402584d9114235146538ccf097a09cc629c1d315fd312668991731ad122862d285b103a2073c8b284d911da010401583b9078a0a4c4508c6f047a2fa664a822f0caa328a450c6e704e62fa425e862311422de45cf88bf053e45848da8c0b18ee11cc6854c0b845e19543804be998fa08f44cbcd07045e19546a048ed87720f14149899917d20ee41e28293039e0efc0e88c491f5e2fac4cb88ed057607fc01484231842108c6528c0b1a85263e1218c8691db2fac4cb81cf03a2263c62988ed1ae20a7c688829783fe0a5a476c98f132e16c40e785ab03a212ec6ad84e9053e10944768d0a98a7263c0e781d1194a329c14f8c9503fe00a42118c2097d7314c5f58ca49f5f16c42d284d698a709bc1398cf898930ee41e282930b6216946928c53192d2fa61dc83c5052616c42d28be91a4a325c6248c5389ae33ac13b89970976347a626c23918f131261dc83c505262662613c5ab180f10942754999839e07444cc4be997d20ee41e28293180e16c42d284d7184e325411a8c9310d2328a613c1cf03a209cc4cb8c21097645946858c25846a000a3d5c4630f55266610b81fd0c0e00a24cbc1cf03a2265c4cc80289843308425d84b71935308664f84bd1a79307e8d0848f183b307411a824318ed3076674823d18e92fa61dc83c50526301c0e781d11a222fa401481fd18392fa61dc83c50526301c6888be9183b08d467c4c078b62073c2d281d103fe00a4211860709b2301c6528c1d042e33e260ec4231a8609bc4cc8c0b89723562603c5a50b62108c26c8c0704e226646058ca30b4a16c421184d904e22664605860724ae32b2605c423097a12ec69e4c078c0e108c6038273133212f410b8cf0980f085c649498f839e07444c7898d00512fae1388c9297d3181c10b469f863a0852349c6930d3e187233ec67d0b652f9e13182be97cb108c21384d0977b1a74348861c97631c7c390861c85031834300872284fb0a041d5827c8fc7176c3f184f2972707b45c5c1e314712d668498e0308d242ca4a0c1ef128122a623284731bb90a7614e88a9235529ae075845f0641166678484ea8ad7144429e44b18a2215ac294429d91520a748f642c18b3212c429342bd85820ef415e488f81da1b4415f429d91520a744478b590b8a2ef48ca81e114d6158c2c18c1f184214445c580bb0b820f4c9798c2517261a2c2e8876107ea1cb43bf88f511ee205c420914125fa127c29d8bb10896175c07684ea977b078460e8b8b07a62ef48ca4bd583ae14fa5dec1e116fa309c1fa876124ba30842e88563183e16fc288872d0efe23d447b87eb108245043dd849f258a2fe45de8756979f1a8c2684bbd983e16fc38a871d17aa0f741768329064e1ddc09e815b0c72075495780ad09a52d66454829d16b129f63678a7c97731d049824bad8efe453c5d44b598b8a2d649798b5697530e149474b598b8a2ea49598b5897532d0457e82db0fae160c5a983cb172f0e3c5884b878e5a4bda53ec4010f1d223e44782f906de22a414e8b8707ea174c5cb8b4115fa4ae41e5872f05aa29f25cbc5d307ea17141cb81e117f21cbc8ca92c5228223dc3bf4b87915217145c381e117274acc6134b8796fa2d62447c8a9053a2df42e2925d111e0dbc55281e115fa2c8c5ab8b5316b20f3c16d8b1096fb17149594b118ba20f9c94b488f96822f545c585c524ba308460f87c18b7e053c38e85690a2214a444787c126592a962e292f294fb102c3f8877e94d7077c0f08a6a91530f6414e8aa511522c4453e839b16fa3ebc98d912c96fb2a9414e88a9162229f41cd8b7d269a3ebc6054b7d85322a9414e88a9162229f4599839b06623ebc6298be7172d2cce1fd879d268529f614e8aa511522c4453e8bbd0f4a450c8bd88a51f5e10542fb836f0382070c0dd83e10b06049409380dd015a48a45be8b87179e2cca5c3cba9175a2f945dc4b7d970e2df45c98be585ce4b025e7c2550e920b0c5f48beb17ca2f3c396816f1e452fa61e9820719da3a8413c814f102a44046034bbd96222e5c5ab904517d20f4c10387a31f96450c2fb8c0b177a160c1f6821f05ce3124626814f02de0c1419d915d90622092627c7a5243d2d462e2923296672c8c5a88b329813081413c4be78e5e0dfc161821f202a3f3c5cac65f04592c461ec9293172a313c1ec88a50f42105c8a1841507360f845f3915d162230241e785d326a14d4e28b813aa6a3095499048a9915229f691d8a7ca6970f3c16c934aa69f) (ReplayFast.packedGroup 6 0x504576419b800a45e4002862d03a2073c21288bb03fe00a40158661086e16c41e285ab077e16942d7924b09a624f404d84f11cf6020c15f855b115e0c6452888a1033619a437d8d5e8337118c0cd8d451a7e352466d86e90a6e29fc37d8d4a833716ac2d7855b077e1e440cd8ca11ac612e4541419b88c60efc2d58791151232ac6ba8ce509721ba402b819b0a0f141c77e80849513118c54184b9194e3244374853714fe1bec6564a8395061cb45434a518b5616bc2ad85b10b4a134c6378c8118fa31cc5f48c83191612e429b8a82927b10dc002893d14a21bec1238d3894a322ec330928d000924f6002862d1176198449e8668949b22d42ad493d8df6323245dc93d18ee320463788bb000a18b421b85b1078a073c1df85a503a208ec60e8c7b22ca017c73d84d318fa31c464184b90a3e45e415d8c89053e2f0249ec005117618b421b85b1039e16940e888a1047a091c60e8c951a1634148b2805f1cf6134c6838cbf1a1a12e428f8127150122ee21b88bb190924e61238d3291db2adc67148cfa2ca1a7a461cb8f03c62bea411c62d10461ac2460c62d0d62182c33348bf8caa19a245dc23d1a1d228608b8109193d21ae2d885ab09d1217e33b91da901324840f089328fa3073c0e88d1b0f72330428f8193127a24e401447b9839e057a21bc4371a451afe0e7854d03051a3e105828c8ce7073c0e88619242918960f089e489b3073c0e8929a886f00141b2862d00bb017433443658b6216ac197c64f0ca613a213bc46505390846316866c834f20244358454834b073c1df83c30306062c0dd8364816311dc14e405d8df634b2002c3c507720a4c476805d1a4a325c0028d1b009e010c6758c79016208e46918d010c62122c6b940b1808631e40268cc11a42069c0278ceb04ee16ac2d782450472348c68c8d01010639b432a8d290ab6335c938853716062ae45d0814f072e2e0a002c05d192e3494476802b07720f1414985b10b4a10ac31184bd09b202c413b8ceb0082012c63c8cc1000a348423a81a71512147c4308b5b0f9202d40428a8100b6016402a8d1d1a020c646594005800a401c6914005808231e4108800508d2348c73d8d1c800b012c660804118f200ac8da885b10c245343e481a5020e0214002885e834b012c6608041033e31e2058c5a50b6210ac26c805d192e349425e862311da00ac1dc83c505260cbc020804b18f2330421b86251a32069411f8d231a0219540588b91236a21843e48673090a347468f805b02160212339ccc10d1e3482312c43719820c743128b7e886f330435f8d26865f16942d8842b09b2017464b8d25097a23b401583b9078a0a4c1978c7900a219cc21b831f0eed19ce63c8ceb048a346221bc4bd0c4605840c681c10366348466b847500ae041c46791b4865f2bfc01f81d31981044e08884b91499017602e83b9078a0a4c476832f1a86044c6438041007e33345f585a50b6213646528d590972314a089c05d07720f1414988ed002600546b3824319f218cc2d883c5077e08f41238d111a6a195411781130c3a1a040ce8436865f013c021898f19f109ce05080f9017d01761dc83c5052623b402e832f0ce609cc2d885a50fa2135c64084bb02221ee23e8c67304e6010c01f87d116f2331408681d31462022c54d82350482063c6838d2f1a8239b466d47d18b4a16c402184d9007e010413984bd18a632f466486eb173e08d465f865b248519ce2d885a518de010c020803f09b22fac651864f0ce630843e8849124791f466478c9b19421a3e28f8b988ce7323c6498c9b07720f0c3394645a4da46d2197c32f00ba1f44651864f194623b4009801507720f1414983bf047a090c1238c9519261a3c11786330c891f4611e819d19291a7e1218cf6865f16c42d284d7065e0424139807f07720f14149869f0f73049c526469f8976355a197c243065d189657f814f17310cbe197807f183a09cc47683b9078a0a4c2d881cf0b4a07448b2804b0c66136412386250d3e08f46838cbf1a2a12f435fc5231731189611e8d04865f091c02e864f021209cc4768013002a0ee41e28293077e067411786250c660cbc322c613086d18960ce807f07720f1414985b10b4a135c090800309762932197c19d0c9e00540e781d122ca18cc8ed8113196a34bc25e91550fa1044e1e185af0106044a02ec8ed002600541dc83c5052616c42d583bf0b4a0f0c2d791070c4a0aec1978243048e1a3c02e8cfb1ad2191469b468f878616bc6498ca31932191631986550106191202ec5a50b6223b42d585af220e0f141df862505760cbc121824700ba136415f83b905260424610827301da2932322c61d02271a7c389405d802600541e185af009e01346498cf719de32f432a86310106228430e8713247a044c2318cf300ba000a197c3c5077e189415d85a50b5616c42d7910711da004c00a83c3065e19142158b790482321463d86550c62020c30e8713022613a2322c32f18de09cc1dc83c505260efc31282bf0b62169426c8c7d097a03b45f48a4c865f0f141df8625057e03b4476804117d616942d8804309b20ee41e28293077e189415d8c0b0b5616bc3228b79193609046a08d2f10ee39b41978d4919b634fc2ad853716062e6c05b8a508c8b0f141df862511da01045f585a50b62010c26c803f05760a6401583b90526))))) (q (q (q (ReplayFast.packedGroup 6 0x10de0f481e713d107e6035802b007a16c40e785ab03f206040498fbb086b292427541f980d600ac01e830b09b20efc04183b9081e16c42d581b90326066e04b866b14921bd42774193839e16ac2d281d1012217c421b843515062934014408f99aa08ec66b40838b5616bc0c981c3036e29fc0fc81ff010614842ad819b011e22cc1b2408f83fe073c0e88091011e13640149271073221ac526c1df03d6259221ac1ed086d066e0e185ab036e16bc041855b0b623ee40cd41f9832606dc0e185ab0b5e07e421a862d091229347dc443594fe07e4212843514a12a0e48b8a4f83be25ea0fcca7f039e07440fc8a4f22ca2942527ca7f0326070c4368a4903f2044e2498097053a010c0894a49823600aa0c9c5b10b56064c5278193039e00ac01e809909b222ec541848f09221ee4544818303020d545244a898b4a16ac2f88cdf19b6338465d85e7232d2a0e5288ea719c522ee14588ba949f01a4037806b19c645e427945078a0e3542524c5ab0b5e12242488556863347bc18c47d18c5a39ea0c9c193001a00f40154319a34a288a185c1cf03a20c2a0c9ca7f149e29240b485ab0b5e0264049802b02360c645288489092215643dc8193000e08d43e88d20863316c40e785ab03a207fc18c4a4f949229fc04c852103fe293a53fc5b10b56468a528d1a11a45293e2478c1f1a4529262d885ab0c72085c14591a3005527d6233829c832716bc2d581690ab234346848d07197e14d428f819315cd041e083808493e718f47a54973949202ec52d494188d2114248ac469053900162d885ab128213ac4b98005194a24540248423039e07440378483005218249574999839e07440ff807b0051263e02280d8922b24542d285b109a20014652898f12e725cc643498f878a0ee40e8803d051e03624b9c91519f2090c692493d851e24f24a0cd25122a33e40028ca5078a0ee4147893d0236263a49ec5b10b4a074406b80d10092134248ac005194a16c40e785a503a2011c48a8d11127a459426891eb1a4a25cc08d894092e7001465281d1008e16c40e7893d03fa309c014493d927a16c42d584eb1a4a01a46438915047a34424a0c23d190d24f60378c87128224562d885ab233e0014652804703fa16c40e785ab03a200a421284eb000a32940e880470b62073c0fe8029084a16ac0ce84e8800b02b40028cb912e6245449e8c8692e73444039802a922b001465c80ad122910d60e781d1086900162d880ad12e6321c2d580dd09d601bc002497381ba16c405685ab1282466401549419a2224f611e8d24922b01a4002490f88da0a7221bc90f086d07de0e781d1053a02340488029122a258448e81f712f5245648a893783ba24ba48ac1f1128113c603d84f0921f07840f78a42920b343c11e8d229143078c4a9486b920207844874437972629ca1b2c29d022735040898d508617181c30480288227119c6b0402b800a044c01591791aad00ae002830b0b62169401581ff0a42134c0899179033a10dc1b283c5039e0ee40e88d41097221b42128029008200fc1468cf7199609bc6294365822622840024319980e00a2089c3191aae00ac18581ff0b62073c2d581d1022601044824113886e00ac185831906ca16c42d281ff0a42134c1e283b9077e0a3443584f1057e328c6a080ed0225241601488ed884a13a21b2c26906ca22ee020899886cb328c1378cf6863316c4015830b000a16ac3168655117613a2185c319086e46841858005086e00ac18c91a106ca18b443588bb891219b2290c1cf03a2108c02180288a0f11946a0430b800a0ee41e28319051a00ac316836506161bd48eb91ac86330c640e881cf22ca16c42d284d303fa00ac02080290a0e10dc00285211175233e4a281dd12fd22ee0e881cf03fa010401484250b6216ac27488a1a2f2328a290c1d1039e07f4020802909b2459431c88a11a0e010445d84191a8e086418d8cc503a625cc2908d411a7e124433648bb847634ba450c1110972119448a896f13ea02440ee89368a0f109401583b9077e327469d84b912de074c0ee81e1198e24dc4eb81bd081d10d60fe804100510c666858c9f005610dc0e781d1046a08ec6ab80031a6207f48b2804100be10640148d3d1992357429181d312e502be31686f5233500ae21b802b015e00140fcc5b10b56066e8bc84e8815f16c40e785a503a2328c6428d571aa200b4450846d083a016c0cd81f904de33dc0fe916509a6125c6a08b4f13e627d405780290096332c18c87c5010a08f4123818d0322343c4768d32863345143d78141086907e66518c851aae3544450819b00b611b401685b1039e16940e8824319ee07f48b284d3092e35045a78b9113ea00a4025820b19962f8c0a2814f010a473c21a419b839e074425c88cf1a8100ae21b81cf03a2066c64288cf086e066c6ab81f91ad21ba464288a1194607440e78425117607fc014802b1a8211cc25c824319ee012c66585070632338a283c09b12710c6602b81910a0d07e621b819b190a22846ab8ca303a2073c21288bb03fe00a42d885a503f2134c6a084b9048633dc0258ccb033a04840e98a3c83f3001433b819b194607440e78425117607fc0148437078a0ee431b9165051a33dc0fc826f06321ac437b8d6c863301346658c851142328c01584af09ca048465b8a4f1462241402a80a104e6) (ReplayFast.packedGroup 6 0xab269fc1470af214ba69ec169043a342269dc3eb07e6306229fc7330a2215a40b7853e9a73197c3a34d37843a0aa269ac6350c5e1bf2699c4ef0d961874349863b09a134c63cd82a29a331b4c68c4d2f8ad230ea696cf75256e374a694c5170ac1349e95e8fdc99df08146774d258dba49c415c4d2182ee485a189c3c106260a3a5f4c3db17d20a3c2d2831d0eed1df61f5877c9a0f37647ee82391efd0c3e1ed830f1a0d34762248f8500920a3266dc3db0416336a68dc5df0f1e1e343698ba09a331b645d84d1587b61c84355877099bf194466f87469a270b341708bc89a23091c11e8fe69a1f08ec6dd44b5896a149263ec45906411a5634a8c7d0c39304e3968c129a1b1b7c004865f18ed342e272855c9a130bb41b14d07850a0f1a682c03d012534066bf8e23021639f2679c3db19e503ee6bf8d7901f6373a67ec21f06fe3f3a67dc45719f3176c2744cf787820a32666c5db199933ce106862f064d33c632f8073045d33be09e832499d314043784ce58a3616ca671c8fb144933861f992ea99bf18143344cdb807a0a323f2c7ad0fc93366036927099af05ac19f4cd3a57a334a66ac7d9257a36b4115933b0fc701dc3f14cd39b5a4cec1904cd18e821e421e6c3cd07962c123bec72f261903c6078877c8a83112c2a04ccf8d4e0a42666cc790ab1332625586d30d01331e22b8494998b1c949774cc38ed244945d84cc1a24a059a65fc205064d32f603f8c9c997743b48074cb987fe0a8e36682a2996f03741544cb58f26454a659c5df254132c63519186995b01a403881c69957115c19044bf885a12fa654c20318f5329e25e9050994b167c96b4ca384c20f1a650c069012d0a8e2ef878e81e30ebc151833c81df03c40774c9f839e0bbc88d4c9d8b0a072a64dc20b02b60caa64cd33b257d325e1d782a8992b0dec59d4c93843e2c62648c077045d323e0b78aea991705640144c89959e05b46094c8785e21c4a641c327065228660258216942f285c50c861c98fb12ac3404c7b85de00a25d0c73f174131e62d684e898ef0aec63982be8b1f44ac2c783c698eb011c4344c7187ca31c2639c07324e131c61f18bae98df0bc41e34c538c0a18043a54c4d85e20cb25c9cb93065931261e3912b04c21872476c42711d92fa61ed8be8984f08341484c218092112260fc21f1fb9307612e83db01ca447c1464c0b875e0aaa603d04321da3f725f5c20b05212fa61478be3861e0f1a5e0c6db0c392ee6187829497431ce430e4b9f8daa129a5cdc2610d012e6635982aa97270f0414a4b918d8a1b2c30e4b838bb613ba4a0c25d051d16561f792ba85831654160426b879e09aa482c3f325b519ce25289048acb17242b241e583ca19ca3b2c05b12811d8e1ff8bb8868f01147834135826a0d1a33ac7650ce91c2e3b1870a8947107c2514a258ba6289249cc3ef12712e062eb92a09177175c45d4b798b8621625a8c03b1d251afe03c86be95db0f6499b4ab988ea49d20d8c06b03612a462e292c2951301e47ac421b8c72086a3d7c63b0f5d2666212899895070f645a84a7f891e3aa2459c07b116529460278f96949b4c3c13c4a4999ea22541464a2587ea1dfa49cc5cf222106262ec8188920b48e426948bb8b8617ba435c2d111c5202625285c70d5e135a401c7a1229515962b291208fab0f6c8de83268fa73c2c26a44c98d5e461a1d6c4010d9e1e2a10dc0470516086a1a1c4c3099216ca1a0c343075a0d023dcc04525222a423d7c04d08911a7e01d862b087113660e781d109b119ce0ee81e9148517f603c824d0a9a06922d7c07101e515460f08c2c8a4301a4524450783c62a8a279c4f3144a051c51a44f3829e052451144d983fa011c014432f8c6e0124266844884e716ac1df83c30b5e1c4c3b3878c81cb001402ec05d01ca2414139819b005601ec050c05d01ca09cc0cd802b120a01cc05042738d3e348a050c0e50b6216ac05084f281cb01740418c84814319dc02e83c30b5e241432d832f1d4e13641218d51196e338c67b841d00b603f431c819b0056328c00e800d005a02848ed8219042e0c6c18e826919961c4c0c8812b0fb20a6407287d30faa1f343d788670f8e09cc2fe8941010a12bc6a0846319e9136602e8d22865f24e4691405d8b6216ac19784d900ba066c015800d10d218b404186690cda1a9c7c2845b0929136631685b10b5645e4336848509d1066e023819a80bb020c21a865500ba10dc646405d810610d402e865519fa10de316928480bb1954316824300b910d660e8d01189a33aa0fbc04d0f71064e6428d0f047233da089c6370881023e2838d568107020c089819300d2023c66c81d71969023e0c9811300da01a404781d7196208ec659419b8c720a2c10b419382260efc04183b9081e0f142d585a5078600ac01e88bb09b219cc0c980990126118c524819b0bea17c4248858114a249c411783670aa20afa0cdc1f903ed064e015803d0616136445d83bf01060ee420785b1039e16ac0e88435005207fc528819b0922064a21ac3bf01060ee420785b10b561094526843510d507e60fc836583c207bc4bf41f992ca078c4f44113877e020c1dc840f039e0744035802b007a22ec0fc8a5103fe200c2908029084a10dc0dc8365022510de212806b039e16ac2d78183013220242ab8581086d0d960dc809106c9)) (q (ReplayFast.packedGroup 6 0x15ec9ad4c4987b631229b5c1e312c14da60e681cb02b2062a8d2c1732349329e653906a991701146454c998bbe326439883ff0f214d9e0f781e3168547461ed91d0a54f4a9c2744567853a07bc0f18b4516622d1c2b38b428fab18bc31986091c461f549b181268a0f07bc0f48506a6cb04cc1ac45678e66159a9b1c03f191602629b0c2ef0659340601f832c8fab34043ea80d895cf15f4573535f80de010404b4ae78ada2b9a5f1c04119410c5e18b8be2a2eb0bb48ba535da6ba4d7c11b82451b854d7e7f382391bc14d767c48f5f047e36c29adcfb71c1e08e47fe535987b601240268b92a6af3f5c6e9823f201d4d567ea8dd104723dca9a8c4610c1a146a9a4c2ef02b204ea997c63311694c6e03880731a112e2e0f681ef171531ee8958c7b078d4c3e2bd829ca0e30f8c19e4fe5a01a3f9414f9070a5df0fac9434a278bc247cc0f481ef144d2b9e2ba8ae6a5af172429d52d3803200340b252bb8ba205bc0ed527f89ee1bca88fc6190c0e1c8a7e6d11f25f90ace1ec8fcd05652efe1618bbea3c30e645764d27a5fe1a2c9844c0787de0b641e7876123c10ace96b82b317ea2fdc5e98c07170a4a546938baa980f0acc5fa8bf725ae2f4c16c872f248a337c8264bbf84aa0aaa159d2d7257649fc1598c19177e4b4c94a8bcb059e301a969c21d043e2f2c946c3f925a52efe60c82e706e62dd41e88ba7040e0b641ec9285228633b45df8bca856749fc96b82b307ae105c94a836f251a4bbc3dbc5d30f6e1652977cd27251b4a345d74d27859e1ae469342b3a4fe4b5c1ec928522860acc9778b8916f6174c982530d859e0b645bd527fa5ae31b460b92570ba60dcc1ec914324fe2f22982c37324fd4bce7cc9317245213528a9c5a522a6039296bc3d925ad4bbe10382d91efd4a3635c82cf20924a3482152db83ba2aea96bc3f708294b1614086e0a5870f647e5511fa23e205295dd1d925754afe52181dd14594aee0818a95152e295c35c82cf2092410c907d1b90c9e483a95ccac903ba2caa94ecb7325370774578528f95e647ee0ee8b74a37f0b9c9214c8f878e0d1415c4c89991205ac647410da34e35ec0868dcea307077c5b650f587f64662738d125237d360e7388d8282074adc08183d91f9b0fec20a4fc987123e22081c1031a27077c5ba46dd87de1cd436e91fb250d302e1e88c0a8207040c95b4c0b8b7e43d2081c3d9251e17e47e58103252a0acc94a8d1307b23f2c94b929d0d721cbc3be88f711f220d441082fb843e0dfc605928682070f642fc8fcb251e4a7495c82fb02060fe49a192852536081c3978fc51f9a460c7e4410387b24ae417d8fcb253a4a5c12a82d30d720fbc08142fb83be0bea95cc1df1609040e3be88f910421ef415681030ddd349e824821f1a4d4ade0f581df16914ace8a7875ca53b077c59d529b83be2caa94bc1df1631052e0b7814aa52705e403481ca8fef0b9c1b985d307e61cd40b792870fee076a948c37307e649fa947c0f523754a368bc91b90c5e1dc28cfc145233d4a2e1038ba4a50b42b498b8770a3c31ae412a91e080fb117c03e52758a2a16ca258c1490961495e1f683f51831490e12a83cf0f61335e173837519ad48e625586b085fb205c3d882fd04f513261ef84c8a4670f7c1e35217826e16ca90ad12116cd1ade35b86f0a3db1ccc2b4875aa3af1a643558ba0a39f177c30e8ba10db21e428dec3df0d5e411448851ad8d4a41143b851ab85ce0c1a464c59f11911c4e28c8712a34b146409d4e919d2240d407e8e0c98271cbc60951a385ee0f1a36ec5cf0db903c617380f0a33f05245b350ed829e43b2069c03d01a5466e1798366a3330f5c20a40f18ec21cbc07851978e660d028bdc7410011459647a92eaa2c31c745b351558e1a1d1a8a9c683269133461ff8cd08e331c6438d85fea29b053c38e8308a277144429351218ad22ea288fd10d120934ee38682810e8d1ede38e8bc485f71a0c345918716bd0ace69d8baf07de2f2a13cc2fb04f102a615980a882970fbc39a91fd127104fe09f814b0f6d446e31c9106a22b0bcc1e35111808e18cc10c510780820862738c2451ce1440632a8c729cbf013c72f48298fda20a41824383a2022f4c1c18c00a2030dcc1bc8bdca1db44ec184504585260a3c739c0471ce53eee0238045064931a6397873318d13ebe3cb91529f2f0fe44014f658316071a5e0c3cb04f51b5636a8bc09eb30f2c13f4f4b801a057a783c3dd1ac21dda69cc0db1a713bf61ee801517620ca402583269d53008c00a80d09d27174c1bf85949cfb198c22c84969cf734e4020832496a3118c5a84e3798de1872711c6330c5e0caa6ddd32f057920ee41d88e89aff08040ff82ba9ac71fdc19d4d39864a358c10b46dd8e6a1e0a36bc6d70dba1872692cd39057934060228047065519fe69282be81f7171c3518858815302a433f40f781f6340407b80ff1c6d317e2bc8c5e9aeb32ac6114d73a19214ea6b8c5170b652e6610e8b989ad313bc19084ab2515359e6b18f65064932fe38a8cbe9ac70c9431e83289a67129427786c51a65358619386391905357601f815e9ab7171c351877681e30fac886883101e220f2698c3fb1a61356612a82788f370fec3cd93429aa3481c00692189a8f1e842094d458d720fcc88a89049a7f16fc69f4d43896e2d426a0c3f30d72) (q (ReplayFast.packedGroup 6 0x4f062338de8a77f1be44764be58b862f92476c5d711d94ef62eb85b2a77711c42338df29a130e5c68453b981221252687c6cd09d103f668780fca76f148c11153b59c9a000c137902ea76707a40f18aae985f2d840f08c2e90eb0d2c43a53b18c02182c35853af89260a729d6c4f526cd4eae1ec840ea72f41a41209030a70700ec21c52e58b8a4b925e3c29f178d4dfe0e180989deb012c77a52bf8bf2079495f4a7397164adc53981e1148522e628388b90c43079c0ee8b488867188428e84b708654b961ec92e49ce70c7473947db80d600fc3ed5379846e3f72083c481049900b60168106a6db0c0c766536b80760822945d28b17e94da6036822e9e9700647a55321819a0a42988c3d90ee14b963d1877297730f6c1e08bb8a5770dfc3af52a785b6102a8e8c3d90f4232c23c5c4010f15468e10380029fa71b642ef84e89fa30e1458844a78d2e129a7d1c3f525d521163b08255108a24127cfc07322e53a1e1fa81da9b07360c7434f65845a08ac3008f9e8a7f174429f4e7d87da4aea5cfc265173d1c4e17b87129c6f0f14072868307720a4a6bdc5c51f4529361e78a4c8b33176c2cc4d798b9e4b9266ac3ef264131161e78c4499870f3c9884c4980e2484a5d6c3e917592806303866c93a308d47fc47d5839e468a054c7a10152141a2fdc1e303d224822b3c54d27510d1e2ed92a6834b036400f815e81534e0c3c981a50dee1b4436586c50ace0e6c1cb83dd01524e1c09280eb01ce139c2018be9078a330c325812719160a0c8e840a9834a159c3c9839b0da20e5c95e85fb0df24e0c1a380eb09ca02a4201849b26da192c09384d9062d1da612382411b61192e2f081f88c830ecc1b345fb834a0d1c273938301ce1b1436586d10dee1e4c2b3839b03820e5c093840307ba17ec9c38be907820f141418cc3065917ee37b83dd0da21e4c20184e10d8a1b2c37c80a90bf603647ae8d5b084613445d845fb87ba005400980491af2011c5d885a50c8238da2b3c1a5272e0d1a268c1ef26d50d1e0929382802f005c00680d8834b1e841ee9383034a049c09280a301d613441cb81cd039605640bd8567094a1a8c7ae8d5b08460d1c64581ff140236ba2b3c2ed270604940758127014617841ee93750d4a4e1c0fc92d889a34e0c09280ed0f261e8409384d1094a1a8c7ae80cd01961c0431892af19f64cec3ea44d1a7060494075812707ba13442ed831111da159c352938725b1159e26881a52706049c09280a301da03640228049008e073466a8cc7261e3392268c7930f4206949c18127024a028c076840301d61d249b4933b09a21bec2fd80d917d20f14141864b0c5e1da418f8449038e159c0c5813706b21252325c3dd270e4e7c8e8859f11da322a2fdc011008a3d92268c701065e066c24e936c8623056432541a58f420f749c18127024a028c26881a505da0e5c9ba86a5270e1c041cb83dd05da4dec188858502f6312433643118bc20f74176937b0d4a1624242866323fe4e7c38f81f90d2906963c987a1270613449bc812501da049c051856307ba100c0d286830d4a0cbc2fd80e501b231bc8958015177a39f44e841a58f424e0c09280ed0f2613449bc856326760694188858513a34d9c14e84f513a131e66e782391fa527462e681ef03c617a45a68b3113a2229a624c5db0ca6194463c43118e021e4c20185e10b121214331866523fe4e7c38f831d062210d43ea81f918911f563a481ef03c62c3c57d8b4716620b0c399821f1fb506969c187a1024a03b407584d10e0206942ed858511da049409380a326761f5433686111916192c014804726ce0a7427a937e834b4e0c38087a1024a03b43c984030bc213440758127014616243a484850cc6199411691ff273e1c7c0f7936b034a07140fc8c8a834b062c0d2802700220bbc62480d889a312943518f5d0b8e216438088b7094a1c04245848523fe1342687cd0f1fbe08f46ed4d0f848e343a07ecdcb1fa208fc80440f981ee03f407c81051af535de2ed85588223045c0888d76a75301e423053a7802e003406853a584723fe29acd35908851a5630e82610d294e8e9c48e0ea7431804230539f87ba1dda9cec3bb07660c9a9cdc13302bd4e6611a82431b7d4e5e37c819d26a94e1e0fe9386a72b125c211843d0c394e4e7c28496a70b01cc9c2539187aa47929bfd37f0005374677281d31c9d36be6d78dd083cb17840f2538f8486000a9c6d1ff17c94e2e1ed820b19360c4c1925389a13a11a485e538784020a3a806c5b90b6e30a26e8d00d1ba209147b9464b8a2e192a9abc57b169d4d569aa9356a70b4cec3988e5aa7071e845c54d0982f6342263ccc790ac14dfe9bf82410486377a9c0ccf508823dc431d832aa6ff402c9becdcf047e3f4a9bdc62f0c660c9a9bcc5bb0b7216dc5ad5359809e4d620f2c5f903ca078c51151a78e5e2ce2189c3db062527e62dc85b713f128062b68575140135e6009801502330f745d88776821b04348d3810f023235e29aacd111b8608ec6f0514f8b7616dc51f4f5d8b8e1342178c2ef05e133966d793548c8b12dc311864485e30bc46724dc1a29e1d7a6d7cf5d1b8208d46d74f5d848608f47ae537787760cb29bacfbb01b14dce0658028a6e30bb41ff8362a6db4db414e536f8c723ef2325c2ef0c9532660398c98801f003c00680f2a6db) (ReplayFast.packedGroup 6 0x5742e68424884f0a9c37b808f131600744674425884a108c21386f702ba254c4c2896f108a229c88689051289109e37b815d12a6261415383d7114a023c21384ff053a33ec0f18874908b1bdc0ae842313aa21144bb442581ba023c212832092df1bdc450815c908b275415386f702ba16ec2dc913d12dd0a5e1fb8844804f0e548b640238b96241200ec2a7011e183c00e83f904ba192c63b401d804e007400a8023052d262e1fc913292bb2f3c1d44953854e023c35287a10e0524ce1ca8aec92031e5c8c54845872a396a0a9c153108a090411a8fe6908b403c11b8fd68c2b460498345fb87e62112267c2d91a590a9e2fd91d1054e108c30a84ce90eb262c4a986b912b9133e56985fa88471bdc46742a78bf6023c212938d0bf60a9c34186f7053a03949e285fb099e44942ed8588854f023c2128423054d17ee37b85fb084e023c21284e90bb627a414e46ef9b9e09046ef42af855e21d22fdc9d5084a1bdc0ae860f0c0e0054211802301b2240437785fa9203275448089330922049a4eac6f7197124ce04787a10e09240637b815d1202109421184950dee057404885fa8def023c476461988e60a721b2c003273231e2047c36502ba18642e1808f17ca1bdc9174921848608d46e14619811e0d940ae8c4f011e1b344ee836502ba24cc3078619084627c449085830b0e278c3a289d50e5a35242eb85c5224927769e489dd06ca0574212842723aa0d940ae808f002a008c4fc8127253e03624fcc60f0c320d940ae89331242160c3a280dd0d66070c0dc819d06d207844ae49dd8d9a023a4ebcf551ed608f46d34913897239521b2c9010bf6244c4fc8365141e172c35992ff11f622344bbc5e913ae158c4bb49d78bd2277414e49d593ae2752325c3991eb50d962fd86b303c6332c27a829d1202023c1b28425084602444bb8585092e1be409280dd0c964b0c4ae4ccb9226078c4b74a0f811e0d944a2c1e3131510461ea841092272514047c08f16fa023c0ae8a090c95185630786070c291bbe0488669092d18560488669141d08c616786f0811f08c404785d70b862f9434180e52249023e04781ed02b90b7616e86ee811f08c430786150dc24f2c3078607084a108c6e28ccb120205742eb85c30b0e199c489808f2249332e212842701da13ac2eb815d0c960fe466593aa9b8b10942138dc501da13ac2eb88ce9b8b109c2118f5d0d5e2b4a687c0910249332e0e18124846318543078ccb0bae1b8411891d903f108c630a860f1996175c68786e109ce16ac6e283df024a1e9c50082311eb537166658d0f09ce005401180d90245343e66585d71971332e30786150dc2109421384eb01da47ac89285c5197324040ae4ad3884e108c7548a1f8b8e134a480c1e303da2402507c4250846125a504c3fb0f2e452a4c2c1e3130927a62c493c4939b1e4c65c4365884a109c2ef8d0e82bb0d940ae89e8937716fc4d6c71d224525961ef86a50ee11f9e1ef87e6928b171c4b242338f2e0aca0aec945004e00540b2815d128a26ec119860f0c0e007400a8219045e26b488f8ec71d7208d475749ad8e3a28224cfc2071f9105760ae8faf143d05760ae83f9128a200c15949418d4a25020aec9ad128a26ec1c48607002a086430a860f0c320f643d08a170cd205747ad8f89040e267a0aec9bb0466009c00a8399264605744cf8eab19963b0412e823510ea3ada4d6c607002a251410c87790c1e007430c89cd24e21d1c39787a10cd2400c7e182352081251646783d5114a00743079327045e26b41cd83d50c32273410f894515da1d1a4a2c37f1fd21cbc99b8a1e846708cc4a2497fa54a1d7a4a2c94512fd10461ca841093fb0f549dc4233846607e24fbc33920c524661ee8328846724649df860f0c0e007400a861907b21e847cb8fcb135a273411993d1119a105c10c8a1f0e8e070c10f872f1fb63d9c1218dc4923327dc48c81df12fd27de30c86070c1e185450b801d07b227dc7e59143139a08cc33491b7135927de9e789fd12fe1864303860f0c2a285c9df8563027a1e5c50f8a09029e26ec1cd9327135a1b8435c89f70b0a02442e98a0f038a2414288872d02d22b4a4fbc6070c1e108c4fb8667085a429a9e7c97f027a44f44cf83d3279e44f44cf83d90c32181c3078615142e0e6c99393d115da26b450f876107e60b2412a93d30d061d9c1958329040a0b9498e53d3884e108c7ae513d884e108c35780cd22794f461cd8416a77f25fc09e8a09029e4efa9e7c9bb029e28229dfd3c513ee25fc9df93cd03be24629e6c09103994efe4dd839b03f14ee6176839506514ebe176839507ee0d8a4a2ca09028e2512887c32d03820c9a5e7d1810bd125de2128423277125962138423179d24ce9e593af277e17da490c921126607744b2492183ce0784490495d931625dc887895ca7974ebc30786070cd147ae00e801523d600aa9d7d3c5084a108c9d74ffd846a3ff28e4d3c5053928061fc91c893bb109450089dd08ce11c485953c5a78a4f2c50089dca7974f14238846708c6183c30384250cda42ca9e4c1e103d624024eec4250846421c235909293af275c21689dc919f17ec46753c588c6183c3038425278a19b485e53c588c6183c303866d27894f1e1eb88cca78b108c865846521392806231860f14014e269c4846f08ea421a9e1c5dd0b65)))) (q (q (ReplayFast.packedGroup 6 0x6041cd8325036a45fc20b87a10cd10cd60ff83350736242c4a4466b8c3616941fd83f70c221d1c08080f307f2006c012866b0736060448481ff03fa1cbc4aa892502d63c3411a8f1692ab07fc161821f124605ac78b49098e5e2422485c21f02d63c42484c1ff1fb63c8c10f816b124919ae30d85a507f60fdc3088747020219ac48443359216255419a8f1892ab0ce46b48fce921740546b48f2292131cbc1bf90148cd7169430d83fb07ee18443a3810103fe07f4397837f1fd208d47c8410181e616941fb8101132508fe0ff81fd1efe4de480b410187ee0fe44d282c307f6273c1d9861103fe006c30d820303fa1d1c11f866b064e0cb4080840d0736341c82685550e9e1cb44cd90390b02271a11fc3f70c360fec30887470c1207fc0fe8f531efa3dfc20681531ed619b411f87531b4a12447b949078dea3de2335c3f70c360fec308874707f2269416189cf03fe006c01281fd0cd608e411b89071a0e405c826904307361cb491e8181138e1224248855c920f0fdc1fc89a50c2218240ff81fd081a054c6e4866924d219b424887a520163f942f389c88cd7186c1fd83f70c221d1c30481ff03fa3f747ed840d02a63f3c33682450ea636dc2488fd482030ecc10181fd064e103482540f38b4a0fe41fb83fb01e626fc4d089cf136207fc0fe82c3043e081c7a940f38cd604042d283f900360084079899107ee182430d89071326242c16380df0e463a02483c5a50cd604043b083e1120e2424481872f06ee0b9c9218833250d241e30d85a507f60fdc30887470cd604041fc801b004203cc06f82cd0e5e3a0a080c5a507f2006c01080f3131a268c48383f707f226941fd86110c3607f43a3872f040e39e40808f7c8cd7174c4c885a507f20fdc1f0866b131a268c4d283cf05ce081c1b98307104a443488189a48cd7256491d866b12aa26da335c5d30ec216941fb83e1133a19ac98281fd132626a610382c31efd19ae2d283f707c2103498289930f420e24161866a933b266c8df89a892b316941fb88f512b226cc1d4877d136e313c4de49598b4a0fdc304861b12b21c8c972495991ea174c4ce81e3075225624cec99d1f9227224d4c99d03d2248a4cdc9c903d224aa4c8c9a913221c744cd49a98b4a1c5497283f907ee0fec4d58a0b0b9626a44aac1e312a926a61e7871d13523ae44e24a0b937e1c7450549ab943627244d58f55136d3f2612a83cf19a917ee17385fa9eab0f3c2e98eb984aa33522d2c0130402006c101802107b20f1c0158eb901b216947aa840f1f920e6c04c4fc9803600ac08d80e50d0616c47ae848310d91696100820307b20f1c2d280e50d061ddc304861b0e453f060fe81ff02a63ed630886090cd13eae6da823d1ed13d560fe81ff086936be0ff81fd1b5d3b560fe8fc09da707f47e24ec79b9208e47e74eb98026006c01080d1005525ee100820307ae4e1c02e83c68c4b1344312897a9d6f170c9174d8181ea3602758c1ff04063ed2757c4f7085a424a335c6110c1207fc0fe81531ed63f3c335823901223722712c9d71d7608d47584d8d9b1a389476d84731da53896234846d1da936366c78d8d08ca36426c0c6810d2307840f588fe8d0325840ef890c8b531e9c3ba41118d2204443c7859f0b521dd41db868082230ecc1de87750b461a02084c9e922ed03e639e878881ef03dc07c81111b0204247124eab952e1cbc5324ea9857e217c15c4e99a7124e8c9dd93c11bc539462ed8457244939360b783770e660fb488c44a785da0e5c194426584ca129a721c577085a16f42974e2787923f426e2c2c511c5346e68d878c9b4f1cf439b861c8c0f115c6bb44c184ba130415c91290c0e0a323c4c5dd0f1136663ca83dd0ee50a2636c86d30c390a161428289078d35a619b83331fb50cd679183351e21352688e9230802b028c02280149a673e649b784d49a37195c3ba867702cd346612e913307660a3a66cc62b0a3e4e0a665c6770cb2187265cc4d514a2000a654c5c30be9322e0b981770cf531ee2ef84ab0da613ba3a5c74b22ea1d1263cc63b0eed005600a8faa8d2b005434a4119802a046263bc01519512f9600a8c7a977b00546454bb1802a4d8a5d6c01523ad2e8600a91ce8daf005436b46d5802a1b525c8c0151a312b4e00a8d32941f00546b449f9802a2e424f8c0151a3503be00a80ee8b1f00542c749e9802a2e8242fc01510bd278e00a8bbc8d27005434949dd802a2ec24eac01525b1261600a8e2692ef00548f4496f802a476a21dc0150875059e00a81668c3b005430e4029802a00a2025c04b1cc11cc639883670455254e036924e928b195466c48ed88464b6c58248cf807a0262461c6010e8922868a983c690eb0f041db8324884b1094461884583c22c1237bd157000519ee00a80c726e5183e74c8d8b031e3662303c0150c72217a26cc01509b200aa2ecc011246915462a885d91c9a12dc72145d9897612f48484551a19a394425c909e89934d9c2a88b5e884f2c143458b72884b078c0f78afa8847078c0f48a9a83f30e5c33d415d87924b7a047c72d17590056047801511da057200ac5e1002a07e2153c7a70991086627f8bcf120900762ec8788802b109415389d507ae0fec20786f702ba109c4a9860f0c0e0054211801d225a22844c282190cd20b3c696809103864722212c4270dee) (ReplayFast.packedGroup 6 0x1b5a268c0130da910ee0098b90871b004c5694379802626ca15dc01313f10a16009899a81df004c077423f802627a2101c0131981080600989e283ff004c34941fd802627720fac01313a90606009889e82cf004c21d41018026059a079c0130c3900a6009802881270a1410b405d802619dc32b84e71ce100d68c784ea804b29b4010c1e11479004e0098021071a169200dc6e52079004e04981ff03fa054c01080350c22182400d80250cd219b402e86fb0df204047588d7f1a320f841fc83790302248c4bd801305aa1224248855d19ad024e0ff81fd02a600d430886090c3619a437c805d020235fc1fe874680bb07fc0fe8153006a184430486690df60084100809300260e3c1c48393124e017449740938c2e08fc13480f280270084009801b12f6024c07a81ff03fa054c30886090cda123c23180350cd21be437d8f6b2022402c8098a0b2011017688480f28043080c01a805d03fe07f401081530c22182447f8669123a1e7c0fa420380ba07fc0fe802102a61844304866d0122350202ec05d09a2189415d81ff03fa00840a980350c2218241018325064e04f438a86690cda1e843cf8793012225844ec89e5196627b45028d790aea277c2c28dae8c4b0f741d9891709a326d415d81ff03fa00840a986110c1219b4048838912f50aee340805d80ba03ca010c021006a3ed41c687dc847f350c3b589a6804307f40ff82bb1a8634b40db81c3047e0e5c348809103fe00d46a186110026080400d861b00423f5c69190371e42134419c90410e8e1e1c1ee8be489a3270c2bb89c485770e3431289eb05760b6430b42bb871a08fc1cb84d1006a270431289eb1142269c20081ff04020aec3c281fd1a5a3f5c82081b706723c82450c1ff236d18961c6823f072e134401a87990c491dae161861689a32704308861b13da1d1c397904109a207fc11a900289a307f47e1423f83fa07fc1c6823f006a350c30b82d913d60b0c4d384d1234226d4103839d07fa44ac3b589b51daa1c744ec44d1871a00d437c839d07fa35fa1c6c035081a245a11fc23f03fa0e347da805d1142265489c89b4871b08fc01a87a10f3e13444f2423f83fe07f4202823f1a5a0e347da423f880a00d411f87dd8f3e189211fc405038600d44928405250200d601a86110c12260201ac95901e600d448e890d19b2184430489370cda02442d2403599b2256448e80130036352404987dd047e06f401a4d498c22182449b866d19b2004c01280911a86057c01a4d4385aa185a6a0c38f12f533660ff81fd1a0e07fc66c82351a37090c6e34cd983fe07f47d54903847a36d23eec0f3121a0b54481437986f227041be892e806b3b240ff81fd1a0e08fc49b8fdd1efe1844304801b004a19b43ee8463092212248119039205a3364033864d10ae46cc01a845324ce3c94298904d036e4aa2686c3f32225335e4f6892f1436277a667c6cd0e0923fe48e88fe99670f9c1fa89ec991f3a6414e4a058b7616fc5024c4f84aa35022d5c3bf0b561e3a495c389244d0e36552862486f30de41c6892a97431b3465949d78b0e46524bdc1ff03fa275c4bd8ec6949f171c3bb4a1b8e5a4bac2b892b286b7082c63b435786b60d5c1e34a1785e64d4a2adc03f0fb600a4099855a8c27184c3584a0f85023ab2505c4b71a861b9493649f18c5e18b43b74187802200340c3434586a20d1409d44c1839e275471b42b9a72e000a112c3fd04ba0ae411283df098227540e7911489830f7c1fe825d1c6e0bd426049bb829e26ea4e7c039276d10ce238843282231e4c088402787ee009a4a9c49112a52726315936a938f174c74349bf8c66441a17ec3cf05f926f61fe8c8e85f70fac17d49b787b235ea4d9c5db141d26c62008d0c935f056c9c549ab82264d6234ac9f90d290bc61e182f0934b0ffc5d049a380263bf24d0c1ed256d26761f68cd693370ffc4f842658bba45f41328da693270fdc401499187b20fec4c6c7971a3624024a6c7931961185e4a6805d92b20f7c02e861692b30f7c4ac4987819a333a30bc2010406185c919494d81e626540f0894c924703cc4ca81e71245185e30886090c2e2606334893783fe3b4c485d043046a401230bcfc11f6a185c48581ff03fa34b40e188a10fae1892485c8a10b4b242c0f085a4921724dc4b0461783fe1844304866913023f044508617121622843d385c50c22182433481fd0746263411e8235130e36c24c6c1fd03fe3d7c2e281ff1242261e0e1919493032284492c7950c49242e1fe86e11302400448589249303185c30886e103fa08d47df8925053e0b7c4d7497b83fe07f44eb8235048636e2450c6110c1207fc0fe88a10cd2245c2068152922f25ec07948a187b2080410188a1122e47641fd8981130e078c90f8a1a93030fec1fb86170c221b84304861b0e8e19a44c0872f21f926064d286b921f1245e4c086170c22182430d81e3243e285a0fac1f5122d25663529386820307fc100810092830f7c4a0491d923a07b4527495588ae35224a7c5812329252621485b2924b27ac4d386b913d9247690f87a31b01242e0f0894f13021ae44c34909a6124bfa080c401020119ae27b829c80bb01749c345a583ce247219ac5810bed040636782ba81e7040407985a507f20fdc1fd83b30c22182400d80250c36080c0fe87470cd626844d882c3066a)) (q (ReplayFast.packedGroup 6 0x40a309c6050c25126624c8c8e932b174c9484267847e0eb2098c01f0262099a4c8cae718be2baa4b8c52703d625c24c6c57713171c743af497f8aee1c744bf49898032118213cc81707920f9412a827924851c3e38781370a35260e355869901e51a2634486f2930330fc3978bfe92fb31ac3978c1492db09744b6497b8b0e4b8a4bac37b10d525c60ef8b4692db1b7c4d8898a92d71ecc44e4969a34e2dc24b1c3890ebd256658b821f16710346068895892b70eac6864719813a4d720c4c1890e3104fe0c4813e80170624005489d831222723a6c1890e9917fe0c485fe8f6706243d9495996f24b2c8ad4957893e135a4a5c42b0a49250e637874a8dfb07b4293c6fd0a4e250c571934d25ca2a4c53187151d25250e51581dd148124de89a8a248dfb29c40f08a408a4f2a3c0f18a4088431abc42c441f92ca1a9468a871f0576187433186fc8837083419342e38e2a24620c4c2e303c6062420d895913cd106e0c48a0705c6062420f8943028e16fc20d8421126e221c2bc8526926f06244ab89371439107e17185bf129606244ab8a1d0ec2108420f83f71396174c397884319c5252e0c4894b225a26e24a5c2e30b7e06244ab8a1d0e3a053c4a549578312281c4ac89e707b20fec3cb841312b6250c1cd83991372255c4e5495b83ba0b8a3c7c3ff0e721e422d5c515190d080e3c785ab0766080c2d986790ee9255e17185bf07a20b9c38e8377029e4aac4ab46c387be1cf433d81fd0d5608345c941118d8604424acc1e105c5255e171841b0842053c296495188ae129467c42e383120b8c4be494b883610847d289378842107c3b0893685c70b8c2ba8970923f117c6bb46938122049a2dac0a3038e32b401e80288b3b021c0e3452f84aa3432227c74119a213742b042e3831225f44a582e2883b1acc07688d685c725a44b183d9031225f417185cb0ec2108420f841d0f42260c42188fb03d2008c1d4891f12a24cd44ad441d87b206244be82e30b961d84210841f108623ec51281e9123e3f2c397895a85c70b8c4ba818912fa106c210841d083e26242ee85cd12d2258c1fd844f0f2e1e344b881e9123e14bc2ce888b0a4a4d0c38e89568a5f35542a58d64889f16d434942e392b20b8c227898885c725a44b182e30a5e05bc8f0895a8a5f25a44b18959031225f42e482e30a5e1e5c5768d650376339a4b4c18903de25f24b0c5df0d2525660c4897d129716dc4b842e385c6247a4a3c715122124a6037918e924f087c1a042e3831207a44be4189a4760b8c5be89ef07ea24a44f08189124e274a2f9c5d70be5113e3b08421083a107c2e7872d089d24a649485d512d524a63d18928926b1e8c65449318f463ada494c2e31252160c49881dd12c524a62ea893a8a5f108420e852e85c72df44a582e30b8a24a44ff83e9124e27ec49a919492532df44a392030ac607844c4892912e9251e0f392030b06078448f493585c6160c49a81f112d924fe0249116924f15bc493493b8b8a17c2437c57705390b8e437893f253224ec43782e3154a2882171c9470b8a0b8a4a3c86f127f07844c1493b9276160c437893f03ce251a49fc5d5244524ee2b1886f12522a9450849378ba621e246cc443088200349d0486f91b221bc2de85c503ce465449d85630b0624a4501486f91b2174c3b084af0312106c210841d083e21e4437893f053a11e42b189369297062414e493f831219aa46cc1e1095e24dc2b181890836108420e841f12d2262427b81e7123e160c4b889750b7a174423c879510de21e46b78f011a99211e42388d8926f24dc49f85d303c22a444c4493f9522062420d8421083a107c0f0896912e2262427b85bd0ec221e4437857708f124de0f0896c925f17144a74851912e2142496ccfb0df2126a494c3e9124f108420e872d25d6173c6b9476385da0e5c3b149259082459248bc5a10c0d14be48b88930a7906262e28188823f024408f4189a32a158c2c08587031216042b1841b0842249c3d6892503ce24a4297892d02ce258c2df81470a4d24b620d89ef25ca1c5469f89888a5f1744297914111ee3e8a494c581124e1eb449285630ba214bc0f3914111ee276c0b38fa31419249650189291249249e2c085631126249c2c8852f140624a62df8974924f160449385d30ba22df450949279126158c210841f0a5e280c492888710f21d84509816703ce2782492c56308361084293814712e914be210841d02da14f20c4c421083a24fc49d85d10a5e224c29d853f0e4a1cb4496894b0f2a0622297c52f0b7e247a297c4210b8a1eb420d89170a4a1d8438a871d12963664494452b8a56164c29749239ffa3eda48ec283062d24661768918922f107c2108840921b1a5c07948d58de2235497f48ff86f60e041bb8ac4914301d4457489f8b8a1dda34fd3ad0539119e033846724ce497c34f47dd8086123c8e947b587964a9a3c3c6cd0d4a1c0a34ac3fb07b2171c34a476b847a090c7b34187830e39aa36bc40122651b562eb87b48ab7046c68240138026156a112c0130449130600984c08d2b004c4c6469380262642132c01304c9005600980148213004c08446918026322a340c01319950a2600982888cf7004c6d34625802619ea30ec0130d29046600981188c37004c9ca461780262ef2308c013176118260098bac8b4b004c4d244e78026) (q (ReplayFast.packedGroup 6 0xfc457882c904aa177c3cb8aed12020acc1ca86b326722b3a665c8a109dd330e3968aaa89c71944271420184021dd2492c7610a222492660cacf15d632248cb42678f26099a659c569227532b6176832c993f1e8c8ec4c99942e33ea648c6ed097608c25ccc42d20a515662ac855d0a2a47e46924313862641124ccc3df0d5618bc3bb43bf8982003412e83bf0982266495a49d5a126432c23a8e0292cf09741fe89d485f70b3c17d437d86fa259c5df41098f260444218860102112a4e1ff879117320db239cc739047e080454946c98d922c940a48b5a8d9305140a38bec82131b2408441a5808a069237fc849103a4882133c1110d9e29f4133859f0d3a27c437f4c8f85863562645c3bd235912c62588c36990f0e544024c4f889614ea421d2d1108531361ea81850bb20bb41ca8d3889631c742584c1d84c631ba1dbc3c1076e0ca25e6d2092336058a4dec3f7137a4eaa5d8cc4d11592eb63658704953f001c09248c781d6321a388c0ed0da20c844638711057929c65e686f397621bcc7d785068de7141c37981e4944f4ec421b46f397620f6451381e303d217845d68aaf0ec20fd427d8a7111da1a2c07686f315420ea462688f88de703948f2836f20fe26f454f82530de630744694a7189f6078c2dc80ed044a29c2513cbb1189e289a643c0890249289e7cb8a2698df0ff48ef4c6b8f2627ea62fc0ed0bb64be4091812517fb12b45fe4c4f976203b436881250246309c53588ce870f0e1c9134c4d8f7a1bca613c0ed1955307e07686d11b751bce16c86f2983b209c40b82d905fa330a5f4cc9f17d21a0c35580e5183a31bc0fa80e91d513056076822497cf1b445f38bff824604945fec03d01b12f360f48bcc97632ec4504850697f749fc14e4bbf87d62efa5fcc2c91a192efe10f8bbe976307a45d88bcd83c62a9a5d8d1af176207a45d681e3155e13ec99288fb111a2eb42e5930715512ec65d891ae977b078c54f4bb183d2141c3d0841710060ef414785e111da200c1fb87a103c62ec4550428f8f420f644b286a5052639cc1474bb184560b0c60f4bad83c62ac23bdc5cb179e1dea5c9cd150e3e0aec381437d86fa249a5c8c3f30ec246fa5bcc3bd10051a863508c26969f196c648420f83ea260c149829104c225dc10780f295c71e5c87a4ad396c213fc5a749a787de269a0c3c1b7030d024e31c809282af00e40ab46d98f261b6252ed25114b91ffe37587fe958b0b2462747878f261e1a4ecc3df13b12b0e241921c8ab701a42ad471193321c424e7c627139d280e7ad825d07f238dc1eb8a0294570f7c352877692ab32ac515865712a925ae3c9811107ba10c40fe85a10ee21a74100867b190d23fe2ed88fe88630f740fe8772885f10c4217896a889f115c436844e957b0b1455e4a9387ba1c843b84a8f885a11f2538caa12416257239bc3cb1b891b6691687370db125762e5895c94c71cbc5654a5da4221a02524c041007e21d466d4a418456176c27887d906a21582082c105000519f632b867c9457115c4368a2a947733d4524828e9457115c2ed8cab13be447433e4743845a4af432a86fe8e771c1438183210c5a115c22e866c86931cec3a1834893a31d1c8aa8c4c8dc305e430346778cee193c37a86e0820b274481840ff9d2203fc08b81051b0d0bfe17f936c8f0b17743c2856094070c5c14643498692280a514c59f24a928861e0813b12ed28762ee8cd0942f126c24a86312371278e28a89e29417115c436844f1415284e1d0840e9423067464c46718c0a19c2506c5db19a21d046854367878209841b3873b01e5113e2ed89df064213ac88e8561089e1d0c33e4a0b8bb60c8488e92530ac1277e22b88bc82fb05f450b4923924640da4eec9dd26fa091c4ef4237800641a411b8ff8940f40c486a87ff8dce435a3f1c1cf0ffd08ae6d6933b257a08ac5ca87e2940b34b44908db093bf08ec6df467d8cfa1b8234dd2510dc21a6c4ef4a03994603ca36cc1110cf603cc36487888c0f161430340f98db203e24ffcbfd17f610b45fc49fb8bba29f24d5c4410c7626aa4fcc457199927be21584d493db171c08c44d189a209924f5c5bb0b6e2d1207fd0351d0a03fc6ec49e98086454226ec4dd1e11279e38e8a3493cb073c6b849e3894a13a4339828889e713cc51f8a29028a29724f0c49b092a18c422449df84c20a4a4eecddf1fc608f480548ffa23a158217bc2f726a5113e2ee844e8723277447f839082ff05fc0be802887230e441c28ac293bb23fc565838b17991a6e356869b01e5276e130829493730d642b041f982f607e20bcc17913712766352912893ab0bcc91949d387362bb24e1c5e114e628240f181ed0bc229cc95f8a4713863d6c993864b06de28d451b83a90e5e23dc3dd89d50eb1270e0f181ed148e178495f8a7313a628d41cd92e7148a28cc99288f90f7a1ae416788d509f613fc3768a3d14761a0c2e385851ca2270c42c49d383c607b45198a470bc229cc4e992be93ab1c7451f49d38b9a078c1eb9291114a28da4a3c9471479272e39782fa938b0dfc9774573853a13fc2b949c3a526481a4e0c4f50ae526e60ba8028936b0e2492649b38e3a26c61d4872f06ee458a30ac6150045269e39791fd0751256e35c82d112b621aa4d2cd1b1ed11bf64b887a30a4e1bf48c1499b90ea49cc195410383da) (ReplayFast.packedGroup 6 0x1cfc61d80e516922b743638bdd07ba0e5c176874b24f2163c13181fd26f64dd46b08e548d8f4d2c40c888b137630d2250cc43094230045c78c4117660b243458b4915ba0f4c97e8815102e207441888d30c530fac620855924fe1c943998c230b6b0dec61d44a1971e31045d982c90d160ffc1f885df16922b742e083d325fa205440c881b102e1fd43dd87bf11a6075493f86ed027a308c3598091143a1e44093812518761c9406e80a30ba203640ed801102d216d40e2856306de1d721d5c3e703c2057459542f583c22c6213ec087005108962d8827d044a092e0f08b74844b4b84125420f8e6614fc2b48891259103a6200825d07be089407484c112ce0bd410782270db61b5a03ec0eb00f9092e0f0824a86f702442c284570d8e326219dc58513f1092e1a083ab16760dec58c82d104d203d42ef833b1656087c0188b6d0456092c048858508ae331c24d8a170c621282125cb6716aa08264d5866f085a3faa018c21f02de1ccc4938837107220c440787f911be092c1278e7d0eba1d6401880e30ade18a410487fb01090cee59d837b16320b441f282f907920b9c3428849109e20c44078e4d16da2cec58c839d0456087c19d8fe7049e05a465e866e87570ffc58c85df075638bc142878d16da34543928b2b16ce0f2434292a522410eae2ef8b1905a2250c59583970ec62d9c5b68a0b0e4a0e3c2b485d107ca1d7446f88e9103a224442992f711c605a41d581d71a6e4dc2505c3ff22da396c5a7879092872c641e483850d0a21343dd8b670e3a250c5b6817b0ebe26342b18b55141a282a4a1c71d0ad21d7a435c725242909f613e85b183c22dca294c3850f6909f6294834103c22dd458280090dbe177c200827d07ce21aa13ec68b05b603b4425884f102e1ef493f8b55023e32ac63e84ef015a16c413e8f59040e094c59583dd128521ae1e58aa28a5307842948b74897f13dc25f4685870a21aa294c3410a522cec58c8425084e177c16d83cb07ce0dec43588491096213c3fa881d102e1ef497e927f015a2d54048811f01ba488473e86b316da115c2c28cfb220a125424d86c70c6219ea294c425084e2c6412a85290d0a2caa294c2db0ec60f74176839716da2d9c2de85690a222b7c40b852919de2f0256fc3cb07ce212c55146b582b2056c0144529902e1eb45e08cbf0a511a1612a82db07ce0e143da884b102e081c5e0443b8da610ec144867b0b55097e12f80aa8ceb16140488cc6894333ec882867b0d8d096e25086b50d0a096c33a4add971e02ec5a44ad997ba094c1ee8c6e85a70b4c6864ad782de2a8256ac6b913952b362e2925a9593115c8ff894e956b174c7e64341868248ec01a4aad85962e5a01ac035154a0d02551c2d525b912d63978acc806b0d0425a803494c71eb44dd48f1a5d623c465944b5896a0c624e2cfa30e5a15bc438c8f70f761d5a25ac4b51575210e2e885690a22210a25ac9c515aa2df456f85d307ea2a8c2e085c5232a158c25a8abf01da0894556812514c60a7403f8a2509ee23dc4388a8f15ad12d62e2919516fa2b7c2e983f5154617041ef93250d7223d447c87ad0f7a2ad4341889f0e2a12d414e84f7046112d62b18adf125e2b5c56c8511096a166255ac2cf188e2b7a4e2cb7d156a27442e280ed232a08942b189c506f60784558872f2566289255acab50d0607842e291950ac60f7c44f871515624c9447b87bb071e1d7a55ac1e105a2311c55849d183c22a724e2c1e1154115ae0eb856a806b2b7418c8035157516662de8924806b0d044e28ac913a22afc2e983f5156a1a2c1a085c50bae46540768aa30b822ab4072812317fe005c0538599006a13ba556c5630bae253c56c8ad70e5a4bac288892511ee127c8a08c4f09d527464e881e10b8a27141e582db0d160e3c1f48b1108162aac556884e95932b2456ecad503c22a9a564cac913892af65728abd15b92b9616882c915692b265648abb0d1628b2564cabb264a23e43de8a2d0d720b243764abb95ba07845574aad8f7a253c5fd4a2d956a27460f08a9a938b2df42fccadf03c22ac21a0c341257d0a8617387f705421b722acc37f043e249c4e281d7192d0d0645c83410f42200c20b83bd051e2aec45c83411f2e2b0416188b906822824579880307ee2b3c3978abb0ba60f847cb8ac10ab22b242fc89d113961e0a4e8cabb15ca22e41a087a1155a02ec7cb8ac110060fdc567821f14122bcc39783d90d6608ac382873b1fb638cc3288c7501ce263c4e845f995d22bac6448c4d0b163c7a2acc8b906822824579880307ee2b3c3978f97158209542e987610f420f8457283cf17220b9c47a883d0f0620543598703155a1a0c99f43bf906a41c21a0c5f9117224045168f5b06de4a5412e83f925c203b4579920114020fd4359821d25fe23dc41a87bb044a2b3c660872f06821d742ed833d02d2158c1728559077e48ca516cac1199a2bcc57886b9264a23e43de823115ca2bc45608ccd15e622e499288f90f7a2ab435c82cf0dda12ec4e58acf20fe28b456449cb91f2208447b8835139528b647a87eb1459333645c8ae3120128b66058ae8920324042fcc5f91459240648080ed117224041ec8af115ca2aec34580e507f2048c5ff8017014a26f433f490195762bc45608ae50d1622e455683d301764bf440a910d103a24049928af29203)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21249748cd5081623dc14d83be84f708fc250863d2351050e1a08009016607840a1426b8e5a458c6704143870a2c641e486a502861e1c5ba82cb11c6212488692ff0d661c0a0a1c38507921e4c5ba82cb155a238c5b68849109a05ec88687bb07564bfa09fd0ff029e20a2059c845001204fc05981e1167609ac1f183cb0e5e050a135ccb516e9040608883ad14fa167c08042498e5e0fa41e485d3144a335447a88fd104e214c205916104d5085616a820718a608547b540b38682002409f81e1079a0f9c17a8b050ba602cc5958b6702a22db43968fa30a2215a447b91410a7603b4368880a82a307e4392814387ca2892059c2f512f22c141e683e707fa0e142ff8b6d02f60b5455188491096213c3fa910d102e209c4078a250e4a1cac3938b67040e0cc438e932d149a0c1c0a8814301660ebc172827b06da1a34343821d0e9a227412487df0f66265c02a89c68bff0b5471342f584ce2dd209fc13f05e90f963f88aa2827f00241f281e1160a2cec09f824b192a1cbc39b8849221a28922a0cc690e9234aa1f2c1e10682002409f8541160a0d045ba83e51655167607386b487cb2d9c1cb85d307960f945568b6d02f60e3c5518849221a1e0451286b30e4a29ac19d836916aa4e048b98b988a832c142a08b748a3b174c1f283850e6e2124426910d0f7614722a0c5d3058a0f241f283850e6e2c44424884d16da44343dd817b0a3b1e041d5c6b306762d544c68b6684071e4c2ef922d08f62324190865d04050dc61e5825516760dc41d58b6d0f260a8c1d984278f261b3436c8d350d3a1dc21d5c2e702de1ccc2e88e4d258220cc41c80dd0d9a1ec444b832105d3166c2a0413f85ea273409f8189108a03e40f08b3b192a2d9c5b6873710a214fa07cc79301f106260f08b2a827f273463883cd0f260be40f0842516760b1412a837105ce238c424883d043e081c68b8f6519fd03e607c896a821304443c9810924561cfc39c400980121322074c13f0bfe06241748306806303ac014400980120d0401883ab084e03a2287c0c903ea05942ce44b384ba44a4146911b0239109e2e9825d07be1de43d38c1518021cbc1bf8a250b2a23dc38a87bb0ee21d743558c351a3a14748559289215d03a65d983ab169217041ef8c41264a23e43de88f50f5a23ec2e982cf0d721de43b087a7139608c448480e9180213dc341884118461dc42878715186a210c61d817b0c0d0eae1d58c41171e0b643458b4915ba0f4c48486b301da12cc13f8427075e30041bf872f186a052c5128c3b11ea309c43d84bf184512ce34582d912121acc40a8817221a234c7d1927f1aea30ea213c0e505b24d2c56c827e87571de45c78c4117661ae416f437b840e3de216fcc4105b21e9c922920f209100c600483410b6200c43bc87a705be410c33780ed1a1d03a646a84b30dd900c61c787790f4e03a4018422d96322cec112c6b9023f272c3be40e985be0f7c2e981e116321ae499289cb11f223f446a8b3b0f7a214c27b86ed0756256c14e84b7072e345417680dd023e41647dd8448806316c4074803084131d9c6b040e9871e0f3416f83e908162124427910d0f7a4bfc35981e1084e03a2018c1e10ef21e9c58c84250062483c92240e985be0e3c588927f16da309c5aa40318d720b448244009844a0d040048c4325c22ecc0748c010062087c116839d186a18a42da8c3b04560dec1048c228b6b1ccc2da4629986a4b845d987250fb216d461d83110c52032406281f502f2021c03e462988021cf408c85a10cf6083439083df04be2ee4361910f0366247c35a45b586fe05bc29f913f124d08b6600837f1766087c3148601045a16d47f38c530cde18c433a4295a2ba3932018c2250682002462192e1176603a46008269188203d435582cf06fe0a5431486c70e821b5c11580308e830dfc62082cf01ea19bc1bd8031806230ea36bd2e1188246dc5d946c798822ecc167821f0fb24a247eb462998020dfc5d9821f0c5216d411588bf18761ccc83c45b586fe3fa47f387330b6a19ba314cb9525123f9a14acc0125c22ecc3418295169230041bf82e7186a106e1e8914c852b310416788251056207441887bd0c51083e1e88c0b0e3a43b2074c0e90bbe083c3418401052a0e5c20d429581d230d45d983f116922f741c48295181612843f68c3b0f761d041bd898d18450a5614a8c348b1f30ec250cc0b0fe626ea14acbdd071231045d985df16921c740a782cf07a20ffc14a87910d66324446888d3103a209c3d6830913760ebc1728c3b02f62a4a14ac71d0e4a1d043ac8c3b14c62382107c5df01d20ffc1ef820f072e0bb414a80051946106e50582ed07be1cfc11f81fd08350a563048a0a841f2d245ee820f015a30d46208c0b0fde1fb443e888b097e26ec6118c3b0e820dea107cbdd01d231041078295186910061308cc8852b2f741c48b4907be053c38e840109420a0414a91711ddd0a561ff92d303663d5c0e081bd045e0a541e0836d0e824ab461d856926b512863bb8ef321e616840d981c10cde181c69790ea880341f4839828122e1083e2ef80e917660ffc3558609050a1e443b39179186a1c749314009988612846208b8f00122b74600868b0dbe0b641bf820f1876309c6118c3524fe211c25f420f9802083c61a4009880231045c7868b0bbe1b7c004917b0f1e) (ReplayFast.packedGroup 6 0xefa343cd230b8e1aa41dfc0ed0bb60efa342c2d9159e0fd42e9872f0b2a1dfc38a88f9273e1ef434186ed0d661a060768dba88634a3c4768901086217ec34582d90e5e1a045138cdf006d1a0681d90412762184c3a34413849e104c4768a09251e0b6433a8ac1044a2b3a33ac5fb044a46c230ec2cf11a917ee0ee8b3a882723b412783d904a20e5417683f7082608242fd85c710b20e5417683f70196359c69c815f275e006439845fb849e0f641288597072a0bb41fb841304122404218868b072641ca2cbc39505da4dec33488bf0ca2009a128c8ed049e165c12892b90b8e0f649808207264619bc2d5c0ed1ca22a7a2cbc5ab11d90dd61ba85968b57093c12885c707b24c0495c8a09251e17ec16c82072646483c2d58f788bf72b0416c820726461ae49078f788b571ae48d8425184a223b2131c57913150946127825107b2479413183a08a7b317460785d319a9098e127825112020f64218868b01da098a218c1dd16bd098e07289bd04c62ffa128c25111d90ba658c8b2b16ea301c59d4251920207741288b1916ea0b2429e42df902e234c37642518466093e12782510cea06340048151171e0f8c16c8430849f054416f8c011766094433a818d0012093c35986b91886177c21d84a509de30ec06e83ab1869093e0a882df18022e3c5d982c904a219d40c680090b8e087c5df881f101a0dfc127807f024a4cec7ec8fd7237245e4390939e85bf094433a818d0012054416f82ed072e2ecc1ee85c70d661ae462185df094a18741ff879109de082467888590d224dc216fc15117660fc433a818d00122d241288c350b7e0bb41cb8b8f04aa0b241ee83d30b8e3c1c16f87150ec630ec2e885110ad20a2440a8887224604f40e98c09100909460a8825117ba2e3c33a818d001216ac5a483d30d6603b446b8c3b0712081c1748c348b5716ac0a88c4317ba2e3c5a492ff11ea209c61a814f266116ae12885ab0ce90ba60a7871d256226ea128c151171e2ecc5ee8b4907a60ba462185d304a217ec600425182a22ecc1748c430d72174c5c78255059219d40c680090b8e129434085db13ca0942340c675031a00240a88bb305d2310c5c78255059230ec35c85d30e5a1e9c68680dd03ae1a0434881228d033d443608f4e85d305445d98b8f17ba19d40c680090d022f7460082e707e209545a483d30b8e177c252838305d230ec13989e5186a03ac312814f0b7e1c7420d9159104a20b4215883d10fe166c29642e985ce0fc42e8816f25821ccc72680dd106620e49129243112e0ba2340c675031a0024340817b1c5e28742ee85c7094a09cc4f280eb09ca18944f187848d03054461d8b49171e1f0461a467b87a64d0233ac1510c422b6a1bdc2d906f5198e2b8826a8c7b174c2ca871d174510c62e383dd18861e9c26887730d061a5c38a890908621acc07684a5170631f461d89c5184518a60b4813d0b6339ec0e245ab831a0f8c00445a9a01e401c7b5459787162f4a29ecb1916be1ae4693425184a234321becb3b163205ac1be41518b6205442028424877f129446b85b30a2a139a0a8c3bf02a113461ee85a8883b1294268440b93763bdc20d43cd8ade1d72144c3ff103a2244155821d26e233148b6425181ba0aa20a8c40500120b6c1e683e704a20a240f088b916ea174c29e841d11fa214c205859707ce054464a459783c20f9c2948b2a883b10743c0453d83c20b6c1e68b6d172e2dd2144c251080a00242e382db051207845ba8b190ba61ae412a8d0d01ba12942ed84d193ca0aa62ed88d7244a297422f86288513094416d81e116ea2db458c85d30d7209544828d0d11ee075c8a08b8716cd09462028009079a09441f181e116320a2421d8b2a85130784144825507ce0b6c2688b3b05ce101445c81e107ce25d4424884d0fea207441e87bb055a0aa42cb86b303b605a419c833b16ce0a742bb8ba889a30b6c50e86b30dfe1a12132c2650d2e1aa4268867b0e3e16aa132c5c7273e2e7c4f687210db6099221dc3dd0bba171c252827313ca039c0758625005221642698673009a1a5c027843b0cf61e243c8876726ed0a2606e82738bba171c25292a1244a279463d845f0c4a135c33982890cf6145413993c284a30f9c202800903c22db42e88251167605bc64a87330f6a212444892f716cd09461f181e116da101445c83e705b60f3458c825504a22cac1cb8b670a2215a429e884925b914f61ff85d10fea2074448853d055234f40ed453d8ba203740eb853d0896177c9124251870a078458c83ff16da0f9c16d83cd0d0a2124427884d103a203c3dd825124421acc2ef886b0f21094606e8207024a01fc12843e38bbe03b41f146358a321a02042c463010918a631288588c3b1dcc3ba863505090f9635489ec87c71b7c95043bf880a18820a1c009016603c40a143af81d604820a1c1e106822cac58c86a502862e4c4b243ab8a7e462473e414396ce1e4c5ba8143167632543978a2511ee45043dd853f16da0eac38a875887572d9c51585a305ea2d542bb875c85eb02442c284571259050e35282ed072e26bc0a1429b812232720a1cb6707be1a940a187210e3e112430e82bb0e02198c1c78b55059610b48044143864e0e3c7c282cb2012404425b900a81e302cc004814303c20be41c1878718e20f2459d8b1916ea0b9c078872f0ba6)) (q (ReplayFast.packedGroup 6 0x60647c882111ee20d41f682c30ab1056e07880e901f230ec61a8151875603740a841018202197c15e41518d9a080a08fc0350c4203a40a88bb307fa047a0a8cb49068203c461a83d301d2042462183dd05320e5c1fa85d305da30b40c08c3b062205ec2d8813d02b605443f4910d25fe1dfc359872514d60da472d802909e20ef405580a719f10606616872d19c223d447b87eb2282054431492f6806b00d40c6824e81e307640788b8503022e8c07487a107b2450c5bd8a09174e200c1f088a517121cbc20b836f043e0b9c19e8833104e106c582418181e2109208fc0ed17cd03c60ec80e901e21e841ec841723a2200c8a18a09114a0dbc1f0811f17a62cac5f88bab17ee1cbc10f82c303021a0c98887431a763f6a0c0c2c304aa02ec1e9827f04ae205209fcfdd172a413208fc11f027e06045e18baf178a02ec0c4c2e7041d06060c082e717221cbc41992ee8303303c99e8c10827f0f3c60c8c6518ba0b9c103813e823f2cec5ba8995163103c608f83cf01e20e0c0c08189186a310c5a48c010e3a053c173872f126e0c220c4c18101e207841c18b3b04922dd20c0c0f1070603a43c98181031230d45d98b49180227ec173840b187506260c080f103c203a43c98383163227ec1d6839d042906061e780f1070603a412a8181186a2d24600871d0b7e053c1f682e70612083c412882d015a2b7441e887f185a166c29686a313dd06060f083e706e103c6078811f83122f72078c0f103b203a408f86a30302092c61a8b490e3a053c996882d10fe1efc60580ad09aa049c21580910a5615dc611424b83c2092c1c283e7079e2d9c58c85ff0e3a0ff45b6817b040e0b5455188491096443440b882725fe28941838a4d0d661c9417280ad0e020db426a927d024d06061338b1903c22eca08fc18d049e30d4616933d169103c612c811f0532076407482330ec203c42e386a319621dbc1da83b30e2a0a047b08279186a2d240a785d3057e30ec0c080ad2666302a0c0c17b194a135426b81810b5a0db42788560857f16fc25089bb0a2202b4443895710f109e61628e2704ea05ec0f0851c84eb07845b640f1823e03c40ec4259823e076407483f101e2171c1198259186a2d2438e85bf029e35e461d80fb015a302c3f4910d25fe1acc53584a50bb609b64f2862484b30b143b086a30b8e0f3c0f08b67070a2c4438e84a501f64bec39b8b6d05ea02b4215884b16aa09e43d685770a5508ce1258c4281e30a640c680f1046605ec1278c35185a2d2438e90ff029e1fa43f6910d11164bfc359833b1c86308a127c0b3099103c626480f1186a2d2456e858e8467310c0598c5c83b323b40ec80e9117247441ec87a11a624a3c95c83ef0ec20d041e791430e5e46c412a82328443264411041d981d222e48e8834103b217ea110c58b182632247a141d981d2264c45c403583ce00d20a8cb4915ba17040ea411f939a03a608f826d182e07646368151188203a4127872f264e2f245d282c30442289212bc81d10621562110cc1718da1cbc5e483f311ee23e441a88210ab103a608f8bf503b231b45d2928b04da305c17383ef0e5e0e241e78a150ba6289466a88f511ee096412b8827106a0c1c182833f067a1c6c031822101d22dca136c11f02a23104127825387b22292128c71d04d5093e08f929c84670b9c98a899c83b3047c0a88c4116e60fec3cb81d926864a6a0ecc11f02a208cc620411f849e047c50481d9174e0f6412888a517124c9c5c291e506de18f2116c651086d07660ec86b3049e047c1ec8251114a1a020ecc22d049e047c1ec91e506de282412888a5264e03b408e825303b2343c33741d985b24c8c7ba903b1cfe2f4c13a868b04da076429e85950e2a293a129c2d90d2d08b6127811f14120f6412888a5264e08b43598bf718320b9c10383cf05b20fe407682df023a0afc341925719da094c98e422d97ee08b416fcbf7040e0b64076811d26463ddc337868b0b56317208ed22914f60472116d31706f645e4991411f84a2093c1ec811f07362bb47c1840f077616a41168baf17964c341bf872f201e40549bd9288845b093c128811f07362bb47c182c905d21ae41ec8417081e0eec104822d05be293c39085c7044a216406580c71ace4abc46386b485d3306467e837f19750b7e209843105be19ea112c4a51eb9047e128824f023e0e6450485a9049e2824128811f07320dbc1128bcb175e1edc5d54225849e2824128811f07320b241748bd3044a2fda174c3cf049e094408f839914120954164836f05d20b9c10f83b10a8208ac68142e9849e094408f83991412095410383cf0592306435c932505d2242447a85c7094a1a0c40b932b09ad047e128824f07b22bb4452811f0b532dec5d382cf0d85047e08f8bab0d0e081c98685a8823f0b2436b86b90d8e047c5e946d797ee1b1e1c482070b511b0e5bd822517110ba612a82e907a614f434580bb156914f629e8bf08d3b171c42c46978d062422346c0dd07551a1e5d58377175d1a161078bc48863104c3458b7b023e2e22209cbc3023e303a128c251049e0f6407a841323ca4764504907f06de23b494784310b8e0b6434285fb0e5e1a1c3468a4f24d24ab401b90330dca411a346c66f08c612bc3548437251222fc32990331fb6471481546878bf61cbc2e38d2320821d243438a4f0e42) (q (ReplayFast.packedGroup 6 0x2c5c589829d0b8e024418882a90b0a03ac07386b50399083617685df14161c943ab8715064e1004106823e86f707bc0f18b0e861b16ec1864375979e3e8a1b8c2db15650d9e1ee8cb0867715b427d895c861b16dc58a43098e9243ba183c6b904aa2fe2182c0b7016a2dfa17dc73306fe249c41d875c827f087c09f42f58e5a2602174c6a31ab61c540ad42c585920b12172c73314d10b7e2ba8b4481e3244435780f126410b562b6872d0ef50b162e586b90d1644da15fc0cd0d4e1f4c4c342bd8afa482a153c5c70d5e1342147c03d243109fe38a894a84f71cd449c90c90ac909e617383eb2486136a133ce4d107647b2131cf7f200e410a12cc003262e32e212bc16f1ac639f2127c2491c1d092e008800d031509264ea847108ee37a20c1c079030508ce04680890051081609791dc816703245f540358e620d8a004c205006a0f7c059800904ba4e441fc8be8801308cc059824f006a002412491fb03ba092c5b9424f95c600d2125d1b1059e19d2119c20520fe02ca102c233016608141fc8035001206341ef8a128467081460a8034840b02cc004818d0496081495c87a1006a2594004818d278e34ec0b083750012063401a928f233e17ec39782331da1092e01a80b307ee0814114c7a123310816004818d2572081400491fb236207741c58b73264a23dc3dd826316cd081601a8ae30165062607684e7057905c63298320816700240c688b8801300d400486a502d600d400483df068202cc3d0811f19161052059c03500121a9410280b2828714440b8853e816700d41a0818902862ecc61a80b3180208a40648c01176601f42da8c3a845300d40048c350d4a0f7c1488293041616d461d8311049625da059c0350682050c0c483970452093c01a80c50166174c0048c3504ae30ec39685690a223e8c47b91410a76112c12c80eb0236185c0e24259917a0c8451586c50d9607f20e4c1c9038a02442c442578d4a0c440fa80eb08be29ac45e86c50d960462114c035001206241a086a5072e26bc0a18c35185a0f7c14882930d423e141148c3b0ad21544349858884530ef41cb817b062234241b3822912ed062601a80090d4a0624102c94113b2011c388418984ae050c0c4820484af00d41a0814317ba2d246168c350e3a053c10280ad049e12846058c3b0fda222c7218c23012216140e3850f0266181a102c0350682050c5a48bdd186a053c38e838907a230b400486a505220814186882d10fe390c3498c228287050c264424f82ee05cc0fa40f1863a4eaa004c03501d200241a080f1082e0e6c15940f180120d0405980f1073600d489683bb077a4c9c1ef88a50ef2056471889af22123e1403e8c130e9200dc3bc87491826093c12b8bc918ce16d4631425786fe405483c86e7241e4202127c24f182d01f6188807d010e07d20bcc8f9104223dc41a82fa80fb03141888179045601f40fa424f8ef2303c5d786b9059e235448484b7203a483c80f415987be1d9c64d832706520a2c0ac825f0052092e04383ae8407430c854827721b503c601a83df00120d0445280f103b309741fc80ed140219fc036812481e3002401a80f1015a0f7c1a088a501660764004803507be0d044528203016508563be82cf15a9080e10186b9264a23d416789cb0fd62f4c59d8c0b1821080e58c8baf17561a1c173868481e300d41ef822100120d0407880351c620a441ef82930d26049c1ef808b010e10640db85550eee168451040f18d0600d41ef80090682229405980f103b32f2460b899517e903c61a08009016600d434983df114a03c458c8baf0d0e2eac5dd82e704062f12078c6b9059e2422004c0b30ef200d41538008816702cc078803503b2085462182498f42105c119cb79051d08563c38034831302b45a48c01186a0e0c0c48bdc83b307641a08009141231b410a9327046508565048215015a2dd460c8bf705ce0ddc1078c64842b00d45048c6d042a2824501823387362f2c16782e8844303b42594215941230645fb837705ce28245fb8b750d263144632820388364bc44c641d9806a0d0407883df114a310c0048b49022204243528793186a2f744b287e71c5e48ac13d8c3a82d7033434e40f1806a03a40f08035080a00245ba8b5f0f26050c3f3859f14f903a606688088167171c01a80cd084100d607883dd006a03a46ad871f0e421c54351894d23a222e4119816b169202cc61a416b83c203a401a91d101e20f744a682331172356c38f872103b205ac5b641d981e20f7401a80e916ce0fa46ad87150e5a15a497588f70f760e3c3ad40b38ba60fd42df80b3187605ae18880fb057629ac312415b8b9e02ce2b4851125d6249447a849f0f5a252c7ae400b8946002a01ac0350166063447640b3806a2e7407880e90682047c0598b8e823f1e849e8403581d203c401a87a127a20d040ee80f101d200d43d093d108220d0408f815b16760fd41c0816b0e5e47641be91b119260b0c3598255124e20dc4108cb70e75056e3bc8c13030a32242c587491e8615c4110411f81e200d407487a127a20d0408f80f923f5047e07480f1006a1e849e8834108220614644858b023e319460c87490af231a47a1411f81d234c401ac03503b22ecc08f8c0102b6310c39783ed0ba61dfc47b914101d230d429f8c5f1875076601a811f1802056c621872f144a) (ReplayFast.packedGroup 6 0x173417c802d168e31ac13282df1696104c9b341c985f22bb43cb839b23b202ca0bcc16f04f5009e01381ef03c62d341fa85e111720f742e682df168a05e40e489251f4623d447b88fb0f5a4504446853f170e17a4598816905da0e5c2d882e9027a0b049b341c983c607bc2f088b905f200b45a381c9183e2e2a0e4c3dd072e0fca0bcc1ef03c6009c5a282df169a178421288b907ba17343d38b4b02f23e8c47b88f92282208429f8b87166205a40eb82ed072e16c456283e5047d05e60f181ef17160f7417c802d168e05649b383ad0b8e461c34180e5077d05662e68412804f009c17c80b307ba07a40f18ab123ca41fc1b78aa10e5e0ea447b87bb057a1d72013c405083a4c9c11f8255023e10540f185cd0ada009c5b58b690e5a1ae4164877b1a1a13fc06e8d0f0539009e20e9327047e047c20a8531073610141ee81e30b9a07241d6841f19c223dc47c91411042009c5c3853f02d22cf417693af052e0564641402784aa0fc40f185cd05921ae468681d70556159410e87250e6a009c0bc441fa64e08fc0f185b51f062cfa0e4c1e30ada4c9c11f83f10a6217342f0841f16ee2d844928fa311ea23dc47d87ad228222345c385e902d20b0409e81c8883f09540f185cd0592107c67086b911ee34348a081d7170d107e2e6841316c5107620a839b07ba078c2e681ed148e3e8c47b9141147e291c2988b870a7e05a451b8297275e0bb432f87cf0e8a0c9c4fe8605143110561cd82f9272201f21f9c3e507e605ec0e244138d1613ec5d885e8880b07a40f18a9b07ba078c2e681ed05f217841cd8a311612479408f823f00fa2c1c67085310ada1cb435c88f70ef6450427f84fb053a2bfc04883ad16024bdc29f816903ae2be40e48297275e28642cb8cf11b0507261cd81c882031b3c3c981010f1510062ba8b0087e70bb41cb83e51cf50fbe44c92710caa126a1f2c2ed1a421ad40e88c1c82af273c8a4815687a740c41238e02877712d457743b181da39421d6c6010c060f92192c90b1f890c462dd85b9154d0c2623690bc860f010468042cf80ee49c2162c5310e922b442f0858b15ce43ba154cf390a7242c20bccb37170e2cfa078c25d07b61a3a059c07d06f607a405985070a6217840f18ab10ada1cb40bc85e1257e078c2838aa903c62abc5588fa311f6223447c882111ee45042e4853f170e4c1c55081d709f60fdc5628aa701e22a6a0bcc7a120fe162c18441598cbe1f3a059c50703c607a429885e10f2e24cc2c58ae7030a2b5c7a2408b8bbe13b203ec2cf00fa022c08f80ab83d2078c555408b80fa0b3c1bd81e903c62aac8968b6f07f62dc4011912d07f62dc435c907f167225a40bc407d859e0dec04584af0de6047c05984af0de60e6c1ea807d03c602ac25786f307360fc42e68159160e2ddc5b48181167a05ec14b93af0e4a1dfc47d888d13820fdc9c2844f053906061d4872f030105660f185cd09f6056458486151601056627d81e307e21734162868b16d62ec498340b383da078c1f889c30156291451882c5148d02ae25789d30de501f64528417081e0eec1de8159016601f4149408b859e0dec183831103c60aa43cd91d116c64f447c1912d166a0ef4967872f03da078c51e80a90116021c01480ab030207d457f42a983da078c2e689d3064a2d845b18a3d264a23ec446839b16b64c1c1548ad2864b0c940f681e3073617345228a47264a171c47d8a3f111a4c1c1d684ff05390ebe0928123010e1892183c2cf06f6079453891d103d2078c55481e903c60c1c55893b3264a23ec44687f911f220842e683d50ae629c42ed93b303d2078c5588e5112a2115c06e80e7158a271c2118169019a1a6c09386571a5208ca1c5c2c724410c1e53885dd0d290aa6154858501220e2c183432587aa0e6c19243ad93861614728895108ae3544928921110b2217c90d86770cae126c8b58d330bce248a1c5c7af198d09f6045827c864b129418885c704e603ac073862500521ad4269808b009e07140e68325078615221b3c01503950b3e0f7802d859e07bc01640f98af62d02016c36704b6078c01680f9169900b60f18b450aea4d9c2f08a73201a1734538802d0d3e0a742f4895d085a22b45988873072e4e0484d80a900fe11f2016ca71031a118c2c2809108ae02a485f838b1c26016c09691cb00590e36054841e8717115c2c280910936394c663866518410d9e0f782cf04b612942ed83dd06ce1a8c2e380fb1eba356c05489e500921c7c1c68069014600a215fc0cd0d260afa186c58506190c1e22b89550122125407580e71f0a1ad4195425b86f62e2c0f7825b03c62d2a12dc25b059f078c5a342a781d6167212dc25b03c60b7a12dc50713d617842e681e312be2d1415384c909f617a4453910d00462d343b18b31059e096a153c27308760a9c06e8b4d060e2bea12dc8a7115a223412d88730f7a0bac34486b70e9a21941c5829d089a115c2c290b0871710b4547847900b61152175c7170a261ca4175870a8707039c275430d88ae0244728849501d6039c18643818b7616dc5b442738bb6171c139841c854f10ec153437d8bb64d3a1bdc23f03c62c2a186c43f00510aa62c293cc847f46bc1bd811f03c608fc2ba8b14847f078c1cd8aed07aa229458681e3163a0ea447b914103da28cc58d830d162a257429f84fb09fe)))) (q (q (ReplayFast.packedGroup 6 0x2bda080c5cd0ada0dd2016c1ed005a04040f18a3e82971a2c05c934a820307b4016810101f615d40a5410183da00b4084802d020203ec01381e313ce15d42e6838904d61d7c51b88df11c2239c1cc910d102e209c4468aed188a4c1c52386e525fd040601381008297078c698802701f604043d083d9148e279c4d88a3707324a1410383891f2504260f681e3148904060f18a34805b03ec0168563004e052c0488d0f024e05bc1cc8109245204020b7c09106ce4f320a5d30f0059042603983ee805b03ec01383d9005a3e5c3d088cd114a4a1408481e313522c7458689b3162904261bd81e3163e0604597402d81f628240a5810903c600b407d802716ee2da438e89b1167a0e640bd829b0cde081c1c48f89215a41da084c5cd050a00b40a580fb07b2009c0b781e302122d6c2e38219166e0e640bd829b260219bc4cf421986ee0ea439792b28213078c07d83d9004e16dc151839902f6479414d82190cde2c4c08485c707124c0a151c71d1362078c07d8027166a171c1ec9301040e0b649918f730b0a19ba0b7c1e3029603ec1ec8b6b0e3a0a8c59f839902de3f2a151cb6b0e3a09ae13c92f12575052e2e680fb005a009c1358285029509ae0f18b2c8297052c0f18b2682970f642db826b03c62c942e3814b163e0e640bd91e5053608641bd414b92ba13fc0a58b2284d7078c59742198b96086414e414b8bb60bea016c0fb07b2052c7cb87a1119a229420b836f004e0a8c0f1802d16ca2dc44d98b38805b099c0168b1484cf1c741338b3f04d62c32151c1e3052d052e07d814b0b72009c2e681e3055a0a8c2098b6e8547078c1ec82a316d21c741338b3d07322bb48f28b7705862c6a156c1e3165a0a8e2e6828482eb23dc3dd8174829703ec01383d90296474446688a50546078c59a8b5b04ce2d72151cbd117da2fbc0bc8bf28297078c15180fb07b2052c1cc8fcb15da47941568b6516d60e2415e8fa2855b1c740b782ad16de2c5c164c3891b82008a156c71d1f461cb447b87bb07121d6a0b7c02716c60ab42e3838926023e247c78f870cde122c3b3822482970b2459b8b6506ee0b9c0b7814b162a3ebc5b542c994121c741648b7113622ce2164c71d04ce2cfc7d1872d10e10b0e1c4826a854703ec01381e307b22c942e388a512c20a5e5978b27165205e458f42858b72104a133c71d06ee099a13cc3cf040e4c2a0adc2431c0504761fa83f1176d03ee0f18b8b03de03ec0ad8afb004e2c8408e879301da0a8c58783b307fe109c598816f050903ee0f78b4d03de2bec08e80ed161e09542e6802716420f3c66a8b3107ea1d8407d8b4301ba081c16183891a1a1acc13c85e70d3e0a5c14292eb04d623d417e88170976323a14bc58502f627e213cc02703de2c8457d820701f62d0c0018a5124524c5c803826284a309445a24263a1aa424c25e8e4e82b707bc07d8b4316962bec2dc85cd05be104a07dc1ef023a098c07d8afb01da2c3c0138b2125e6081c161827881f707bc0138afb023a03b45878255169a0b0c06e85cd1a1a1acc13182970bce179435180fb044a032c0ad91d30e010aae1738373107d09e63c98f7e82b707bc5a683f504c62bec0138b2125e6081c7b98585168a0a14351871d02b5098e0f7811d01ba17340768b0f15f62d2c16482551a8a2d340138b210556179c27f829d0122098a0b7c16f04f10bee25289e50619098e252802725e62844103826319ca133c242848b1fa610dc7ae42e985be17a208ec11d17150b0638e8b44857b1cb495942ad840e2cba144c57b164505d61c4875c823b047401382890bc21094156829725e6081c2f38e6f024a0ebc003817524910ab6156811d804e0a242f084251a1e1a7c103811d00050ab615e8ba103c617340f789eb057a158c5a582ad0bd213fc2ef92a1244a0a74091847f08b618940e785c7044a022c3548634855b078c0f78b4b168a17342f08425057a158c453881d11220b0458782c904aa0fc42ef92a1244a09cc359844b050a15ac15642c187c60af60f780270bc2109414483cf25e6081c0f18b4d168a1c741c482bd16620b04413932d027a04941d7817d000d0b062b188e10ebd0af61d4913523550aae01382978512178421292f323450a260f781e3164105960b281cf0e110a160f181ef168d09fe79f90d10a6a42e213cc3eb05ce17241bb856d0e6609e419f859b1c3909ee1bb82e7134d09961b986dc847f1bf4961420981760b9c1bb820e83931cb43998b3e82a30b9c1bb840a8213081c57a4027804e04242db85bb03d22aa2084c027021207bc0a8415982de0bea0a8c1c913d5042608481ef05f201f411f80270bc616dc2dd85930b2227ac5808b6b023e095467083810e5a23dc16486b922822f546864109804e4c9c0f789ea8203179c1b2402d83c62c045b58181166d009e01381c903de078c5a280270bc20724212802d03c607bc080810902a22cc2080c101047e009c2f081c9084a00b428881e303de15b445c83dd169605649b383ad04ca2cc4176839704f6221c14282090b8e1ddc13f822484f70ffc164825507e2173444882890d66177c252879109d21c9422592d684cb16d411f4101804e17840e48425005a078c0f783dd04ca0424598868d0201099601385e10392109401681e303de2e2c5a5815907c64d9a0acc56d02b100b60e481e303de) (ReplayFast.packedGroup 6 0x8c94b40ab916602a626f8f08811f008c0478275011e02a40f181e1070a0f9c3eb858716ca2d4c55281ef12fe14a2047c08f0013008c004408f96fa02a4047815d03c20b6c71383e70a5221343dd80ab16d5057604780a903c20b6c1e58b97165d023e5be815d03c22a940478b7682bb07845528b2c811f173c04781e8815307940ba80a902ba08ac0f08b2e82bb02a40ae81e383c22ca20aec023001217140ae877907be1cb407489d703c6097460a80ed14761d240928dbb0cde021c8c7820283c70fa497588f90f7a07845858b2516460b4435c84f70de105760f08b2c8153078c11581ed015207845b840a983c22dac1f385690e3a02a40ae422b80462df400441ed83c22dda0f1c023001217140f681e313ae08aa0f1c1ed03de08c40768c151b761acc0f1423183c61ae40f08b16845707845a941e3870a4bfc47b81e10f76078a0f7c1e116dd07b6011838507d200242e2872d25d623dc3dd83cd13ae0a720f4c1e116d1078e4c68b6482eb05d40f08af682f7008c3eb800882eb05d4011800916fa078a0bac5d302f607840ba41e580462a9400441e383c22c220bdc1e1160105d60478b0282030a7407dc24f04922754239909c81f3008c54540c58c26146a059c72d05c902ae38e856912c502a64da884c80fb0acc011c1ef03c6008a016c7a1004d008e0f68023015247443d081e901f2288c0168027823e05ea011c0c50152008c059807d01f20404211802704560f642e3930101f602ac076927b076209ac47740fb840e14c407680fa8167031403e80b303d201f41188a9c816702cc115856d03d214c454e8cc302ea3382011c1e5148a453c01689c30a4e008c325825d264e28dc8de833b1479008e5198a45004623dc3dd86b9005a270c293914f0ada1cb416a84fb128e1d5a054c5e1015228e2062c1ed04b60314523425b80fa03140f48ab084af12b463b4251894a4812118c0f900fa2abc555802301d209cc47c8a9b01ba208456240c5941203145048b8a845707a45de421d951a0eac533420d8caa0da20bdd199077a05ea0e4c1c912d107661da864082f31cb43998c0482df05140a48b4482b310b414e4101819a1abc1ef912881f3031450480f881f7001c93d40f981f201f453880aa81f301f407c81e303d24ecc1428ab101f62a9a07cc07d14e202ac03e80c510060fdc50487a103d20b12062c5e1015322e403ec1e3005a03e43c3807d005a03e4048812701920314160825b03de04040ac825f01520a5a0acc02d071a2c82054c0a927a1040607c807d012200b468780dd02de049c06480c50582096c0f785cd0202097c0ac8b1d16e22cfc10f817882b3056458b9291167105661fa856d25d623dc41a8e4d0712099c59b4101969a2c3c5a3856d0712094203ec02d01f21e1c14e802d01f20afc0808b6326ae172c01680f9057e05bc58981ef1686097c59a929102b201f45924101805a03e40b784f5020200b407c8b1d03de2d3412f8cd3167e087c3d08ffa820300b407c816f03de172c27a85b9005a15ec0ec85e9115604043dd807d041a2c7c1c4898d166d083612f8b21071226345a241d989ea16e42bd895c82f30b9c1b9825682df097436880ed111e0ff46dd4031843200c207cc02d01f2282412f85cd02de2cf45bb81d9163605e49488b2c82f328245bb807d02f22da20ecca0916ee097c59e83a911ee20d439783ed1eb64c9c1b78b2d05ce0cf410e928c82df03e40ec820d045616e427d816f02020fd4016825f04622c3435c861c8463097c173872f06ee09ec1d4895d02d223dc2bd8835053a0cf416089590a2e181a0b7c1d9041a08ac27d85cd005a03e412f8a0902dd08ae01680f901d21734504825f16262cd49488b62841b00b407c81d901d21734504825f06f6086410685b909f608ac99288fb111a17a4118828902021a4c1608b290192096e28b86e0846315b403e422b86f600b407c8a0904be2cbc59f807d0b6a2daa106cb35042a2d8a0ecc02d01f2097c0ec416f96d62cfc38e8575260e29e495d40f983de0af4587820d0b9a05bc9b38b4b09f603e42dc825b168e0b7c2f4822b115a28743de86b3046108ae10681ef16620ddc0b7936716960af4587825b168e0be427d822a84b7173427d85b90ada17a445587bb04b50b0634988c703e9096e1608962841b07bc2e6816f26ce2d2c27d80f90b7200b459082bd04b615b42f488ab0f760b0c1cb85df07b6282c304820c85872c3c0ac8b3084570e74115821f1fc50af615e80f982de4d9c2dc81ef169617345a684fb01f22c3c01188fb111a0ba207cc4fb0b7200b40768d0f01f2257460a8b3084cb0b9c132416f895e05ba15ed2e10059023e2b4808e84af0fb412b42ad8ef20bd2151c3c10625042608491ba8537173c5c342498ac6092208ec3e7023903c606480f0850b07a4188426b81d60df212fc3d7114902ce17c80b280fb0be403e4219818a097a0c0c5db1371004e927801282f70f7c8d64131869e0d22061c3df133503060e781308003030c00080c082df00b4074936681f713ec080402d805a03ec0f18b0081f705bc07d83d902f61e847e58a091f2e173401681e315ea2c249488af882df00b40b7417b805a05bc0c080fb07b205ec0f180fb005a100438e89b115f20e648f282c915e906060f18b0682f7078c01680fb14122c220b7c02703c6)) (q (ReplayFast.packedGroup 6 0x4afa1f4c7a102130024084430987d60c241f441e9806e07a437386e5206510c60ca8d94885f1814461442783ba008a212cc9f0011108e00d903a884303b4091441f8b8a00221ffc3ff1a0e08d4481441d842648a420ac041024d09ce2ec8098828b090482940bb8b8612949de40b98e3a09ca05ac0b505ea02ec13340b5817202d413d40e1858a051407044138882044c63c440b966e1cbc5b54407a186436c23290a8880b47fc9174401a0a2416c2348dde816f02dc05c81da87ff26947ee43fd8d5224321facec1033e374a1f9cb43168a3abc5a043ed9e92386c0c88ef084733fc411c8fa087d30fb4707405580aa226c1f443ef80064e9470143ed87d60c242358df6861311dc18443eb9c06432c23790b287d311b417e43e78b42169a1e4c1e707910f961ed8cac87c7253c95743cf891619ba153c497054d080e0118387074a414c1d2829d040641a4232905c854f0a9c14e43cd8d7e46721e5c3e103ba2d1c50d8b4c879307745a38b0f0cc62d321e3c58d0132117c535886d223a19f447f43c599e64a221d3c29d09ee07be0ee81ee85db0bb40bc4395a0aa41ac25c8e3e85f73c249a842e383ce0b8a176c1f103910bae8368e410972415a171c1dd16850a6e62a8c0d0e6a3162071c0e318c10a5e14d8296855b1c744e242ab8e9219bc5da8c0302f2087c80142a796b20a9c23984651bed0a9e6f4846d210d0a961ef869913b50a869658443222e293a14dc1e116ba27145b142979862271461542958b46312a13cc5a324d509961ab93188493098c10ec4bb096e39120fcc5830299059e00581eb03be2d2a0a6cb4b01c62dba0a1c395030905060f38022827b30bc91d824881c7038c0f081e7155d038e0c681e1001217148ca8563001217441f38b7d01c60b141ee8aaf16d22ddc2c385110e5a4bac5ab88f511ee1eb48a0853f053614ec59e816908960e5c17685d7027a2d840749225054e16c209ec5110b7a10b44788525027a0b8a071c53105f2023c55740e1858a05245b4400b948a038c29381f9145e0bec8e1800b269a4b94533871501c2295414a827881c3470c17d816715321d840fc8a2f269a299c07080e30a4e002c1e8929514b20dcc3fb82a105560a9413240e181c2470a071c1f9145e0bec9a391c28017470417d8a7525ca29d417d800b0baa29140ee9345145d03863d182fa80170bec3d182ad1532149c396871507ea174c162841114ce39a4546821d0536224c8a088970f5a23dc1758783052e15a428882c50822299c1568a990ba61d8448d9343148a0fe42df8a592246050c29280e101c61af435d814d028210bc00542ad858a470453a82fb16660a5e51781f983ba29120bcc2ad02f230fa0f4d0470dd6438a0edc3cb052e07a41e382970796076c3cf8b0683b70a5c1e581db03d31e8c57d41db8796076c1e78b09074e0f2457b81f911ee1eec0f441f98ba60f1454d8905144a4bac57a87250e5e2c0c0fc8af883d307a457e81db052e0f2c1e78b09078a2a6c1f1858316061cb420383cc87c71f5c14b41e983b60f2457b829707960f3c58483a7078a2a6c2c38091125e2c0c97588f71602450414d853f02d207a457c43cf8f2a0a5a0edc2970796076c3ca8b0883b7076c57f83cf07ea2bf41e28a9b160216f421683e316064bac4e288f111ee1c5438e813d22822bdc29f83dd094e2be21f1c297078a08ac54d43cf878a2a6c14b858701222c0449783e283b70f1454d82970b8649740ed83cf15fa161c0488b0107c70f2c1fa8b0325d623dc8a083c515360a5c29f829b15f205a43d181cb15f60e5c04743cf87ea0a5c2e183c51536497458192eb11ee450439685d30ade03b458083e311b5076e1e583f5052e170c1e28a9b24ba2c0c97588f70f76450439687790dc6076c2eb921124a21b04971897b11d612942b18afd16021d5c1e6853f0e3a1c546b5836f15f22bdc2d98f631231076e57a83f5052e170c1e28a9b24ba2c0c97588f722821cb42e983cf01ba076c57e856f0daa2c041f1c44b224d076e1fa92eb11f61fe473e8af90ba6076c0b483c515360a5c2c3809103960e645568afa879f2e0414b43cba43e0a5a1e3c1eb14610f160f38afb24760a5a1dfc1df04e90ec60ef8297040e09d21d7c1df05bd0eb60ef82968753077c13d41bd837a4a8a1c6c02b09b20f141dc80e50d0624f2080c49d02010e06761819f1ba90df60d481a11b290d6e1ed83c717ca0d6c064833c86f7002408f8a7286ef44748c7847a86eb37ac70284651bf10d9e86d8e57097242a21a7c7ff140e1ba487843499ebe08f46d843418cd246e463e433f88e20a7219ec3b519ed08be043822e867711cc32242c5965a07845ef923b0589008e01183408627008c755431180462992186c02314ad0bf6011850485f7008c54a42f580462a12174c0230a190b96011850a85bf008c59d42db8046315a16ac02315d10b460118b848593008c52f42c580462fd2161c02315e50b060118a52857f008c5c442bd80462e72159c02317450a5e0118b048513008c5a4428580462dd213dc02316bd09d60118b2a84e7008c5b342678046290a12dc0230a11093e01185028493008c62d423180462a5a115c5c524b9080e0118387068107be0f38b4a83db05840be858c81a7028c08d80d283d30e5c0e541e5876632ba0f1c06f08c105d60118d1282bb) (q (ReplayFast.packedGroup 6 0xa8c1bb813a81a70494004841f232a0f7c05e87750f2a227c15e923b01d24a7c069904504ba09840a78487258a0c820a7c66f013201bc10140d3824a002420f919507be02f43ba8795113e175c94f871f0e42034c4a7837909ce48fc1e340d3883e00248ca812507be1dd444f858d090e0c8438f872109ce03a401187950e2a48ec1c983c8818707c409e406d8012107c1ef80bd113e030c03680d3232a04940df81610b1a0c7c191849102a5034e004841f07be02f444f82bd04324a7c0758031023613040998359054e034c4eb86b5141d034e0618009083e0f7c05e87750f2a227c15e811b01d61304018813306b20a9c7d485d70b66138400a806d01d2008c0b0831f06d20b24004841f07be1dd43ca923b05da07a2036c00907be02f444f82bd0bae4a7c20f806d01d600c408d84c1026616cc1ac84ab054e195416381fd02c101b60618009083e0f7c05e889f232a04940df806d0362058418a831f064644241de825d0e61030e061841f0012497405e82bd0bae03ac01880150236130409989e506b206042558161054e194408c40c38432107c004925d02e2049205ec0ad00120864074841f05160a1c15f814f017a0b4406180d302de05c64a781611e9618420b7c0090f2a002420f919507be03a410c923b0b1a008c2eb8233090e1f8c0b784ea81870b440048795017a03a4056828b057e053c34180e5050e0af491d8219253e107c1ef80c30582008c07285d7118e00a49cd87e30b6605be1f0849f02bf0b8c0f381dd168a2d1c5a685d10b3104c633782a6818700243b387950d060394355923b0432107c1ef816101b6057c9cd8f4b05de035c193812501da06040988402817b002420f922f015a0a2c15f814f0186107c004929f057a1aac3ca876701d202b414582bf029e008c34180e5050e48ec1ef81f503aa05c408d919503da253c05e8983055a11640b782a70caa0e941c38e2483db0a742c681ed01520e7c1c8821e82e307543b380090d06039414586ab24764a7c20f82cd053a05c48ca858d03da0b4c1cf839109ba41dc10a83030ded0b360ea800901d2008c91d841f232a049424883a5070e0ab40b78ece83eb00c40fa88c702e2049403683a502a505c647581710ccd075600480e924760754156c0e90281075601181dd1641053e34180e5057a002491d821901d24a7c20f83df13ae4974163921f16fa0b5c14e876700524d84047814f17b62f645eb8be11f46428425f414f853a053c5a28b47055a2d320a7c29d07a2053c6198c3918523e8c4e284f70b8223d400187eb060607520a7c4a1029e1c7461584f71dd10afe14580ad001248ec10c929f083e0f7c16682bf24ba465490f81f90ece0b5c0149361011e0b1461e84a1186d0b5e04391e283e30b1407081f081871d9c004923b07ca0e8c06142bf81d2002494f923b057d07c60a685c107a207543f6888b03e212c461e40bd8e261f5405e835f0e910b4e1bc83211f3a0bda168d21f00110b3634180e505910b1e4eb82c723290b2615e8009247603a494f841f232a07bc01189d7058f06fc160c1250cde00c49b282a6857f07bc01142bd81d20af43558448857b0f7c00480e923ee227a081c00902050ace20f85c502050a8631b91c68533067c1ba40b38166149a12fd27503fd09561c9838f06fe2b2a10fc4011152376c236904e82eb37346e784651b95057624d83090539040e95f80df82ba009c53980b907360a8457682c702ea037c1d7802d0dc61ae408186fd139624e206fc02714e60e6c576817501720a8412a815d07ee104410f86fd0212173c35c80df05a505760138299056605745398aed02ea0fc483f80b9058e0ebc01686b90efa23e441087bd071633a412f80dd053a39441d442b38736268214cc027053229cc1cd82a1a7220572067c6af07be033c42c4267a476002212fc68b09fa0b7205bca35016e2c92118c30512e508567728edd08ca3b5a0c3c1dd168d033e97d80cf0541026e04d8ea6827f0f9c2ab409b8136198432f865b068d026e04d8e6d0fc2126c14e8e6d06a2118c0c38308817303d41d692bf00fb0f5c4528009004e01f410a8231075e04fc0ae896d075e0efc1c481750ba602e42ca407d87d201f210ac00903be009a09fc009004e085409f42318012009c03e837b021208c43cb817484634c9c004802702ba097c10a83ae827f05d43cb807d80fa03e6004802680fb040c1eb8fcb278e450c0ba815d059a0ebc397813e804f099c53992bf05660c4401383d900fa1e5c1188313144a23d441382bd061a0fe4896840f05920dbc17380f8857b29cc95f82b3004e01f43cb8231042a0c4203ec3d9057a1b8c188821504620fec9a1807c857b450c18642b3a57e094c539421f87b2351a07cc41b01f1083e1ea8c86823f160c0e340d789820d6a016c10907d6009c016802323a247ca016c0270212087c06b802d1342009a06bc9a1023e02d406b82bf05a20dcc16881db057e0b9c10782b281af047c05a80f501ae1e841ec928505ae0ec4716411f823e268210fc109004e47444d0420985be1cbc14240b581ea0af2013c3eb021200248f3843b0f42009c00491d123ce0b0410493270736035c05a800906220c3410f8aed06260dfc71a8b951c81082600482c123a20bd418882c904ce082407c443b801229ca15ec0b7016a0af21f5c18d0012) (ReplayFast.packedGroup 6 0x1546d2849104a23dbc00182770fba3db202ac00300aa38b408582511ede243c2458f6d09720aac15286690c861d94156d1cd04b90a961288f6f121e0154716810b09163db425c80330c3e0884156885a80ab09447b7890f054a161c155848b1eda045415e81950352067c77c8f6b1d4239b400a8f531cca193402a84b71eee18b41a042bd8066243c02d808500461f1c25782ad910a0972152c2511ede243c2458f6d0066016c03f8115004e049415282ad010a1eac3e142ab84a23dbc487848b1eda045415542ad8c8e19347bc819d1ea50aae37181d505563ddc323890683f720040fd42ab8dc6243c12491cd0ec9094624282511b4a0aac001425199d609440378485055a034c2f68f7e855b09447dc806f090a160c57042518ca6121400182ad0abe01bc7b68251247a19b49278f7b0c5a3a847bb8523096e0b6a128c2ad1f72150c67585c704a10ab600184851b4a0aae30c924b1ed90a966d28125024e067c0ca8ea1002a3be2151cad107750a7670184bb1af90a667cc8301033620ba14bc65927510a4e0f081da851f424c46090948517245c8ca428793be465209dc1df02750a0676b81d31c8904860f5812084e704ec0f58b4480c301840e187d684c3175c1c1406180c20e6421d4259885e22d2030c06101f1037e8138ff1046a3e8205acfeb203a08d47cd406181be0e7403082e1005901861cd807d14f603d413080b5007a486403040b580fa29ec716810f04b202d2130c0f5073601f41d8802684bb118c17e424f88c60ba2124c46305c908c623184388443118c8da421f88c6114a10cc46308a10856231844c825b118c096420b88c6093a102c47505390206040829c840713e414e41fd8a020a720fac56f053907c6237829c83db11ac14e405588da01520a7c64d029d07a62458f00817302e44d041d580660cea0dac18d070d069e08d828e82fb06d41024175a44600220b8d299001105b62a9870e81bf002406f415f85664e7a0a7c067034e07ea00ec799003904ee51f81e114dd04ce52381e114ed04860ef8b42823b24c40114119957a0dc207dc701001603c61a78423140d03a68fa83e281c70a9c272870481a7194c064c0a908c102de11880b6815747bc0f3806b83ba28e2028c06b04e5006600880190131013683a90690dd2403a018d2590011006e018805106de03a4004801b01924bb4011923b07be02ac027804d051a21d41c3403180a203a4004801b01924bb4011923b070e006c00683df006245cc028836f00120324976923b253e082c146833d04aa0f1446540ab80360324055812100a20dbc074800925da008c006802b2476107c15383870416034c19e82a508b2268a055c05106de006c074800901924bb4011923b14920e1a028c01b0192014401f812680a3006c06480510086049a028c00907be006c064929f247603a497680e305220cf420f8051011a02ac1d283070ece48ba071c0c9082902ae33780aa81a70f7c209829d001a004415380fb06b202a49a840ab8046034c05582b881a740240a28f80815738f425c82e28063032407882208037006c018812280db05b461e403781c630da018c009243e00dc3b3801b024e107c8ca80311c6e4a7c1ef80d300da275c0e1866f02320d6405581390652446c0a941198012487c94f841f00da275c00d81270cde0a748ca81c30372497406980370ece2df401880ed01d638dc15e923b04320f7c08c84030e92101c0bc808f076e2f9208cc0090bae4a7c1ef84a705e6388488d91a50b5a0a344c184e9077a196c885406d883e002494f85d7057a00dc355921f0ece2df406986990036049c8ca803101da03ac71b923b01d20f7c01182e30232253c243849100da0e4c24f81e70b6613a428c842902721b044b7836702f20f2c1b6411983de0a742c684f70a2e05f486f828d26c228841cf83910a9e41447668e3b05d610b40e9840a81a7002400d8127083e465401880ed01d638dc2eb8133037e16cc24f924f00db002491d80e900462df420f894f023a057a01bc0090036049c5be841f232a0af491d80e9253e0f7c44f829105260f0401b81bf0646058201bc12705221064036829d0e2a00dc171802324ba0a5a01bc1270522465420c806d0cde079401880ed01d6092492093530e620d8c3a48037017b05e40f081c880db1a4c011806d05c60e4c1ca84bb194d01b601183931c7e38e471d84b705c5006e15e8009083e0f7c05680bd113e1dd403680d301da046c09d89d7129e006c153926901d2008c004923b253e07bc004841f07be1dd43ca889f0e2a48ec061814f02de1bac08c416f9c0e067c773414f8012107c1ef87750f2a227c38a923b0dce04661be83c881870e0406186e51b9e067c75f40c39bae067c762401b81d2107c00489d70046253c8ca923b253e116424284df09ca2e6c08c80c3069e281c00d83808277002420f80d3232a03ac260811b00da02f415e80e90276008c0a780a90b19053e14e8009083e0f7c3ba923b01d24a7c1538d8d133223ac0f78299033e0b8c0ba84f70dce381a09dc0d3023600c403680bd057a03ac20f800924ba465426080ed07be1dd43ca889f24764a7c33782a709e20d6427284610a3210a414081c5063a0e5c09d81f903c20aaa09dc34f1a59034e036800907be02f444f8219083e465409280d313ae497416b827d0372))))) (q (q (q (ReplayFast.packedGroup 6 0x4562103c20701e6049c73b80090046456c103c0090046170c103919485eb047474a4207840e0bce09280ed0012008c2e18eb704d61634245848525f61b543ca867681e703cc00442078012008c10385d725c632a42488fb0840f002408d820685df274455f41198dc6008c066811885d70024011827905324e3a174c2db054d080e02280da8017080c005802085cf1ff411842e5807618ac118407382a6446c9aa404b80e6012a127c707024a093c093425f894a176c12f40f9915e00342224009801203e2170d1d305b7010c16d400983be0022156c1971bbd09b6156821884d7170c25285d704d609b2005c66b0406002a16fc13b041a08ae0ac812182420082106cf2d03ae3a22105c22b04a610ea100c66d116a08320a8c0b103da0cfc6f1402784fe082a012c79f040100860128a5b004229b451e802702a22a1c599842682a3009452d802114da009c3d18151082229820a8c02114da009c5408a3d0e5e289447b91410a7e149c9a38426804b00940a8802303ba28f20a8ca81004e05449a68a6082a3009c9a3852702a228f216ed0bb04fe43148e982db8092049a100c5c504010b66380813c82e31e7c0b886a324461c1c2458a28857f2484782424f865e038a110c24f24ca088215ec2bd057d0b566ed819f1d950a761d2829c85a70b4c0d481a11b110b4e6e4819f1d750b36852891321a90b26265826c858f4294860827721a9080e0fe820302790b0e437813a8417082c84d42238076088a160c2c1212237940f8908285830b04102891521610b066f989f51c010afe15f909484e7151c8c8413b827609ca0b7c16f0dce030a15fd0b5122a3812149c29317190af615e8277121e37aa15ed0890c3237e206fc0b504ee037a155c15921350aa67a081951c19061e0f38186854b0b8c34581dd03b50a7683490530c323782147cf3b0c323cb2144c15921250a160ac828e84ff09fc13b890f1be109fe6ff8619211d021604290b71c12245484b422d9d1e075c116427ba1aa186470a4275a152386430c90da82cb01d407384df0d6a0592042c0852116243c6f640858c32021202ac05512f90926124819f031e3682124c4311d3908b686690b50ace3cf210acac71f1a044c78086c9033e0a7470a42098412428c86986191c250826104909b016237c2104c33f040a38320a5c3b322d901ae8f7806a827f07740f38b44820703c40f740b99c4619b203ecf8d158e049a016c59f0b4247c42ab40098012009c01681eb051100b610a8a0904120a140048027020609d41ec802d257e02e4512807d11ea205c09f814b262e42b4527827a842b00241ec88a5257d082e70689152175081e5c08022823b0474004811d257d034600f801101a1034e03a80d283e7170c092812700e218942eb84a5039e485a084c1090bae008c08489351575073637590f682332af408c8abe836706cc2fc41b7a2b219cc8e3812683670474161413f85b2081c0174115822e1bac0ea40338c8e1ba4019411184fe0aa429b85331e6103be07780bb0daa1464273410f968a05645a1410b807a3282083cdef04ee37f2042cdfb04ee382202cc1592131015e462810a80ab1ccc3968c1a80a705e40f981c8805f014c017805680a701543eb403385820862017c033005e123c7ba402f806615fc7b6802f000600cc02a8f731ede124c02c821510ca45140298f7b0e9e10cc7be8f7f045a3dda029cf6f00aa00cc2498059005e000c0298f79042a219c4428f6d010a3dac03081070dca3dfc3b38f76820f000c019820b049212e415288b0810b18bc02a8f730ea63df47bf92ad0f3e0aaa029cf6f00aa00cc24980591eda00bc0018f7322f23ddc0298f7b0eaa1d3c2198f6b1efa215c43b91b31ea6019c10f405380aa00cc029849280b301547b986490c8e19347be8f791ea621dc7b587551ef6014e9348f7e806701547b980331ede07b40014033800601547b9833f1eda157c7ba402f9eea01547b9857103ea15a4298802f00ae001c00182d50122009c0878a731c5a01f40d3402f80aa3dcc0fa8531020e00bc0298ef90a6a3dbc24480331b49014e32880551ee6014c6d281b71ed617dc3aa8f7b0f3e45c2017c10700aa3dcc2b881f51efa3bec29987530e9e3be47b78f6b1ef606cc24486531cda3a846d280031ea600bc08a8059010a1f1c44282490dc645c2083c0551ee615c4079d2030045015e15f8da4806704fc7b780551ee600cc7b684810162000a019c0531df2015c09f8f6f0ca6063402a8f73040a00cc07980031ef6045415e8ab881e71c347d4862f22e204440794053827e3dbc12681cd027e3dbc0838f6d0066000c126818d00aa3dcc0298115010a1f143e39145110a2ae4124926f1ef504fe02a8f73027e07c2029c12f00a601647a983610315073609f8f6f09023db401980030ca601fc0c680551ee6073408a916f1cda3dec7a98ab900b20af643087c9010904fe09f82bd1eda015415f8f750c624a6494442bf80120afa160d1cd04910afe013811500050aae38682aa827f000c09f8009022a009a09fc2bd1eda3df402a8f731eea000c299835d0e9e3dec3178867110a3dfc225813f0dfa03d43498049089212bc12e413f8baa04fa15ec44b00fe015421584948557040c391405580aa3dd2152c55b1c59017640984e10c0a0172128c1950045042e459836880ab) (ReplayFast.packedGroup 6 0x12dc3118039044109ee19e832302320e941694205840a0d1c19e8119045a09242ec8205024a0464116824900e2049c051801b000a00a406c8137017508b619e816082330cf408c4205867a12441bd83a5125641ca0c8c0ed241d04661c8808a81a70464069839f057904660698e1521aa243c86040d381a609ec08c40d38232034c0c88e05067e38441838e1e8323046406982050c32433418390e081a70da4223800501a606446d081d71b090646002836901a6046430c85630ca6112c1164119800a0e9c0c8869d044a01241ef91d302310f7e11284a505e63c241954191832242941e6c3910cdd064646c83a708ba0f342b38f7106423c0477781911e8d0f367808119823243521d3cdeb1c2a0e7e31884410c62459c34e43778a8602ea195c69d0176012495786050c02262428d432180460d3c46c42ff891a2b1a16fc0431f150aae76e82771dad041e0838619121e423214ecf0b0c660a9a0f8cdcd1bf209c46d541ed853a07c46ff81ed1c1907c605881f121750a768698e13121e42fa148c011003e006c06c428d9e5e09dc7a042898cd60aaa142c07f07d90796495829c8153049c09280a300360bd403e82a700ea0a1406c8011008e02a41a788b326a210d41ac40a98b1a079405442858146006c4c7422f896e40ea054c2f5015107961e6802283b7046c14881e51f0a19bc078813d21be0d3c0e181bf225e053401b8159050104fe25684e10217006c5ff40b7812a0cec085839f016e45441ea81cd0ace49041534131837216cc2a4813711e5042e05b9151012a0f54752810b088e153412686fd04ea0df418f8132821702dc04a83d51d4a0cec8a88130816f0c7c19d809507aa02dc1a781b90226042c37e8131022606e4223824d04ea0df4099410b8676025408583d4816f0cec04a83d5016e02ac085c1cd073e159c17440d58342364205bc33b0cde02da064cee5034241a205bc33b13d2008c09f82e3074e0a2204ac33b0226025400d80c907aa02541cf82a706b6201c358831f0c7202dc1e28bfd024502de15381cd01da03540858023074e02da085c1c3045e054a05bc0031c9e40c413781db03ba37440df8022812b03241ea835b100e002c08588c10d620a9c3b3863921b2000c14280d500d20254930832b05fe02dc727428582160c7c46082de8217032408583211f62002c79d81d71d19042e064866f054e2f8c085876d23260a32064c0c9039a1174329865d0dfa002c18f837d0266436a064c3d5060e1a0c1bb831f01920a121ecd01d0dd2429a142c00b0d06044c090828502750dde337831f0036002c0898121051204ea064c0e501920ddc09243d79e76063c77240c981d603221bbc06f03c60ddc04c80a911b90f5617a836887a307d487343cb83423b8a1d3c3a705c50f26696876b124236ca1cfc6fb0cdd0b0637d913082a30b040a882c1073e379c13b8df486333ee44508124815702ac18c41338e5a04ca029c05301650e7e160890f0c3242120f5c35d061a0eec249836d0ce2155a099c13303d6077c5a6422b845604ea1c0c04300de120c04b437785ea0e02080c34f02020ddc337410186360e5c1cd8061069e040444c815c82030d3c1ae935b05860e7c03e810084d730dc0ac813c801309ac0044025804a002208fc11f001105c60b8800885170a2c004429985320022068c0d100110a1e143800881df03bc004426184c200220f9c1f300110f1e2f98008803b007400443c5a3aa002205dc0bb00110f062028008877f4bd400443bda68e0022074c0e900110cd619a8008852b0a5400443bb87ce002213cc27900110ede49d800883f307e400443b3959200221d8cacd00110ebe4bd8008875b1b5400443a991b600221cfd2e300110e564a7800887232a94004438b9d6e00221c4cca900110e1e5c08008870722ec0044381a4ba00221becb7d00110dee541800886f34c4c0044377a58e00221baca9100110dce4db800886e33ecc004436da3ea00221b4d19500110d9e911800886c74634004435fa2b600221aec5d500110d6e2f58008869f160c00443478b0200221a0c5d700110cf62c3800886771e7c00443298f320022193c79500110c8e3d28008863f1e8c00443158f3a0022189c5f700110c462fa8008861b17c400443098bde0022183c5ed00110bd62e2800885e7170c004408b811604220e6c01b276106de82181cd21b9046605890e48117002401181b7024e0494045920301da0bcc08e811920610bbe103806f05f9097600484a504d606ca103c00924060c048ad82fd0236463c5c041b38012170c4a7882f09ae0b6c965408b8012008c0db812704d6047401181b7024e033409280dd01da0bd41778119011606cc35c8306811700240118207036e049418482a709ca047409380ed02323adc03a8625039e03c418280cb0b8612bc07a808b0b1a1d9c9cd825d207e220c8a2901d139e3b02184c009023a008c10381b7060a049c066812501ba170c26684c501e21acc27280ed01d60bd417781190c4a073c183808b1fa61b4c2c685190c350c1e0d985cf0a5e28b2182d203001106de0db802301e6123424382fd8012170c8ac811b11b506de00480230b8603cc17e826b036d0bf601182fd01e60c0600485c31586236c08d81b685fb002401185c305ee175c8ac84a5023613bc494922485ef008c00485c304d6)) (q (ReplayFast.packedGroup 6 0x5ba057c04b004a0d3c19e80a9037e06e402b901d041a046c829828108122d2c17e83f281530d3c19e808f854e22cc07e404b811e0cf402581c30cde02a200ec725003a05e2047c33d0386012c03e834f010a0c6419d827e810b0494153824f09ca02dc3804075867a01f4092834f0cde0a9c03a84e508c20d8c0e6865d000a015413a404b8386049c0258085099a0dea042c04b0386049c06580cd0736084c1a78025067a474433782a7116602d2025c1c3024e032c066833d00963c2c99482248097070c09382f3015a0494012833d069e012c341889501ca021433782a700ea13941ac9351071604e43b3876d221e0f6403140858d46012e0e18127019602b419e822523a605c402580630676093a031c34f011e00dc0fc82c5094230f2025c33d0386049c06592af23a6049406e834f072e314c03180bd06f207e40f0804a80c7410470c82431f85012e01b8c03075630f2012c42b00c60894094833d069e018c05782770856009416390270dd6035409e402582520cf41a78063015e186413b842b0256009409381490dd604f402581c11b1e02140aa839b03210216215829d008e4cbc4f991110cda041c04283970c9e148c00e829a82ab0cf413b8063069e02bc09480250c3207c400d8292809704a419e827700c60d3c057842b004a052430c8ddd009609046d5404b82520cf413b8063069e02bc095842b004a0524375813d25ce18646ee84091856049c09280a318fe011c0aa81c51b3605644ff8333009636f20acc33d04ee018c1a780af025200940928127014604ac21581490dd604f497386191bba1024615804702aa0a7410041579f6209fa0aacc2901ba01c40148173075627fa012c1c30372009466e8f1b1e52090411d8eff1cce3c4a012c33d03860dc40df834f02ae1814300862f1c4605540ac833d038619bc0dc834f004a0df412c402583b200920accbd113fe30341c2871d20c10556198894518a605520abc33d0cde19b4327833b0e0505560aa833706663fca0aac9f71fc104ae19e818d01a640a40e181bf0372417c76f8f3506e21024095815706fe431c4ff862f040104a619e834f00c602bc13b84b70972034c72581b902363cd40eb8e8a815f10ac18c88b305ae08948c784610e0203c43068601027a062411784b702b23ffc5e390f080c70cf430c842b069e03d434180e5015e12bc17981e7024e04940948319116601d48c7846106b2374c6e186251c2e190c32e829f026e1ba413a8d9f04b60ce403181fb110104a60f38127015e12bc19e861904ee10ac0c68205010a08846c78039139e148c42e9147025206ec6cd812b02aa0be4181821b1b5504a66c78125024e12bc0c681c51bba01c40ab81290c49088619e81e70856081404280af0c3209dc0e08ddd08560a9c316838b05821d440834205815e1d9c1c541e7815e0cf4215834f05dd075608d83c4815f0cf405b861908560d3c0578e1b063209fa057c33d016e0d3c05781d503c62eb40e641d584ee4312057c33d016e0d3c18c80af07810646092833d000a034c25b8191054e139411282d883230cf413b834f03220c6416e41af835e09dc30c8ddc835f376c487904e8323030c19d866e8293052413b86191b9905266e5890f2031001606186e3000a0524337817181a61bac0788dd3121e49dc8134149800a0644078812509ca0a9c0618f0b032203c40028125033a0d92002c171029200140618191058e03c4037918f036e0c1c26e41918dc6030c3374149829205c6061816f958e0974180414d84ba16320a4c0c306f605341a786e30cde05220a6c01b0dc6030c2c681c3010e19bc53d80f1231e0ae4375901d04ee409a061c33d040a011424880c306f605261d2892b201e1bac83440c3808a124406180d586761c1a061c563067a0d1c022807f02320dec036c92b006e01b42df814c80db0b1401b814903ce30f403681af0fca26b2022c33d02c2035419e80450116081407a80c301c209ec04580e1048e090c1bd801b074a107475140c381aa049419e8045011608141a380c302e20e9411440c381aa049c09280a3067a01140458205068e05bc37581d5018617641fa848b0322089457180d882df0494093833d008a022c102816f09ca067414882a71cbe0d9206ac33d008a022c102822d04420354092812705a6373c0b7829105790b4e09286eb0186374c6ec8315032103561d2892b01aa1bac6e442bd8dd6380a114c6eb05a5035606a8dde84430dec0f741d5832a067c74b4045867a0884022812503aa122c3838701064606741d28d1083ab0464092804504421b8c1028347067a03d415e81d504524b9c495819505aa31247934229824a049c1d283a106460fdc3818295045206747ae87b9033e08f475942bd824a049c0b883230e061c1c148c19d22220d920b8c3a51256058c62481951e55058e0cf81a91d9901160938125008a1094191870722223e7c1ff4045824e0cf4148804502e2058a148c2bd0232049c102833d05220124065892b1bbe362c16a84b70d910a4615e8119052206d43074291824e04940518071005205c60b88290857b0cf41d24221867a0584371820501ea08846c4827b9d7e075475e848b1d8108863718205067a03d413d87070916088415e81d5067e067c08e433f874a24ac80542bd833e04741d2892b2011088607a8dcf1b96) (q (ReplayFast.packedGroup 6 0x4c7a02ec8b307520adc1d640598016110421790da80af0e2c00590dc801b00341904055806e00940e581c706ea00c44b881f502660f4421787491dea0d4c9ad4037804a00c41a7811f0416072c1ce831b02020b0c06f889926b500961ea8005800a0cf41a780e1004a0bfc0218ac3018d00960028031067a0e440308307069e0094028803700160ea48ac822500d20e3401e9207034e1ab4077403792e2355c84990b3045614e41d48225075a017486d402580de0cf41a788b3000a070c1c8809726be00f41af800b046d00160308031072205ec0488007010e0d3c0e1866f016a081c04a800506d6463c02b80f1064e00dc09e805500b10016030809102f60d3c0438207012a0e4401881c30cde02d41ad81bf000e40c40128409212609ac002810f1ba2046c275911d095a02f203ac3af05e6033a030c07507160c4c19e806080eb05ec0488007072219bc86e406185fe0e44018816702760a24090403181d60ef40188a0904a601843a4831f21f9018605981df039100c607b83c7067a0e44003803107360e6403080750cde049496692f326760fba07bc3f907220c7c94a934307160dca075c3c701c30cf41e640df8aba126433888a281bb15e40ee8b6481af14542c6408f8b1a05ea029c0eb0789005e00b833d011d005e00b8347116e0d1c02940178092163406b863b087a005c00a8124802f06141f280d9002e45a206bc5d903e6112203cc127031a16342ec80792726033410b4079831a16340c285d908fe01e435f8183003e089406c888907b60a0c06b8265069a4d52029c58d0a9a0a9c0298f8c81ab18ac17389c8819708e46fb40c799420ea2006cf0b0326003205ed34904f902b60568002801b0bcc19583432596031c008800d05f502be4878238815b056c81840519e76014479640a1852a0752040c28d1e6d014613b8f32801f02040288811015e02b4054854d02fa02f41a78f0b1c06003c065854d069e3c2c0fe91ef041e038410a83230e0e0bcc26180a10a91003e78580cb03fa04248f783230e0e4b2c44a8705001e03da040c051102202bc2a680ad02fa02f41a780a91e160204065c4f3041e02aa05ecd931dba243c77240af8b1a02bc02880ad06fa02a440881bb017a08fc4b840bd84a60a5c785813301720d849ae40af815a02a40288811017a16340bb80cb06b60c1c05780d51f1902be1d68113015d035602484c5255e0c2c3028948819701441e080bd95123e7446c85fd070e10a417983588173436c70c890f218502b60568051017202f41a79236818f130c08940bd815a014412580b988864b2c34e40af821a03ea056c0a900a220447858f9500923e3449f84c5255e1804056818503760b3c9ae40ada55e3c2c1a7854907860ee40fb830b065a01dc1d08718815301444088127011f0124957860508523e340928071061602ea029c4c506ba049403882c880a30144153854d116616340dd935480a306e4054923f0082014c01e87db00a215342a28085004610840d0808f01be290401240a9837248fc01e835e811f041455b82b8810b0aac7724053a30a0d041d882a70a9a093413a808f010a0df4029408f854e15344b88f9d049a4ea4305860104ea01e40c585a5026502162a681730b19018e1478d9e801f1b44007404ba1ba43144878e1a804b00948344035824a048c03788ce804b414c13b905c803b254c32a80b8800f0cf41a78025009600d400382e10632018c97380850372251427180a9003a0e3c8048f27209e3f7c16583390a72053a00ec08f0c9e0072054c2e120ae023c3288fed04764082047c0a90cd90216025806325ce0cf41a7800706320b8401a8149035e102404284e3020d02160ab801c80c70cf43378007806a012c19e8063010e001c78591c70c0249c40a940078096001c9738035004a0d3c80e80ad010a0ca466740858e9205e4854400780c606e40258025069e0cf4003808502361354047901d058e1bac09e84bb1c89023e19e834f004a012c03181b9000e021408d84d5010e22cc0f1918f0c02076c7de8152810b0cf41a78025009600d403181b9000e021c0918085011e463c1a084ef014e042a047d01d058e1bac1be874900aa42a2042c34f067a0bba003c0850246066c00381452039021608d8085016e42aa042ca1f203a414c2d684a904fa4d2488d80ae80c7012c012833d069e023c19e804b006a0494063860118e64d5201ac063009600d41a7833d017a031c04281bf0372015c06585a10b463884130827c81970d0419d8310810b0cf4127835b060e0212063c2db255d02160928127010a0a9c065869102ca071205ec063006a012c1a7833d0c0a180405e8127024a093c1838329085e031c04281ff25f5031e03e86370d224b5438040bd80c600d40258025067a05bc80e9053015e18e406a40af84823e6a056c40920a5018e0258035067a018c0dc820101530bd419d89f080c70cf41a7831905c2012c0128149035e02a4100829d00c502a619e82e1004a0d3c18c8149009606bc0938125014605dc0b98029008e018e12382411b5100d619e866f0096009403188a507ee10941da80ad0152021c0dc8034815b105c18a88a5069e0cf403e82db255e10bc0ec81b90d22049a031c04b067a02bc785807d05b6445c96580b5024e04940b880ad018e1a4403181c5273a4c6c35a40b5867a) (ReplayFast.packedGroup 6 0xc7476d90b70072147c31382308017002c01481750cdd002e0bd800b004e001c17b817b0066004c183800f0016009c0038019006a014200cc17b00260c1c0058007003200d601a85430a420d6200cc18f000e00640138d5d010900ce01480330762009c0bd800f00c6001c045819500160a9c2a58543024a07941598c85030100ce01382a7024a1394093817b0016038c38083070d0602dc07284c71e11009e013807c8053001c1ae808e804f05ec003814c804b098c10e82cc804312e4024401d81aa0be41d240138626004c24890dd0026121c0508013003a12341a38491000e0a5408c812311e6287c62490ab1cb23bc425c81a103a62d6c83d8523004243ec20c8324804304dc00383450309007600e8013091a124400080210236046486e8295143e009c03280f5208600cc0c7819721f23bc483d819d004a0c92013c707036e04f401384b92155009e72384b71cb9009631c8ef48043004c2438024803b004c24384912189004e003808f002600f4014802704ee001c2a7801d004223947fa4021802600f4013802904ee431473a8fa7046a40b200ec013007a00a40138277218a00740104029879a00a4855403d800e15340474027a06a004c86e8e750006009c8378e6d046a3fea013c01321ba39d400182412069008621583130922004c01082771cea39b48168ff5046a3e9a010d06504ee4162009c02702f600f400984e500421c143e887028043001c0108013052a05ec2c6811b0366008c01e806f000219bc0c7924f1de1004e010803d00de004c091403d800e023c003802100020d7401e803f0712008a01fc17b000e063c0208ee0807b0d74003803d004200041c48023031e065c01f40419e96493a01fc17b009601a402b82771dda00fc0204057a49e3b62025c8bd077d01060bd80071dda41bc7a5937e807b0084013802980520d741c48ac68053002c0bd40278042018404e8021804e383470d80210ca6002401e4021804e386c10880271c3600a470680411bfe3c046f880d3096e012c27280ff024a0082025c0271c361c0c3374041889600f6780827e8053009c70d8029191a383401e827f0c62015a01ec02905e600140204027805200f486e8027001207a2013c029004e19bc00282731abe01641548022807b00a4000803d0096001401382730cde18646a5825100b3194c1798225094a1bd412f8cca8097243c01486311e02012c6a98057800a0eb405d866f01ae0aea025c0051e020bcc020c273062100f630c8029000a42ac01e80231ee20a1201ec029000a16346b68377009500a60f68209005200f486e80b11c3500f60f6820921d200a6014835d06120bcc7804029870603e2000cf4107160c4c02080011b4618647a48f011e5d000602080050046016403788c505be3cbc7a48057115e292c7928f0f00b603d40008e2b002700f401440018c5600ec1a084b904de096c44191450f9a088c00080bf028e027c0098e9e80b7001404e4059810229fc7a44041808212447a44041808212147a4404180823c941538da31e6e016c7978115022e00cc7a691791e9d015e79286e30dd61ba47a692831e9d01062458f48803b0dbc020803f000a105c0548255125600740a5880480ab07bc00d82a480a70bb415140499cae38a429c8e4880870e94039400d869a0612005c0050b1900261a08009001a492c179800b08fe0c32005c00b0012003402a84a506820bcc18680430b1a3c2c0c98f08808701bc021400d80120d041799159001a01bc01e8029090e0c32014c099000e025a006c04900aa0034014404985e6089400483410ca618b4731830c80130eb40058009044a45e402c40098752002c18280530716002419783ad00ae0154252802910120a62014cd2d12420d22004c38b075a0c1402b83a90016014c0148055094a0bcc2578859009203d4004816b011e07cc14c80bb1b2e0fbc0658d2d1f5a09b449086491f85015e37c83ce80930bcc42c804907520c1402e92af00ae0eb41c5802901760c141798859009201740748fad0dfa0ea407780a30016014c02a84a500ea397c14c8283062e10340554075819634b41e485390b5e0afa02ec3a900160c140298055087a0a741f780af1409014e179855b05422162014c34105e600a4002830c80530ea40e781d101ca1a0c11282f310b20124014806900e207dc8ce811d05e603943418859094a073c0e88225009200a402980aa80b30ea417991590ab60a9a02bc00500aa0bcc42c82250ab6122c9aa405580aa01ec02b802b839e00ac312838c80af0bcc1a0830d00aa015c27884a505e611fc784805c80af0d041798311063e0154330822507fa0bcc1a0805500f645641868005044a1a0c07280bb0a32189405540438702120c0218007013100de01b8769005e09146e94037806e3e2202ac3a9033a0eb201bcde10486403a018c49502a1009614a83c4801b08940cd835e80170014182400782f6001619e800501c2003a002c33d072219bc00280070015001619e8005069e380c00688b31ff208f4818400b867a002a006c33d000a0a9c78580ac800b06e4002400b872219bc01b8055004a0df4018897102660e4402b800d001608ac02c9092801b0e441838075001a0a9c13a822522b2197435793a708c101d6459805d01721b041d6400d9e160d040c68193001a02ec03a80b901a2)))) (q (q (ReplayFast.packedGroup 5 0xec118401f8ae2005a00cc3bb10a9005e009800701e5004e00c800f0002005c0098d9d0052007c6ef800b068e001c0c78d9102c2063c6c882670636061c29c8e0b06a60d92014c36f055a006200fc0191bbe36740038125031e36441d0831b015a44041b24013803e00a4005801306b612441a3802f000e0c541d19068805f1d2486d80070762014a014c3930031007e00c8393002e002c00c8001003a007c24883d6803f00a40058013011a0d6c1838491000e006c01783dd1aba4e6c00f85b320d206f418d815f020a19e443b834b01821c4c157822707fa2ffa017c007074a107415c402980260d6c1d84017802e0004005802900060ae424886ee8053005c005834700020074014802f003206c4064402f87a6377a014c00b068e001c24889dd0bb21f2a00bc00b068e000400e8007002e1244736800d06ca049c013c0392221005e0058017068e001c0c283510209005e0058119068e000400e8007001a005c093812300260224046835b060e04d40498131018613840788701028607ba00bc00700160d1c0068016803b002c0e881cf0466320200bc00b0336030c023891d062e029400480d8800301fc00e8027000200bc09380290066005c153403380fe04940388127000e39b4019804710d2444426c891d081a1ea2019c07f06c900a6013801d00523c740cf8e9b0066017c9c7403380523cea017c027005200bc0d58f38805f007403f815d006201fc04d863106ca013c00484488003437400e802900660004133802f000e0e8c1d2807f069a3fec1b2823d1a3e00e648e8c74800300a400e90dd1cda0002019c07f024d00be78e823d1e29005e005832f008a0d1c00b863f00f1007600380330116008c0178039003a41ba01cc03300fe00e2017c03300fe00bc01cc01902b900be0198019007201fc01889dd048e091403b8d1f1e0600ba01cc0291e3a091c7954033835200ca01ac01b2472057a019c0291e5601fc0928127002a058a014c195004f006418980070116008c03f815d003b1be41d640198232002a007c00f1be640940058007024a049c00c8119004603341754019832a067c79880151db5003e005800f092242ca007d0b32162002c0098007091e420c00c80291db600747f78027001e000c42e8633137e0c748a382f9216e218c798874f21724a241aa832307450076858800b091e420c0148edb0a3e00e400c808d0112004c8128d4f000e45cc32a8e61084a10dc00190b504e20072014c00b003242c4044805f0006009c43b9173217210940de874f216d009e81282351fdd006682d8013000e0cec1c9808a801f409400582350476000c82d89bf00be) (ReplayFast.packedGroup 4 0xc4318800305b60db2001c003001a0e54005400d8016001c2ec89e0800704940b68071005602ea000c017001a066400990cb002600340b4800f00ca005c000800b002a3804817848f032e063c84890671dc6017c001801d022221dc11a8ff6803b000c0058007025a21948a2915f16a212bc0b082f9139209a40d293b4802b00340cc8016801b004c1dd8017000200bc0068d9d1aee3ce41c881a31d36005402f8003003e3c5443b811101b900560178f3b001b004c00a90cb002a004c003800b000238040468391005a23cc0978ee3001e026c7fb80670c9a08644329145205e0074247800d004e046c6129091083200a44df830f219e15444e74027a05e048c0138c24802b005c0d18014805b0eec189800b000e0e5442a802d07460c5466f81ea802b00040198125024e00546c840338016001c019812f0406491c11940338722004c04d8ebf1d6a08d40018ee50c6610649448ee90e9e3baa017c013002e000401980391bbe419c017920c8073004c00b80010072380401783ca807306b400b40339e5606b479c402f8016023400380da80533f1c7cc8030803f003c005848f002e007c2bc8467046a406a00fc01f001e005c2bc80670016193410f8865228a123c01482e5213100a6033800b0c9a087c4329145091e4a2430f82352036)) (q (ReplayFast.packedGroup 3 0x49c00d81a50046049407380d90bb2467400882f50ece003426f80350c5a0ba2000c00b06820c7c1db848d0922121c00d80070012008c0008767001e12b45ff84e10205003e003800900460d04275811b004a0b8a000c341076e002c000815f018500060058341063e0edc2468491090e02342b1801b05ea002446393b126de1db440380830d6210bc007800104ae0bc2000c00b118e0024000800700460d041969213273606942d9813f03de061c171802107b1003e041800b011a01fc00380090046231c0da83a500da010c026936924e20ad4158819d08422f341ab83c5223a029c4c2400d818a16ca001c01902ba) (q (ReplayFast.packedGroup 2 0x161a08005076d000e004814080030d041b3800306fa0002001c00b068e0cd422b83b305160a1c1dd82790006215413080ed011a05fc929400185a200241a0800b000e0c7c1db801b0002003406183a5083a208c01b400d824a039c093801b000e0024011800d034a03642ec80550491003600480070682) (ReplayFast.packedGroup 0 0x341076200040018009000a01ac01140038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32986 : (runProg 6 (evenMask 217) (s32986,get4 s32986 0) p32986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7619 u52 52),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4650 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z5658,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),(R Z6856 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3689,Z7728,(R u20 Z160 20)⟩,⟨Z1121,(R Z4869 u106 106),Z1121,Z1121⟩,⟨Z1847,(R Z5998 u104 104),Z1847,Z1847⟩,⟨(R Z2731 u125 125),(R Z7115 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u16 Z361 16),(R Z3980 u78 78),Z7846,(R u16 Z361 16)⟩,⟨Z1323,(R (R Z5095 u78 78) u106 106),Z1323,Z1323⟩,⟨Z2049,(R Z6402 u88 88),Z2049,Z2049⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7312 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4174 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u60 Z1423 60),(R Z5436 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2273,(R Z6740 u104 104),Z2273,Z2273⟩,⟨(R Z3235 u64 64),Z7512,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R Z7650 u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z945 20),Z4719,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5711,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6887,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,Z7752,(R u1 Z195 1)⟩,⟨Z1158,(R Z4909 u78 78),Z1158,Z1158⟩,⟨(R u45 Z1879 45),Z6074,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2773,(R Z7203 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4052 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1352,(R Z5116 u78 78),Z1352,Z1352⟩,⟨Z2152,(R Z6466 u88 88),Z2152,Z2152⟩,⟨(R u126 Z2990 126),(R (R Z7337 u52 52) u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u16 Z577 16),Z4366,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5488 u106 106),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6774,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u126 Z3305 126),(R Z7533 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R (R Z7676 u52 52) u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z1000 20),(R Z4762 u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1759 u106 106),Z5743,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2574,Z6990,Z2574,Z2574⟩⟩,⟨⟨Z271,Z3817,(R Z7782 u52 52),Z271⟩,⟨(R Z1199 u88 88),Z4974,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,(R Z6186 u88 88),Z1950,Z1950⟩,⟨(R Z2811 u39 39),(R (R Z7232 u52 52) u88 88),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z466,Z4102,Z466,Z466⟩,⟨Z1384,(R Z5138 u78 78),Z1384,Z1384⟩,⟨Z2215,(R Z6546 u52 52),Z2215,Z2215⟩,⟨Z3044,(R (R Z7376 u64 64) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z607,Z4470,Z607,Z607⟩,⟨(R u93 Z1493 93),(R Z5552 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6811,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,(R Z7554 u52 52),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7702,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4840,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,(R Z5839 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2617 113),Z7054,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3859,(R (R Z7811 u64 64) u104 104),(R u15 Z314 15)⟩,⟨(R u20 Z1220 20),Z5015,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2019 103),Z6266,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2835,(R Z7264 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4146 u78 78),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1406,(R Z5161 u78 78),Z1406,Z1406⟩,⟨Z2241,(R Z6630 u52 52),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7496,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4531,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨Z2435,(R Z6833 u52 52),Z2435,Z2435⟩,⟨Z3425,Z7579,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7633 u88 88),(R u1 Z15 1)⟩,⟨Z908,(R Z4656 u106 106),Z908,Z908⟩,⟨(R u16 Z1623 16),Z5667,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2510 113),(R Z6860 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z174,Z3708,Z7736,Z174⟩,⟨Z1139,(R Z4883 u106 106),Z1139,Z1139⟩,⟨Z1854,Z6014,Z1854,Z1854⟩,⟨Z2746,(R Z7131 u52 52),Z2746,Z2746⟩⟩,⟨⟨Z365,Z3998,Z365,Z365⟩,⟨Z1330,(R Z5101 u78 78),Z1330,Z1330⟩,⟨(R Z2054 u39 39),Z6414,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u49 Z2895 49),Z7316,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4187 u78 78),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5449,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6752 u88 88),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3258 u125 125),(R Z7516 u52 52),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R Z7655 u88 88),(R u65 Z34 65)⟩,⟨Z982,(R Z4744 u106 106),Z982,Z982⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5718 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6926 u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R Z7757 u52 52),(R u65 Z232 65)⟩,⟨Z1169,(R (R Z4914 u78 78) u106 106),Z1169,Z1169⟩,⟨(R u109 Z1906 109),Z6090,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2777 126),Z7208,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z406,Z4071,Z406,Z406⟩,⟨Z1356,(R Z5121 u78 78),Z1356,Z1356⟩,⟨Z2159,(R Z6486 u88 88),Z2159,Z2159⟩,⟨(R u60 Z3003 60),Z7344,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4394 u106 106),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1469 29),Z5511,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6796,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R Z7539 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R (R Z7684 u64 64) u88 88),(R u65 Z68 65)⟩,⟨(R u20 Z1010 20),Z4800,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1763 u106 106),(R Z5770 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2589 49),(R Z7003 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z3822,Z7789,Z285⟩,⟨Z1205,Z4986,Z1205,Z1205⟩,⟨Z1967,(R Z6202 u104 104),Z1967,Z1967⟩,⟨Z2818,(R (R Z7237 u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨Z475,Z4118,Z475,Z475⟩,⟨Z1390,(R Z5143 u78 78),Z1390,Z1390⟩,⟨Z2222,Z6562,Z2222,Z2222⟩,⟨(R Z3048 u124 124),(R (R Z7387 u52 52) u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4494,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),Z5577,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z6818 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,(R Z7560 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R (R Z7706 u52 52) u104 104),(R u65 Z115 65)⟩,⟨Z1095,Z4848,Z1095,Z1095⟩,⟨Z1822,Z5856,Z1822,Z1822⟩,⟨(R (R Z2676 u84 84) u124 124),Z7085,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z332,Z3864,(R (R Z7822 u52 52) u64 64),Z332⟩,⟨(R u29 Z1261 29),(R Z5037 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6350,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2850,(R Z7269 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z512,(R Z4151 u78 78),Z512,Z512⟩,⟨Z1410,(R (R Z5174 u78 78) u106 106),Z1410,Z1410⟩,⟨(R u60 Z2245 60),(R Z6658 u52 52),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u126 Z3196 126),(R Z7500 u64 64),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4536,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1557 29),Z5613,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u64 64),(R Z6842 u52 52),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3451,Z7586,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3514,(R Z7638 u88 88),(R u65 Z21 65)⟩,⟨Z929,Z4679,Z929,Z929⟩,⟨(R Z1654 u88 88),(R Z5688 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),Z6864,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3716,(R Z7741 u104 104),Z185⟩,⟨(R Z1144 u88 88),Z4890,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,Z6038,Z1864,Z1864⟩,⟨(R u126 Z2762 126),(R (R Z7151 u64 64) u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z369,Z4009,Z369,Z369⟩,⟨Z1337,(R Z5105 u78 78),Z1337,Z1337⟩,⟨(R u45 Z2084 45),Z6430,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z7320 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,Z4318,Z567,Z567⟩,⟨(R u60 Z1432 60),Z5464,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2297 45),(R Z6756 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3263 u125 125),Z7520,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R (R Z7661 u52 52) u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R Z986 u84 84),(R Z4753 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1730,Z5724,Z1730,Z1730⟩,⟨(R u113 Z2551 113),Z6952,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z256,Z3763,(R Z7769 u104 104),Z256⟩,⟨Z1187,(R Z4920 u78 78),Z1187,Z1187⟩,⟨Z1925,Z6118,Z1925,Z1925⟩,⟨Z2783,Z7216,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R Z5127 u78 78),Z1360,Z1360⟩,⟨Z2189,(R Z6502 u104 104),Z2189,Z2189⟩,⟨(R u60 Z3007 60),(R Z7362 u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z593,Z4418,Z593,Z593⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5532,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2326 109),(R Z6800 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3321,(R Z7543 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3618,(R Z7689 u104 104),Z87⟩,⟨(R (R u20 Z1015 20) u52 52),Z4807,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R Z1788 u39 39),Z5782,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z7017,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3826,(R Z7801 u104 104),(R Z294 u78 78)⟩,⟨Z1210,Z5001,Z1210,Z1210⟩,⟨(R Z1971 u104 104),Z6226,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2823 103),Z7246,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z479,(R Z4135 u78 78),Z479,Z479⟩,⟨Z1394,(R (R Z5150 u78 78) u106 106),Z1394,Z1394⟩,⟨Z2229,(R Z6578 u52 52),Z2229,Z2229⟩,⟨(R u60 Z3056 60),(R Z7397 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4514,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5589,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6822 u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3382,(R Z7568 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,Z7714,(R u65 Z125 65)⟩,⟨Z1108,Z4853,Z1108,Z1108⟩,⟨Z1829,Z5962,Z1829,Z1829⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7089 u52 52),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3880,(R Z7833 u52 52),(R u103 Z345 103)⟩,⟨(R u93 Z1287 93),Z5047,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6362,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2865 u52 52) u64 64),(R (R Z7282 u52 52) u64 64),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨Z536,(R (R Z4163 u78 78) u106 106),Z536,Z536⟩,⟨Z1414,(R Z5182 u78 78),Z1414,Z1414⟩,⟨(R u60 Z2252 60),Z6674,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7504 u88 88) u104 104),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u16 Z789 16),Z4552,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5620,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6847 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3456,(R Z7599 u52 52),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R Z7643 u88 88),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),Z4696,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5701,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6872 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3725,(R Z7746 u104 104),(R Z191 u84 84)⟩,⟨Z1148,Z4900,Z1148,Z1148⟩,⟨Z1868,Z6058,Z1868,Z1868⟩,⟨(R u126 Z2769 126),Z7177,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u16 Z373 16),Z4032,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1345,(R Z5110 u78 78),Z1345,Z1345⟩,⟨(R u109 Z2128 109),(R Z6450 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2950 60),(R Z7332 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4336,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1445,(R Z5474 u106 106),Z1445,Z1445⟩,⟨(R u45 Z2306 45),Z6768,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3298,Z7524,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R (R Z7672 u64 64) u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z992 20),(R Z4757 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1736,(R Z5737 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6982,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z3801,(R Z7774 u104 104),Z263⟩,⟨(R Z1195 u88 88),Z4960,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨Z2796,Z7224,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z452 65),(R Z4094 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1380,(R Z5132 u78 78),Z1380,Z1380⟩,⟨Z2209,(R Z6530 u64 64),Z2209,Z2209⟩,⟨Z3038,(R Z7370 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z600,Z4451,Z600,Z600⟩,⟨(R u93 Z1487 93),Z5545,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z6807,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z7547,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R Z7696 u64 64),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),Z4822,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1797 103),(R Z5801 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R (R Z7026 u52 52) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3831,(R (R Z7805 u52 52) u104 104),(R Z298 u78 78)⟩,⟨(R u20 Z1214 20),Z5006,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1975,Z6250,Z1975,Z1975⟩,⟨(R u103 Z2830 103),(R Z7256 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z488,(R Z4142 u78 78),Z488,Z488⟩,⟨Z1401,(R Z5156 u78 78),Z1401,Z1401⟩,⟨Z2237,(R Z6610 u104 104),Z2237,Z2237⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7492,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),(R Z4526 u106 106),(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5601 u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2411 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3413,(R Z7574 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R Z7721 u52 52),(R u65 Z129 65)⟩,⟨Z1116,(R Z4861 u106 106),Z1116,Z1116⟩,⟨(R Z1839 u52 52),(R Z5982 u88 88),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2713 113),Z7093,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z3884,(R (R Z7839 u52 52) u64 64),Z356⟩,⟨Z1307,(R Z5090 u78 78),Z1307,Z1307⟩,⟨Z2043,Z6382,Z2043,Z2043⟩,⟨Z2871,(R Z7308 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z547,(R Z4169 u78 78),Z547,Z547⟩,⟨(R u20 Z1418 20),Z5422,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2258 60),(R Z6719 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3211,(R Z7508 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4596 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5653,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6851,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3465,(R (R Z7606 u52 52) u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R Z7621 u52 52),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4651 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1604 u79 79),Z5659,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2507 113),(R (R Z6857 u52 52) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3690,(R Z7733 u104 104),(R u20 Z161 20)⟩,⟨Z1127,Z4870,Z1127,Z1127⟩,⟨Z1848,Z6002,Z1848,Z1848⟩,⟨Z2734,(R Z7116 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z362 16),Z3990,(R Z7848 u64 64),(R u16 Z362 16)⟩,⟨Z1327,(R Z5096 u78 78),Z1327,Z1327⟩,⟨(R Z2051 u39 39),(R Z6403 u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7313,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4175 u78 78),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u20 Z1424 20),Z5437,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2275,(R Z6742 u52 52),Z2275,Z2275⟩,⟨Z3237,Z7513,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R (R Z7651 u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z962,(R Z4733 u78 78),Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5712,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6889 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R Z7753 u64 64),(R u65 Z221 65)⟩,⟨Z1161,(R Z4910 u78 78),Z1161,Z1161⟩,⟨(R Z1894 u39 39),(R Z6078 u52 52),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z2774 126),Z7204,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4062,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1353,(R Z5117 u78 78),Z1353,Z1353⟩,⟨Z2156,(R (R Z6470 u52 52) u88 88),Z2156,Z2156⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7341 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4370,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5489 u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R Z6778 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 Z3306 126),Z7536,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R (R (R Z7677 u52 52) u64 64) u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z1001 20),(R Z4763 u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1760 u106 106),Z5746,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,Z6994,Z2575,Z2575⟩⟩,⟨⟨Z273,Z3818,(R Z7785 u52 52),Z273⟩,⟨(R u20 Z1202 20),Z4979,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1956,Z6190,Z1956,Z1956⟩,⟨Z2815,(R Z7233 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z469,Z4103,Z469,Z469⟩,⟨Z1385,(R Z5139 u78 78),Z1385,Z1385⟩,⟨Z2217,Z6550,Z2217,Z2217⟩,⟨Z3045,Z7381,Z3045,Z3045⟩⟩,⟨⟨Z611,Z4474,Z611,Z611⟩,⟨(R u93 Z1494 93),Z5554,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R Z6812 u52 52),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R Z7555 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,Z7703,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z4843,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R Z5843 u106 106),Z1818,Z1818⟩,⟨Z2660,Z7082,Z2660,Z2660⟩⟩,⟨⟨(R u15 Z317 15),Z3860,(R Z7813 u104 104),(R u15 Z317 15)⟩,⟨Z1225,Z5016,Z1225,Z1225⟩,⟨(R u103 Z2021 103),(R Z6270 u52 52),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,(R Z7265 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u106 106),(R Z4147 u78 78),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1407,(R Z5164 u78 78),Z1407,Z1407⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7497,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4532,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1554 29),Z5608,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2448 16),Z6839,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3427,(R Z7580 u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R (R Z7635 u88 88) u104 104),(R u1 Z18 1)⟩,⟨Z926,(R Z4670 u106 106),Z926,Z926⟩,⟨(R Z1628 u64 64),Z5668,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2511 113),(R Z6861 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,Z3710,Z7738,Z178⟩,⟨Z1140,(R Z4884 u106 106),Z1140,Z1140⟩,⟨Z1858,Z6022,Z1858,Z1858⟩,⟨Z2750,Z7140,Z2750,Z2750⟩⟩,⟨⟨Z366,Z4002,Z366,Z366⟩,⟨Z1331,(R Z5102 u78 78),Z1331,Z1331⟩,⟨(R Z2055 u39 39),(R Z6418 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2916,Z7317,Z2916,Z2916⟩⟩,⟨⟨(R Z564 u79 79),(R Z4188 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1429 60),Z5454,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6753,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3259 u125 125),Z7517,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7658 u88 88),Z35⟩,⟨(R Z983 u84 84),Z4745,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1712,Z5719,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6931 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3760,(R (R Z7758 u52 52) u64 64),Z244⟩,⟨Z1170,(R Z4915 u78 78),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6094,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2778 126),(R Z7209 u52 52),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z5122 u78 78),Z1357,Z1357⟩,⟨Z2160,(R Z6487 u88 88),Z2160,Z2160⟩,⟨(R u60 Z3004 60),(R Z7345 u104 104),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4402,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1470 29),Z5516,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6797,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,(R (R Z7540 u52 52) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R (R Z7686 u64 64) u88 88),(R u65 Z69 65)⟩,⟨(R (R u20 Z1011 20) u52 52),Z4803,(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z7004,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,Z3823,(R (R Z7797 u52 52) u104 104),Z286⟩,⟨(R u20 Z1206 20),Z4991,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1968,(R Z6210 u52 52),Z1968,Z1968⟩,⟨(R u103 Z2819 103),Z7238,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z476,Z4119,Z476,Z476⟩,⟨Z1391,(R Z5144 u78 78),Z1391,Z1391⟩,⟨Z2223,(R Z6566 u64 64),Z2223,Z2223⟩,⟨(R Z3049 u124 124),Z7390,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4495,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),Z5580,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),(R Z6819 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3372,Z7564,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R Z7707 u104 104),(R u65 Z116 65)⟩,⟨Z1096,Z4849,Z1096,Z1096⟩,⟨Z1823,Z5859,Z1823,Z1823⟩,⟨(R Z2677 u84 84),Z7086,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z333 103),Z3866,Z7824,(R u103 Z333 103)⟩,⟨(R u29 Z1267 29),Z5042,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6354 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2856,(R Z7270 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u15 Z518 15),(R Z4152 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1411,(R (R Z5177 u78 78) u106 106),Z1411,Z1411⟩,⟨Z2246,(R Z6666 u52 52),Z2246,Z2246⟩,⟨(R u126 Z3197 126),(R Z7501 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4538,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1564 29),Z5616,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2467,Z6843,Z2467,Z2467⟩,⟨Z3452,(R Z7591 u52 52),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R Z7639 u88 88),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),Z4691,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1655 u80 80),Z5693,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),(R Z6868 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3718,(R (R Z7742 u52 52) u104 104),(R Z188 u84 84)⟩,⟨(R Z1145 u88 88),Z4893,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1865 u104 104),Z6046,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2763,Z7165,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z370 16),Z4012,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1342,(R Z5106 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2089 45),Z6434,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2942 u125 125),Z7323,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z569,Z4322,Z569,Z569⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5467,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2298 45),(R Z6758 u52 52),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3292 126),(R Z7521 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R (R Z7665 u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z988,(R Z4754 u78 78),Z988,Z988⟩,⟨Z1733,(R Z5732 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2552 113),(R Z6959 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z257,Z3767,(R (R Z7770 u52 52) u104 104),Z257⟩,⟨Z1190,Z4952,Z1190,Z1190⟩,⟨Z1927,(R Z6122 u88 88),Z1927,Z1927⟩,⟨Z2787,Z7217,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R Z5128 u78 78),Z1368,Z1368⟩,⟨Z2197,(R Z6510 u52 52),Z2197,Z2197⟩,⟨(R u60 Z3009 60),(R Z7364 u52 52),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z594,Z4422,Z594,Z594⟩,⟨(R u93 Z1484 93),Z5537,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6804,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3325,(R Z7544 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z7691 u52 52),Z88⟩,⟨Z1042,Z4808,Z1042,Z1042⟩,⟨Z1789,Z5785,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R Z7021 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3827,(R (R Z7802 u64 64) u104 104),(R Z295 u78 78)⟩,⟨Z1211,Z5002,Z1211,Z1211⟩,⟨(R Z1972 u104 104),Z6238,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2827 103),Z7248,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z481,(R Z4136 u78 78),Z481,Z481⟩,⟨Z1395,(R Z5151 u78 78),Z1395,Z1395⟩,⟨Z2231,(R Z6598 u64 64),Z2231,Z2231⟩,⟨(R u60 Z3062 60),(R Z7489 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4515,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1508 29),Z5593,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6823 u52 52) u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3384,(R (R Z7570 u88 88) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R Z7718 u52 52),(R u65 Z126 65)⟩,⟨Z1111,Z4854,Z1111,Z1111⟩,⟨Z1831,Z5966,Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z7090,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3881,(R Z7834 u52 52),(R Z347 u79 79)⟩,⟨(R u93 Z1292 93),Z5050,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z6366,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2866 u52 52) u64 64),Z7284,(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4164 u78 78) u106 106),Z541,Z541⟩,⟨(R u20 Z1415 20),(R Z5183 u78 78),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2253,Z6682,Z2253,Z2253⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7505 u88 88),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R u16 Z791 16),Z4553,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1568 29),Z5624,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2484 u80 80),(R Z6848 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3458,Z7603,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,(R (R Z7644 u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z934,Z4706,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6873 u52 52) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3729,(R (R Z7747 u64 64) u104 104),(R Z192 u84 84)⟩,⟨Z1149,(R Z4906 u78 78),Z1149,Z1149⟩,⟨(R Z1869 u104 104),Z6062,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2770,(R Z7180 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z380,Z4033,Z380,Z380⟩,⟨Z1347,(R Z5111 u78 78),Z1347,Z1347⟩,⟨(R Z2133 u106 106),(R Z6454 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z2961 60),(R Z7334 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z574,(R Z4342 u106 106),Z574,Z574⟩,⟨Z1451,Z5475,Z1451,Z1451⟩,⟨(R u45 Z2307 45),Z6770,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3299,(R Z7525 u52 52),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R (R Z7673 u52 52) u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z994 20),(R Z4758 u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1737,Z5738,Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R Z6984 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z267,Z3810,(R (R Z7775 u64 64) u104 104),Z267⟩,⟨(R Z1196 u88 88),Z4961,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1940,Z6170,Z1940,Z1940⟩,⟨Z2802,(R Z7227 u88 88),Z2802,Z2802⟩⟩,⟨⟨Z455,(R Z4095 u106 106),Z455,Z455⟩,⟨Z1381,(R Z5133 u78 78),Z1381,Z1381⟩,⟨Z2210,Z6534,Z2210,Z2210⟩,⟨Z3041,(R (R Z7371 u52 52) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z601,Z4452,Z601,Z601⟩,⟨(R u93 Z1489 93),Z5546,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6808,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,Z7550,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R Z7697 u104 104),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),Z4829,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1798 103),Z5807,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),Z7029,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3840,(R (R Z7806 u52 52) u104 104),(R Z299 u78 78)⟩,⟨Z1216,Z5007,Z1216,Z1216⟩,⟨(R Z1976 u104 104),Z6254,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2831,(R Z7257 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z499,(R Z4143 u78 78),Z499,Z499⟩,⟨Z1403,(R (R Z5158 u78 78) u106 106),Z1403,Z1403⟩,⟨Z2238,(R Z6614 u104 104),Z2238,Z2238⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7493 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4527 u106 106),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1531 93),Z5602,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6829,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3417,(R Z7576 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R (R Z7722 u52 52) u64 64),(R u65 Z130 65)⟩,⟨Z1117,Z4862,Z1117,Z1117⟩,⟨(R Z1843 u52 52),Z5986,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2714 113),(R Z7094 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3885,(R (R Z7841 u52 52) u64 64),Z357⟩,⟨Z1315,(R Z5091 u78 78),Z1315,Z1315⟩,⟨Z2044,Z6386,Z2044,Z2044⟩,⟨Z2877,Z7309,Z2877,Z2877⟩⟩,⟨⟨Z548,(R Z4170 u78 78),Z548,Z548⟩,⟨(R u60 Z1420 60),Z5426,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),(R Z6723 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3232 u64 64),(R Z7509 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4599,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),Z5654,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6853,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R (R Z7611 u64 64) u104 104),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R (R Z7622 u52 52) u64 64),(R u1 Z8 1)⟩,⟨Z883,(R Z4654 u106 106),Z883,Z883⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6858 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z163,Z3691,Z7734,Z163⟩,⟨Z1128,Z4871,Z1128,Z1128⟩,⟨Z1852,(R Z6006 u52 52),Z1852,Z1852⟩,⟨Z2737,(R (R Z7117 u64 64) u88 88),Z2737,Z2737⟩⟩,⟨⟨Z363,Z3991,Z363,Z363⟩,⟨Z1328,(R Z5097 u78 78),Z1328,Z1328⟩,⟨(R Z2052 u39 39),Z6406,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7314 u52 52),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4176 u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1426 60),Z5438,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2277,Z6743,Z2277,Z2277⟩,⟨Z3242,(R Z7514 u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R (R Z7652 u88 88) u104 104),(R u65 Z31 65)⟩,⟨Z979,Z4738,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5713,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6893 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R Z7754 u52 52),(R u65 Z226 65)⟩,⟨Z1164,(R Z4911 u78 78),Z1164,Z1164⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6082,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2775 126),Z7206,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4066,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1354,(R Z5118 u78 78),Z1354,Z1354⟩,⟨Z2157,(R Z6474 u88 88),Z2157,Z2157⟩,⟨Z2999,(R (R Z7342 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z579,Z4374,Z579,Z579⟩,⟨(R (R Z1465 u84 84) u124 124),Z5499,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6794 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3310,Z7537,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7680 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),(R Z4764 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1761,Z5756,Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R Z6995 u52 52),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,Z3820,(R (R Z7786 u52 52) u64 64),Z276⟩,⟨Z1203,Z4980,Z1203,Z1203⟩,⟨Z1957,Z6194,Z1957,Z1957⟩,⟨(R u103 Z2816 103),(R Z7234 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z471,Z4104,Z471,Z471⟩,⟨Z1388,(R (R Z5141 u78 78) u106 106),Z1388,Z1388⟩,⟨Z2219,Z6554,Z2219,Z2219⟩,⟨(R Z3046 u124 124),(R Z7382 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4486 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5567 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6816,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3352,(R (R Z7556 u52 52) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R Z7704 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z4844,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,(R Z5846 u106 106),Z1819,Z1819⟩,⟨Z2666,(R Z7083 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R Z323 u39 39),Z3861,(R Z7818 u52 52),(R Z323 u39 39)⟩,⟨Z1254,Z5024,Z1254,Z1254⟩,⟨(R u103 Z2022 103),Z6286,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,(R (R Z7266 u52 52) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4148 u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1408,(R (R Z5172 u78 78) u106 106),Z1408,Z1408⟩,⟨Z2243,(R Z6651 u64 64),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7498,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4534,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u29 Z1555 29),Z5611,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2450 16),(R Z6840 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3433,Z7581,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R Z7636 u88 88),(R u65 Z19 65)⟩,⟨Z927,(R Z4671 u106 106),Z927,Z927⟩,⟨Z1639,(R Z5673 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2512 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z180,Z3713,Z7739,Z180⟩,⟨(R Z1142 u88 88),(R Z4885 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1859,(R Z6026 u64 64),Z1859,Z1859⟩,⟨Z2753,(R (R Z7146 u52 52) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u16 Z367 16),Z4006,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1333,(R Z5103 u78 78),Z1333,Z1333⟩,⟨Z2056,Z6422,Z2056,Z2056⟩,⟨(R u113 Z2921 113),Z7318,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4314,Z565,Z565⟩,⟨(R u20 Z1430 20),Z5455,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6754,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3260 u125 125),Z7518,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R (R Z7659 u64 64) u88 88),(R u1 Z36 1)⟩,⟨(R Z984 u84 84),Z4746,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1723,Z5720,Z1723,Z1723⟩,⟨(R u113 Z2549 113),(R Z6947 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3761,Z7761,Z247⟩,⟨Z1172,(R Z4916 u78 78),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6098 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,Z7210,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z420 1),Z4075,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1358,(R Z5123 u78 78),Z1358,Z1358⟩,⟨Z2161,(R (R Z6490 u64 64) u88 88),Z2161,Z2161⟩,⟨(R u60 Z3005 60),(R Z7356 u52 52),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4404,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1473 29),Z5522,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z6798 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z7541 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R (R Z7687 u64 64) u88 88),(R u65 Z70 65)⟩,⟨(R (R u20 Z1013 20) u52 52),Z4804,(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨(R Z1786 u39 39),Z5775,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),(R Z7009 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z3824,(R Z7798 u104 104),Z289⟩,⟨(R u20 Z1207 20),Z4996,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1969,Z6214,Z1969,Z1969⟩,⟨(R u103 Z2821 103),(R Z7240 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z477,(R Z4130 u78 78),Z477,Z477⟩,⟨Z1392,(R Z5147 u78 78),Z1392,Z1392⟩,⟨Z2224,(R Z6567 u64 64),Z2224,Z2224⟩,⟨(R Z3050 u124 124),(R Z7391 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4496,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),Z5587,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6820 u88 88),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3373,(R Z7566 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R Z7710 u104 104),(R u65 Z117 65)⟩,⟨Z1102,Z4850,Z1102,Z1102⟩,⟨Z1825,Z5865,Z1825,Z1825⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7087 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z336 103),Z3868,Z7825,(R u103 Z336 103)⟩,⟨(R u93 Z1281 93),Z5043,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6355 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2862 u52 52) u64 64),(R (R Z7271 u64 64) u104 104),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4155 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1412,(R Z5178 u78 78),Z1412,Z1412⟩,⟨(R u60 Z2248 60),(R (R Z6670 u52 52) u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u126 Z3199 126),(R Z7502 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4550,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5618 u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2473,Z6845,Z2473,Z2473⟩,⟨Z3454,Z7595,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R Z7641 u88 88),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),Z4693,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5694,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R Z6869 u52 52),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3719,(R Z7743 u104 104),Z189⟩,⟨Z1146,Z4894,Z1146,Z1146⟩,⟨(R Z1866 u104 104),Z6050,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2764,Z7174,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z371 16),Z4016,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1343,(R (R Z5108 u78 78) u106 106),Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6438,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z7324 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z570 16),Z4326,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1440,Z5468,Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6759,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3293 126),Z7522,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u20 Z990 20),(R Z4755 u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1734,(R Z5733 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z6960,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z261,Z3773,(R Z7771 u104 104),Z261⟩,⟨Z1192,Z4955,Z1192,Z1192⟩,⟨Z1930,Z6126,Z1930,Z1930⟩,⟨Z2791,(R Z7219 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5129 u78 78),Z1369,Z1369⟩,⟨Z2198,Z6514,Z2198,Z2198⟩,⟨Z3018,Z7365,Z3018,Z3018⟩⟩,⟨⟨Z595,Z4426,Z595,Z595⟩,⟨(R u93 Z1485 93),Z5538,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6805 u64 64),Z2329,Z2329⟩,⟨Z3326,(R (R Z7545 u64 64) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7692,(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4809,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),(R Z5796 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R Z7022 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z3829,(R (R Z7803 u52 52) u104 104),Z296⟩,⟨(R u20 Z1212 20),Z5003,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1973 u104 104),Z6242,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2828,(R Z7249 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z483,(R Z4138 u78 78),Z483,Z483⟩,⟨Z1396,(R Z5152 u78 78),Z1396,Z1396⟩,⟨Z2235,(R Z6599 u64 64),Z2235,Z2235⟩,⟨(R u60 Z3068 60),Z7490,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z696 u13 13),Z4516,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1527 93),Z5598,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R Z6824 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,(R Z7571 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R Z7719 u52 52),(R u65 Z127 65)⟩,⟨Z1113,Z4855,Z1113,Z1113⟩,⟨Z1833,Z5974,Z1833,Z1833⟩,⟨Z2705,Z7091,Z2705,Z2705⟩⟩,⟨⟨Z353,Z3882,(R Z7835 u52 52),Z353⟩,⟨(R u93 Z1293 93),(R Z5088 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R Z6370 u104 104),Z2041,Z2041⟩,⟨Z2867,Z7285,Z2867,Z2867⟩⟩,⟨⟨Z542,(R Z4167 u78 78),Z542,Z542⟩,⟨Z1416,(R Z5186 u78 78),Z1416,Z1416⟩,⟨(R u60 Z2254 60),Z6694,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7506 u52 52) u88 88),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R u16 Z793 16),Z4556,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5643,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6849,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3460,(R Z7604 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R (R Z7646 u52 52) u88 88),(R u65 Z27 65)⟩,⟨Z936,Z4707,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5708,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6876,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3733,(R Z7748 u52 52),(R Z193 u84 84)⟩,⟨Z1154,(R Z4907 u78 78),Z1154,Z1154⟩,⟨(R Z1870 u104 104),Z6066,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u126 Z2771 126),Z7183,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4050 u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,(R Z5114 u78 78),Z1348,Z1348⟩,⟨Z2150,(R Z6458 u88 88),Z2150,Z2150⟩,⟨(R u60 Z2962 60),(R (R Z7335 u88 88) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z575,Z4350,Z575,Z575⟩,⟨(R (R Z1461 u84 84) u124 124),Z5476,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6771 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3300,(R Z7531 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R Z7674 u52 52) u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z995 20),(R Z4759 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1750,Z5739,Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R Z6986 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,Z3811,(R Z7776 u52 52),Z269⟩,⟨(R Z1197 u88 88),Z4962,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨Z2805,(R Z7228 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z459,(R Z4096 u106 106),Z459,Z459⟩,⟨Z1382,(R Z5134 u78 78),Z1382,Z1382⟩,⟨Z2211,(R Z6538 u104 104),Z2211,Z2211⟩,⟨Z3042,(R Z7372 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z605,Z4454,Z605,Z605⟩,⟨(R u93 Z1490 93),Z5547,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6809,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,(R Z7552 u52 52),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R Z7699 u52 52),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z4831 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),Z5810,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R Z7030 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3854,(R (R (R Z7807 u52 52) u64 64) u104 104),Z300⟩,⟨Z1217,Z5008,Z1217,Z1217⟩,⟨(R u103 Z2015 103),Z6258,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2832 103),(R Z7259 u52 52),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4144 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1404,(R Z5159 u78 78),Z1404,Z1404⟩,⟨Z2239,(R Z6618 u104 104),Z2239,Z2239⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7494,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4528 u106 106),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5603,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2420 109),Z6830,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3422,(R (R Z7577 u64 64) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z139,Z3675,Z7724,Z139⟩,⟨Z1118,Z4863,Z1118,Z1118⟩,⟨(R Z1844 u52 52),Z5990,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2719 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z3886,(R (R Z7842 u52 52) u64 64),Z359⟩,⟨Z1316,(R Z5092 u78 78),Z1316,Z1316⟩,⟨Z2046,(R Z6398 u64 64),Z2046,Z2046⟩,⟨(R Z2887 u104 104),Z7310,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z554,(R Z4171 u78 78),Z554,Z554⟩,⟨(R u20 Z1421 20),Z5433,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u60 Z2261 60),(R Z6725 u52 52),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3233 u64 64),(R Z7510 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4604,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5656 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z6854,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3495,(R Z7612 u52 52),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3503,Z7625,(R u1 Z13 1)⟩,⟨(R u20 Z894 20),(R Z4655 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u16 Z1618 16),(R Z5665 u106 106),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2509 113),(R Z6859 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3707,(R Z7735 u52 52),Z172⟩,⟨Z1131,Z4875,Z1131,Z1131⟩,⟨Z1853,Z6010,Z1853,Z1853⟩,⟨Z2744,(R Z7122 u52 52),Z2744,Z2744⟩⟩,⟨⟨(R u16 Z364 16),Z3994,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1329,(R Z5098 u78 78),Z1329,Z1329⟩,⟨(R Z2053 u39 39),Z6410,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7315,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z562,(R Z4186 u78 78),Z562,Z562⟩,⟨(R u20 Z1427 20),Z5444,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2286,(R Z6747 u64 64),Z2286,Z2286⟩,⟨Z3244,Z7515,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R (R Z7654 u52 52) u88 88),(R u65 Z32 65)⟩,⟨Z980,Z4740,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5716,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6918,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R Z7755 u52 52),(R u65 Z227 65)⟩,⟨Z1167,(R Z4912 u78 78),Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z6086,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,(R Z7207 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4070,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1355,(R (R Z5120 u78 78) u106 106),Z1355,Z1355⟩,⟨Z2158,(R Z6482 u88 88),Z2158,Z2158⟩,⟨(R u60 Z3000 60),Z7343,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z580,Z4378,Z580,Z580⟩,⟨(R u29 Z1468 29),Z5502,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6795,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3315 u124 124),(R Z7538 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R Z7683 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z1006 20),(R Z4767 u78 78),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1762 u106 106),(R Z5769 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),(R Z7000 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z277,Z3821,Z7788,Z277⟩,⟨Z1204,Z4985,Z1204,Z1204⟩,⟨Z1960,Z6198,Z1960,Z1960⟩,⟨Z2817,(R Z7235 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,⟨Z1389,(R Z5142 u78 78),Z1389,Z1389⟩,⟨Z2220,Z6558,Z2220,Z2220⟩,⟨(R Z3047 u124 124),(R Z7383 u52 52),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4490,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5568 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6817 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3353,Z7559,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R Z7705 u104 104),(R u1 Z104 1)⟩,⟨Z1091,Z4845,Z1091,Z1091⟩,⟨Z1820,Z5853,Z1820,Z1820⟩,⟨(R Z2675 u124 124),Z7084,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3863,(R Z7821 u52 52),(R u103 Z330 103)⟩,⟨(R u29 Z1255 29),(R Z5036 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2023 103),(R Z6291 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2844,(R Z7268 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4150 u78 78),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1409,(R (R Z5173 u78 78) u106 106),Z1409,Z1409⟩,⟨Z2244,(R Z6654 u52 52),Z2244,Z2244⟩,⟨(R u126 Z3195 126),Z7499,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4535,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5612,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u16 Z2453 16),Z6841,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3437,(R Z7582 u52 52),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R (R Z7637 u52 52) u88 88),(R u65 Z20 65)⟩,⟨Z928,Z4676,Z928,Z928⟩,⟨(R (R Z1653 u80 80) u88 88),Z5675,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R Z6863 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3715,(R Z7740 u64 64),Z182⟩,⟨(R Z1143 u88 88),Z4889,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,Z6034,Z1860,Z1860⟩,⟨Z2757,(R Z7147 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z368 16),Z4008,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1335,(R Z5104 u78 78),Z1335,Z1335⟩,⟨Z2083,(R Z6426 u52 52),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z7319 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4316,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5459,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R Z2293 u124 124),Z6755,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3261 u125 125),Z7519,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R (R Z7660 u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R Z985 u84 84),Z4747,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1729,Z5721,Z1729,Z1729⟩,⟨(R u113 Z2550 113),(R Z6951 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z255,Z3762,(R Z7768 u64 64),Z255⟩,⟨Z1186,(R Z4917 u78 78),Z1186,Z1186⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u126 Z2780 126),Z7212,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R Z5126 u78 78),Z1359,Z1359⟩,⟨Z2162,Z6494,Z2162,Z2162⟩,⟨(R u60 Z3006 60),(R Z7361 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z589,Z4406,Z589,Z589⟩,⟨(R u29 Z1477 29),Z5527,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6799,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R Z7542 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z7688,(R u65 Z71 65)⟩,⟨(R (R u20 Z1014 20) u52 52),(R Z4806 u106 106),(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R Z1787 u39 39),Z5779,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z7010 u52 52) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3825,(R Z7800 u104 104),Z292⟩,⟨(R u20 Z1208 20),Z4997,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1970,Z6218,Z1970,Z1970⟩,⟨Z2822,(R Z7242 u52 52),Z2822,Z2822⟩⟩,⟨⟨Z478,(R Z4134 u78 78),Z478,Z478⟩,⟨Z1393,(R Z5148 u78 78),Z1393,Z1393⟩,⟨Z2225,(R Z6570 u104 104),Z2225,Z2225⟩,⟨(R u60 Z3055 60),(R Z7394 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4510,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5588,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R (R Z6821 u88 88) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3375,(R Z7567 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R (R Z7711 u64 64) u104 104),(R u65 Z118 65)⟩,⟨Z1107,(R Z4852 u106 106),Z1107,Z1107⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨(R (R Z2679 u84 84) u124 124),Z7088,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R Z7832 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),Z5046,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6358,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2864 u64 64),(R Z7278 u52 52),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4156 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,(R Z5179 u78 78),Z1413,Z1413⟩,⟨(R u60 Z2250 60),(R (R Z6671 u52 52) u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7503 u88 88),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4551,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1566 29),Z5619,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2482 u104 104),Z6846,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3455,(R Z7597 u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R (R Z7642 u64 64) u88 88),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),Z4694,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5698,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R Z6870 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3722,(R Z7745 u104 104),(R Z190 u84 84)⟩,⟨(R Z1147 u88 88),Z4897,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1867 u104 104),(R Z6054 u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 Z2768 126),(R Z7176 u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z372,Z4030,Z372,Z372⟩,⟨Z1344,(R Z5109 u78 78),Z1344,Z1344⟩,⟨(R u109 Z2122 109),(R Z6447 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2949 60),Z7330,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4334,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1442,Z5469,Z1442,Z1442⟩,⟨(R u45 Z2304 45),Z6766,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u126 Z3294 126),(R Z7523 u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R (R Z7667 u52 52) u88 88),(R u1 Z42 1)⟩,⟨(R u20 Z991 20),(R Z4756 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1735,(R Z5734 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z3774,(R Z7773 u104 104),Z262⟩,⟨Z1193,Z4957,Z1193,Z1193⟩,⟨Z1936,(R Z6146 u52 52),Z1936,Z1936⟩,⟨Z2794,(R Z7221 u52 52),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z447 65),Z4088,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z5131 u78 78) u106 106),Z1370,Z1370⟩,⟨Z2199,Z6518,Z2199,Z2199⟩,⟨Z3037,(R Z7369 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z599,Z4450,Z599,Z599⟩,⟨(R u93 Z1486 93),Z5541,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R Z6806 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,(R Z7546 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z7695,(R u1 Z90 1)⟩,⟨(R u29 Z1050 29),Z4821,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1796 103),(R Z5797 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R Z7025 u52 52),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3830,(R (R Z7804 u52 52) u104 104),(R Z297 u78 78)⟩,⟨(R u20 Z1213 20),(R Z5005 u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z1974 u104 104),(R Z6246 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2829 103),(R Z7251 u52 52),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z485,(R Z4139 u78 78),Z485,Z485⟩,⟨Z1400,(R Z5153 u78 78),Z1400,Z1400⟩,⟨Z2236,(R (R Z6606 u52 52) u104 104),Z2236,Z2236⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),Z7491,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4520,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1528 93),Z5599,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6825 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3390,(R (R Z7572 u52 52) u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,(R Z7720 u52 52),(R u65 Z128 65)⟩,⟨Z1114,Z4858,Z1114,Z1114⟩,⟨Z1836,Z5978,Z1836,Z1836⟩,⟨(R u113 Z2708 113),Z7092,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3883,(R (R Z7836 u52 52) u64 64),Z354⟩,⟨(R u93 Z1299 93),(R Z5089 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,(R Z6378 u52 52),Z2042,Z2042⟩,⟨Z2868,Z7307,Z2868,Z2868⟩⟩,⟨⟨Z546,(R Z4168 u78 78),Z546,Z546⟩,⟨(R u60 Z1417 60),(R Z5189 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2256 60),Z6713,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7507 u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u16 Z796 16),Z4572,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1580 93),Z5646,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6850 u52 52),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3463,(R Z7605 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3539,(R Z7648 u88 88),(R u65 Z28 65)⟩,⟨(R u20 Z941 20),Z4708,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z194,Z3735,Z7749,Z194⟩,⟨Z1155,(R Z4908 u78 78),Z1155,Z1155⟩,⟨Z1871,(R Z6070 u104 104),Z1871,Z1871⟩,⟨Z2772,(R Z7187 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4051 u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1349,(R Z5115 u78 78),Z1349,Z1349⟩,⟨Z2151,(R (R Z6462 u88 88) u104 104),Z2151,Z2151⟩,⟨(R u126 Z2979 126),(R Z7336 u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u16 Z576 16),Z4352,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1462 u124 124),Z5477,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),(R Z6773 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 Z3304 126),Z7532,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R (R Z7675 u52 52) u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z997 20),(R (R Z4761 u78 78) u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1751,Z5742,Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6987,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3816,(R Z7781 u64 64),Z270⟩,⟨(R Z1198 u88 88),Z4968,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1947,Z6182,Z1947,Z1947⟩,⟨(R Z2810 u39 39),(R (R Z7230 u88 88) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z465,Z4099,Z465,Z465⟩,⟨Z1383,(R Z5137 u78 78),Z1383,Z1383⟩,⟨Z2212,Z6542,Z2212,Z2212⟩,⟨Z3043,(R Z7375 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z606,Z4466,Z606,Z606⟩,⟨(R u93 Z1491 93),Z5550,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),(R Z6810 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,(R Z7553 u52 52),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7700,(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4833,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),(R Z5838 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),Z7039,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R Z7810 u104 104),(R u15 Z308 15)⟩,⟨(R u20 Z1219 20),Z5011,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2016 103),(R Z6262 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2833 103),Z7260,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4145 u78 78),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1405,(R Z5160 u78 78),Z1405,Z1405⟩,⟨Z2240,(R (R Z6626 u64 64) u104 104),Z2240,Z2240⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7495 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4530,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5604,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6831 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3424,Z7578,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3677,Z7725,Z141⟩,⟨Z1119,Z4864,Z1119,Z1119⟩,⟨Z1846,Z5994,Z1846,Z1846⟩,⟨(R u113 Z2720 113),(R (R Z7112 u52 52) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,(R Z3978 u78 78),Z7844,Z360⟩,⟨Z1322,(R Z5093 u78 78),Z1322,Z1322⟩,⟨Z2047,(R Z6399 u64 64),Z2047,Z2047⟩,⟨(R Z2888 u88 88),Z7311,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z558,(R Z4172 u78 78),Z558,Z558⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5434,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2264,(R Z6736 u88 88),Z2264,Z2264⟩,⟨(R Z3234 u64 64),(R (R Z7511 u64 64) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4619,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5657,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R Z6855 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,(R Z7618 u52 52),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32986 ok32986)
