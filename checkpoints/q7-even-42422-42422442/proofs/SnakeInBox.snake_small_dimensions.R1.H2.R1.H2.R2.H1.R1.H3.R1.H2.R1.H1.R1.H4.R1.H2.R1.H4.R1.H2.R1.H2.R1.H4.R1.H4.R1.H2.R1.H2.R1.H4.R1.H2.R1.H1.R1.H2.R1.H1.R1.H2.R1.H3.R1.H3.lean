import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s16292 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 828759097586679816) (lf 57349) (lf 57349)) (lf 125907840344261) (lf 140203907735783) (lf 14227767312)) (node (node (lf 1006739467) (lf 101160975794196) (lf 1006739467) (lf 1006739467)) (lf 1712331) (lf 140204310192311) (lf 16912859260)) (node (node (lf 88255274414894044026257412) (lf 1107999869354557520) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1810643) (lf 3326231) (lf 1144030867275546700)) (node (lf 16107577518) (lf 7449944167) (lf 3162487) (lf 137999850078246))) (node (node (node (lf 729663413244969092) (lf 936845488912203788) (lf 729663413244969092) (lf 729663413244969092)) (lf 1646665) (lf 62129856946257) (lf 100067638149160)) (node (node (lf 11745222791) (lf 1044931881579905060) (lf 11745222791) (lf 11745222791)) (lf 62128917192777) (lf 208915598835804) (lf 9298077846437966217268)) (node (node (lf 8486322024707295297670) (lf 936856480538820676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16980353237) (lf 3277113) (lf 1130534357481406472)) (node (lf 846777897163571364) (lf 62129453998121) (lf 16643547152) (lf 17181925552))) (node (node (node (lf 13221601413) (lf 8559964868217642598414) (lf 13221601413) (lf 13221601413)) (lf 15638012041) (lf 141303419314385) (lf 1135017065582231592)) (node (node (lf 1243039678052057092) (lf 1153052357497307172) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 14430134419) (lf 141304358969585) (lf 131954818023496)) (node (node (lf 1417261) (lf 17180819544) (lf 1417261) (lf 1417261)) (lf 843877) (lf 3211609) (lf 140754333843470)) (node (lf 171527639564328) (lf 1117024664621465800) (lf 14227767363) (lf 138002668650576))) (node (node (node (lf 11208417415) (lf 1071953477867782158) (lf 11208417415) (lf 11208417415)) (lf 100344827939109294114947140) (lf 13724936101521842143284) (lf 117659287601196)) (node (node (lf 1548429) (lf 1153035864956862502) (lf 1548429) (lf 1548429)) (lf 16577650899) (lf 3211529) (lf 16644751446)) (node (lf 8707709976289488486564) (lf 7852597349) (lf 3228009) (lf 140754333909014)) (node (lf 16980091061) (lf 139104127639725) (lf 139651667558467) (lf 1130534364192292972)))) (node (node (node (node (lf 286727) (lf 140749300629512) (lf 286727) (lf 286727)) (lf 954875284611965060) (lf 140203907735727) (lf 16912449552)) (node (node (lf 1155085) (lf 17180819476) (lf 1155085) (lf 1155085)) (lf 1958091) (lf 141303956300009) (lf 12215287860)) (node (node (lf 1026919682631049378) (lf 17181311064) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1827019) (lf 3260709) (lf 1130480481410842632)) (node (lf 16308936883) (lf 7449927719) (lf 3309943) (lf 137999850307622))) (node (node (node (lf 2483101701) (lf 675618010907705358) (lf 2483101701) (lf 2483101701)) (lf 57730333745221) (lf 141303419363565) (lf 12214599720)) (node (node (lf 44531361898505) (lf 7674728330355460833316) (lf 44531361898505) (lf 44531361898505)) (lf 12396716465226405969936) (lf 1153060609606910140) (lf 9298239976024551850036)) (node (node (lf 31338833174537) (lf 9076861041537218084932) (lf 31338833174537) (lf 31338833174537)) (lf 2072797) (lf 3178821) (lf 137998104690700)) (node (lf 103366442524836) (lf 13282128667113555558440) (lf 11544059948) (lf 1130531062167699512))) (node (node (node (lf 1006706695) (lf 738668410120208398) (lf 1006706695) (lf 1006706695)) (lf 128107132035209) (lf 9445818464107210014928) (lf 1135023662652096552)) (node (node (lf 1237015) (lf 96768164036646) (lf 1237015) (lf 1237015)) (lf 48933972254741) (lf 141304291885296) (lf 116561923440716)) (node (node (lf 97318390292645) (lf 140753326997612) (lf 97318390292645) (lf 97318390292645)) (lf 942183) (lf 3318163) (lf 138001863180308)) (node (lf 16711622839) (lf 1941613) (lf 16107462768) (lf 138002668879952))) (node (node (node (lf 22541129293831) (lf 936826793724870670) (lf 22541129293831) (lf 22541129293831)) (lf 100344827939109294114897932) (lf 140204444672243) (lf 17047060524)) (node (node (lf 188431) (lf 1153051258119880742) (lf 188431) (lf 188431)) (lf 16577650839) (lf 3162383) (lf 16912449632)) (node (lf 97318524510351) (lf 7315693637) (lf 3178861) (lf 1130511269615927332)) (node (lf 565315) (lf 139104396091597) (lf 139654083772483) (lf 138004682145902)))) (node (node (node (node (lf 1138821) (lf 140746615881736) (lf 1138821) (lf 1138821)) (lf 1761481) (lf 16040943791) (lf 136352864206864)) (node (node (lf 11610988677) (lf 936845489583292438) (lf 11610988677) (lf 11610988677)) (lf 1958031) (lf 140754200477880) (lf 131953475846196)) (node (node (lf 1324114368224616482) (lf 936849883469054008) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 2056395) (lf 3211559) (lf 1130494775062216712)) (node (lf 1482805) (lf 1908967) (lf 3391869) (lf 138001864065092))) (node (node (node (lf 4630618117) (lf 1071934784021889038) (lf 4630618117) (lf 4630618117)) (lf 48933703852041) (lf 141303419363505) (lf 2031656)) (node (node (lf 1204243) (lf 8707800041680603316260) (lf 1204243) (lf 1204243)) (lf 132505178579145) (lf 141304358953199) (lf 1491040)) (node (node (lf 57728185999397) (lf 1062963868517204048) (lf 57728185999397) (lf 57728185999397)) (lf 17114587351) (lf 3293509) (lf 1130531059214909452)) (node (lf 135802102669479) (lf 132506789404873) (lf 16644423747) (lf 140754334187576))) (node (node (node (lf 2617368583) (lf 747675609374965774) (lf 2617368583) (lf 2617368583)) (lf 15772262603) (lf 16577880275) (lf 98967589650476)) (node (node (lf 14429642887) (lf 1153022670817132582) (lf 14429642887) (lf 14429642887)) (lf 120960574963908) (lf 3219847) (lf 138552156323916)) (node (lf 97318390243469) (lf 1925349) (lf 3490145) (lf 138004547862548)) (node (lf 1548459) (lf 62129722466349) (lf 16912449603) (lf 138004547862616))) (node (node (node (lf 40134926016521) (lf 1107963581578280974) (lf 40134926016521) (lf 40134926016521)) (lf 130306960629957) (lf 140204444672215) (lf 1491118)) (node (node (lf 1351843) (lf 1044936280431722552) (lf 1351843) (lf 1351843)) (lf 53332287348809) (lf 3522833) (lf 17047617648)) (node (lf 96218744414351) (lf 6778560549) (lf 3162479) (lf 1130533259848810532)) (node (lf 46734412161093) (lf 9298240007368016167116) (lf 327696) (lf 140754334695542)))) (node (node (node (node (lf 1204359) (lf 140746616111112) (lf 1204359) (lf 1204359)) (lf 1892567) (lf 17114718383) (lf 136355548889104)) (node (node (lf 1171471) (lf 7674593222366639472676) (lf 1171471) (lf 1171471)) (lf 62127843418185) (lf 2089211) (lf 7822320306140008218676)) (node (node (lf 100617059360903) (lf 9076861034940148318264) (lf 100617059360903) (lf 100617059360903)) (lf 8389402717) (lf 3326247) (lf 1130517864806744072)) (node (lf 64324987297813) (lf 2023655) (lf 3383707) (lf 138004548419692))) (node (node (node (lf 9463472261) (lf 792716007318929422) (lf 9463472261) (lf 9463472261)) (lf 15638012101) (lf 132507057856689) (lf 954873077803057192)) (node (node (lf 14161436819) (lf 1153035864822644772) (lf 14161436819) (lf 14161436819)) (lf 14430150867) (lf 1153061709118554334) (lf 2080950)) (node (node (lf 15772000427) (lf 9076861048134287851600) (lf 15772000427) (lf 15772000427)) (lf 1585320401457348696) (lf 3244369) (lf 1130517865209397262)) (node (lf 828762948696850582) (lf 9150666052579048063176) (lf 138550679928899) (lf 1130533261996294212))) (node (node (node (lf 1122439) (lf 936845489046421518) (lf 1122439) (lf 1122439)) (lf 1679437) (lf 68727329169461) (lf 12215222316)) (node (node (lf 1515671) (lf 8560226090190170095654) (lf 1515671) (lf 1515671)) (lf 14765695172) (lf 3350935) (lf 138552693194836)) (node (lf 103915460010125) (lf 1990819) (lf 3195235) (lf 137998776336406)) (node (lf 2056363) (lf 139104396091627) (lf 136352864206915) (lf 1130533264412213352))) (node (node (node (lf 9740205152082650513412) (lf 936838887815544852) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8117504253868195217548) (lf 140204310421719) (lf 14362722390)) (node (node (lf 29140078370853) (lf 140750643134532) (lf 29140078370853) (lf 29140078370853)) (lf 761931) (lf 3293461) (lf 7822338331533634011208)) (node (lf 1071953480082833550) (lf 15906676933) (lf 3195253) (lf 138000521805862)) (node (lf 97926681079912863791333380) (lf 1648379043718709350) (lf 12080021520) (lf 7674584199774221926408))))) (node (node (node (node (node (lf 90117) (lf 936845488643768328) (lf 90117) (lf 90117)) (lf 125908377247941) (lf 16175194343) (lf 14362001424)) (node (node (lf 9597722763) (lf 140749836845076) (lf 9597722763) (lf 9597722763)) (lf 1827025) (lf 9372063017957968363734) (lf 2080942)) (node (node (lf 125906229502117) (lf 140751448440912) (lf 125906229502117) (lf 125906229502117)) (lf 1810635) (lf 3359007) (lf 1117024662674341964)) (node (lf 16107577516) (lf 7986815079) (lf 3211639) (lf 1130531060959739942))) (node (node (node (lf 1089541) (lf 140749300662284) (lf 1089541) (lf 1089541)) (lf 48933703852101) (lf 62129856913489) (lf 900818886352863272)) (node (node (lf 95667109314694) (lf 140749300858916) (lf 95667109314694) (lf 95667109314694)) (lf 53331750363153) (lf 208915598770268) (lf 8855392017465150701620)) (node (node (lf 31338833174565) (lf 1153035866970128452) (lf 31338833174565) (lf 31338833174565)) (lf 1810645) (lf 3309881) (lf 137997837041672)) (node (lf 103366442524850) (lf 13282160193960349040712) (lf 12215148584) (lf 1130511270958104632))) (node (node (node (lf 13221798021) (lf 8781325797102559870990) (lf 13221798021) (lf 13221798021)) (lf 128107132035269) (lf 141303419314353) (lf 139651399090216)) (node (node (lf 1243039680132456466) (lf 140748495159332) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 1089988771796639890) (lf 141304224751857) (lf 16644636744)) (node (node (lf 59926403915789) (lf 9076861061328427384936) (lf 59926403915789) (lf 59926403915789)) (lf 942181) (lf 3342681) (lf 137999715434516)) (node (lf 20938432552) (lf 1117024664621449416) (lf 14362001475) (lf 1130531063778312272))) (node (node (node (lf 1237127) (lf 7674674275065304383502) (lf 1237127) (lf 1237127)) (lf 100344237589254090412032012) (lf 2023543) (lf 131952938975276)) (node (node (lf 1810573) (lf 140748629147686) (lf 1810573) (lf 1810573)) (lf 14430134423) (lf 3260681) (lf 138552827412566)) (node (lf 8707709976289488486540) (lf 7047258181) (lf 3260777) (lf 1130494776941264932)) (node (lf 1548461) (lf 139104396091621) (lf 136353803845699) (lf 138004547928172)))) (node (node (node (node (lf 548871) (lf 1153022668803866632) (lf 548871) (lf 548871)) (lf 1026932878649892996) (lf 16175194287) (lf 2080784)) (node (node (lf 42334217707533) (lf 7674584207470803320854) (lf 42334217707533) (lf 42334217707533)) (lf 1663119) (lf 141303956299961) (lf 963870387895713844)) (node (node (lf 1026915284114751620) (lf 1108015262517346412) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 2056415) (lf 3309861) (lf 1130481580922486792)) (node (lf 12282388627) (lf 7986798631) (lf 3342711) (lf 1130538757541249062))) (node (node (node (lf 4630585349) (lf 747675606019375118) (lf 4630585349) (lf 4630585349)) (lf 48933166948361) (lf 141303419363561) (lf 13422362664)) (node (node (lf 44531361882121) (lf 1153029267752779812) (lf 44531361882121) (lf 44531361882121)) (lf 14027432137) (lf 1153060609606779068) (lf 13423263816)) (node (node (lf 57728185999399) (lf 1153051260133146692) (lf 57728185999399) (lf 57728185999399)) (lf 6510338135) (lf 3195205) (lf 138000521592844)) (node (lf 101717107957927) (lf 13282160193960348811304) (lf 1135001672419401772) (lf 1130533261190987832))) (node (node (node (lf 1543577607) (lf 792724803412082702) (lf 1543577607) (lf 1543577607)) (lf 1044949476249731208) (lf 8892402629997261095088) (lf 139652204494888)) (node (node (lf 1252047976952643590) (lf 1044931881714122790) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 64327403610133) (lf 141304291852528) (lf 117661435084876)) (node (node (lf 97318390292621) (lf 1153056760375722092) (lf 97318390292621) (lf 97318390292621)) (lf 942147) (lf 3375457) (lf 138002668584980)) (node (lf 16711622837) (lf 68726792478797) (lf 16107044931) (lf 1130538760359821392))) (node (node (node (lf 40133315338247) (lf 8560226076996030562318) (lf 40133315338247) (lf 40133315338247)) (lf 121510062301381) (lf 136905775538391) (lf 7822338316140471222316)) (node (node (lf 157236471185422) (lf 140748629377062) (lf 157236471185422) (lf 157236471185422)) (lf 1108007568553951382) (lf 3244303) (lf 2080864)) (node (lf 97318524477583) (lf 7315693605) (lf 3244397) (lf 1130517866685792292)) (node (lf 614467) (lf 139104396091565) (lf 138555109113923) (lf 1130538762373087342)))) (node (node (node (node (lf 1204357) (lf 1153049057083326472) (lf 1204357) (lf 1204357)) (lf 1892553) (lf 17114718439) (lf 1080976068271767568)) (node (node (lf 13758472325) (lf 1153022669743390742) (lf 13758472325) (lf 13758472325)) (lf 1071978771065159822) (lf 136905708339384) (lf 16644472884)) (node (node (lf 10847144904496058220550) (lf 1153035866164822072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1126021967398977738) (lf 3227943) (lf 138000521560072)) (node (lf 31339638464533) (lf 15638257831) (lf 3416479) (lf 138002669371472))) (node (node (node (lf 2483200005) (lf 78073110364174) (lf 2483200005) (lf 2483200005)) (lf 57729796874249) (lf 132507191877809) (lf 16912449576)) (node (node (lf 1543675923) (lf 8781587017975575740452) (lf 1543675923) (lf 1543675923)) (lf 131955422757064) (lf 9445881521099734106334) (lf 16107618416)) (node (node (lf 57727112224777) (lf 1071971067906162768) (lf 57727112224777) (lf 57727112224777)) (lf 2089183) (lf 3342661) (lf 1130533258238197772)) (node (lf 100617327796375) (lf 136905372803301) (lf 12080930868) (lf 1130517868833275972))) (node (node (node (lf 2617434119) (lf 8560036925811680657422) (lf 2617434119) (lf 2617434119)) (lf 13758980235) (lf 16577880243) (lf 7527082324569524437036)) (node (node (lf 14429905047) (lf 7674728331454972461094) (lf 14429905047) (lf 14429905047)) (lf 120960574963908) (lf 3260675) (lf 17047322700)) (node (lf 130304007577765) (lf 1990885) (lf 3514795) (lf 16845275156)) (node (lf 2056381) (lf 68726792233005) (lf 2080803) (lf 138004682096728))) (node (node (node (lf 9740061023700435124228) (lf 9076842997451894620174) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 121509793800333) (lf 140204444672183) (lf 13423198280)) (node (node (lf 1368227) (lf 140749837828152) (lf 1368227) (lf 1368227)) (lf 53332287332425) (lf 3178773) (lf 16913465468)) (node (lf 792729753094504590) (lf 15906709733) (lf 3285391) (lf 137999716089892)) (node (lf 46734412128261) (lf 9298240007368016167084) (lf 109955994943504) (lf 792710509358055432)))) (node (node (node (node (lf 1335431) (lf 792711609138135052) (lf 1335431) (lf 1335431)) (lf 1761415) (lf 9372026984762366017710) (lf 11543085096)) (node (node (lf 1140973575) (lf 1153012775078117412) (lf 1140973575) (lf 1140973575)) (lf 44535388905489) (lf 2056435) (lf 1117002670830846004)) (node (node (lf 127005875364007) (lf 1153051259327840312) (lf 127005875364007) (lf 127005875364007)) (lf 8389369941) (lf 3391789) (lf 137997836812296)) (node (lf 101716973740197) (lf 16577781927) (lf 1335312) (lf 138004682637422))) (node (node (node (lf 11074084997) (lf 7231799294908138962958) (lf 11074084997) (lf 11074084997)) (lf 13490495625) (lf 141303419347153) (lf 963880277192015912)) (node (node (lf 115460667523219) (lf 140748494929956) (lf 115460667523219) (lf 115460667523219)) (lf 16309199059) (lf 1148555360443678942) (lf 954873084379824200)) (node (node (lf 11745452171) (lf 140751447949392) (lf 11745452171) (lf 11745452171)) (lf 1585320401457348688) (lf 3391829) (lf 137998239465486)) (node (lf 1107986675685277862) (lf 1117024664621465828) (lf 13422362691) (lf 1130534361507938372))) (node (node (node (lf 10134610055) (lf 96766553423886) (lf 10134610055) (lf 10134610055)) (lf 59928820162629) (lf 13724936101522781798484) (lf 109962706092076)) (node (node (lf 12416376969) (lf 8707800042780114944038) (lf 12416376969) (lf 12416376969)) (lf 1761367) (lf 3482023) (lf 17047388244)) (node (lf 130304812884133) (lf 1089999768121016482) (lf 3228003) (lf 1130531059885998102)) (node (lf 137451571396778) (lf 132507057873101) (lf 1135017065582231619) (lf 138004279492712))) (node (node (node (lf 9740205152083120300038) (lf 90165859352596) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 8707800064226900869260) (lf 140204310421687) (lf 1425504)) (node (node (lf 88255274414894044227608610) (lf 114361021169744) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 778315) (lf 3326229) (lf 8855355999663247949896)) (node (lf 1071952929991475342) (lf 15906676901) (lf 3277173) (lf 1130504672680280102)) (node (lf 97926681115941660810297348) (lf 140203907735787) (lf 1490960) (lf 1153011673687425032))))) (node (node (node (node (node (lf 155653) (lf 96766150770696) (lf 155653) (lf 155653)) (lf 117111747289221) (lf 132507192058031) (lf 16107044880)) (node (node (lf 11476787339) (lf 140751447654420) (lf 11476787339) (lf 11476787339)) (lf 1958097) (lf 9372063017957968363702) (lf 16644423776)) (node (node (lf 125905692565637) (lf 127555160834136) (lf 125905692565637) (lf 125905692565637)) (lf 2056413) (lf 3178789) (lf 1117024663211212884)) (node (lf 12282405043) (lf 7047274535) (lf 3252619) (lf 1130533259983028262))) (node (node (node (lf 872488965) (lf 1153022669072302092) (lf 872488965) (lf 872488965)) (lf 57729796874309) (lf 62129722695761) (lf 954862082686615592)) (node (node (lf 9346855575561) (lf 7674674287159932289060) (lf 9346855575561) (lf 9346855575561)) (lf 62127843385361) (lf 141304224653533) (lf 1117009267900710964)) (node (node (lf 22542605918217) (lf 140750642413636) (lf 22542605918217) (lf 22542605918217)) (lf 16980353229) (lf 3350935) (lf 1130538755527983112)) (node (lf 101167217918116) (lf 13282160193960349040680) (lf 1335336) (lf 1130517868027969592))) (node (node (node (lf 882795696314450053) (lf 9076473702282449567758) (lf 882795696314450053) (lf 882795696314450053)) (lf 114912455598217) (lf 132506789224625) (lf 954875276826345512)) (node (node (lf 10182981059645083369476) (lf 828759099599945766) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1744981) (lf 1157564759124410608) (lf 138551887888456)) (node (node (lf 164933992292364) (lf 9076870070726705397868) (lf 164933992292364) (lf 164933992292364)) (lf 827459) (lf 3359067) (lf 16845766676)) (node (lf 12416639157) (lf 7449976939) (lf 1335392) (lf 1130533262801600592))) (node (node (node (lf 1368199) (lf 1153022669206519822) (lf 1368199) (lf 1368199)) (lf 100344827885064449117683724) (lf 205616661282918) (lf 16644407340)) (node (node (lf 1810621) (lf 1153049059096592422) (lf 1810621) (lf 1810621)) (lf 14967038103) (lf 3293449) (lf 17047404630)) (node (lf 8707709974640019669132) (lf 7047258149) (lf 3309929) (lf 138000521789476)) (node (lf 16980091053) (lf 132507057823949) (lf 1135024762163740739) (lf 1130538762238869612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153029265873731592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1026937276696404100) (lf 17114718443) (lf 918844280247222288)) (node (node (lf 11610988683) (lf 1153011674626949142) (lf 11610988683) (lf 11610988683)) (lf 1958111) (lf 136905775456441) (lf 112162266251316)) (node (node (lf 1026919682161262724) (lf 17181311092) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1728715) (lf 3326245) (lf 137997836255240)) (node (lf 16308953267) (lf 16040927463) (lf 3187075) (lf 140754334040102))) (node (node (node (lf 1409392645) (lf 96766552866830) (lf 1409392645) (lf 1409392645)) (lf 57729259970569) (lf 132507192074417) (lf 14227767336)) (node (node (lf 1225023080250851340) (lf 936838888352776228) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 16174948557) (lf 9445872513899808129212) (lf 13691699276)) (node (node (lf 57727112241161) (lf 140750642643012) (lf 57727112241161) (lf 57727112241161)) (lf 794719) (lf 3227973) (lf 1130517865075179532)) (node (lf 135802102669491) (lf 13282160193960214593576) (lf 1425571) (lf 1130534360702631992))) (node (node (node (lf 2617319431) (lf 7231871352502177021966) (lf 2617319431) (lf 2617319431)) (lf 5167996939) (lf 1990771) (lf 136353803845672)) (node (node (lf 12282159251) (lf 140749300875302) (lf 12282159251) (lf 12282159251)) (lf 64327135043605) (lf 141304157634800) (lf 131955086458956)) (node (lf 95119232770189) (lf 106994141370981130044981282) (lf 3408225) (lf 16845045780)) (node (lf 136351858475188) (lf 68727060930637) (lf 2031779) (lf 140754334384208))) (node (node (node (lf 40134925950983) (lf 8781587005880947834894) (lf 40134925950983) (lf 40134925950983)) (lf 130306155323589) (lf 136905775538359) (lf 1117004869317263404)) (node (node (lf 303139) (lf 936849889374634040) (lf 303139) (lf 303139)) (lf 53332287348821) (lf 3260687) (lf 16644964464)) (node (lf 131403519221927) (lf 7852564549) (lf 3260781) (lf 137999715860516)) (node (lf 680003) (lf 139104127590605) (lf 139654889496700) (lf 140754334629998)))) (node (node (node (node (lf 1335429) (lf 9076861008551869251592) (lf 1335429) (lf 1335429)) (lf 1646727) (lf 140203773452463) (lf 136353132675088)) (node (node (lf 13758734477) (lf 9076861016248450646038) (lf 13758734477) (lf 13758734477)) (lf 1712209) (lf 1153058410315186360) (lf 138550545711156)) (node (node (lf 10847144904496058220550) (lf 140749837107256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 6510321749) (lf 3260711) (lf 1130504670667014152)) (node (lf 64325255864357) (lf 1958119) (lf 3473789) (lf 16845766744))) (node (node (node (lf 4630683653) (lf 1107963581577723918) (lf 4630683653) (lf 4630683653)) (lf 57730333745161) (lf 141303419347177) (lf 2080808)) (node (node (lf 12013723795) (lf 936838890231824420) (lf 12013723795) (lf 12013723795)) (lf 1728595) (lf 1153061709118619886) (lf 2031798)) (node (node (lf 57728185999369) (lf 114356994637904) (lf 57728185999369) (lf 57728185999369)) (lf 12986944728738600517712) (lf 3391821) (lf 1130494775464869902)) (node (lf 135801968418983) (lf 136904835899593) (lf 954862087988478004) (lf 138001863344196))) (node (node (node (lf 9597689991) (lf 8781397854696597929998) (lf 9597689991) (lf 9597689991)) (lf 1925323) (lf 16309182643) (lf 8855247897879028072492)) (node (node (lf 963870385950048390) (lf 1153029267886997542) (lf 963870385950048390) (lf 963870385950048390)) (lf 14765695186) (lf 3285391) (lf 131955623329876)) (node (lf 103915728511117) (lf 1876131) (lf 3539297) (lf 17181925396)) (node (lf 1466539) (lf 110016824881924623630630956) (lf 2080931) (lf 16845275224))) (node (node (node (lf 9740205138888510980100) (lf 9076861011850404134926) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130305886822541) (lf 136905775440055) (lf 13691633740)) (node (node (lf 1400995) (lf 936856486444400708) (lf 1400995) (lf 1400995)) (lf 1549287205854937160) (lf 3195157) (lf 2081016)) (node (lf 1071953480082866342) (lf 15638241477) (lf 3457393) (lf 1130538757407031332)) (node (lf 97926681115943860034904130) (lf 9298226494919463764140) (lf 112155286634512) (lf 792711608869699592)))) (node (node (node (node (lf 1204363) (lf 7674584201973245181964) (lf 1204363) (lf 1204363)) (lf 1892487) (lf 1974385) (lf 954857684640038952)) (node (node (lf 1215980696489771014) (lf 828759099465728036) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 62128917192781) (lf 2056427) (lf 7822338320538517733428)) (node (node (lf 1035923583015338118) (lf 1153052358839484472) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8389369933) (lf 3178809) (lf 1130531058946473992)) (node (lf 103916265447589) (lf 1892519) (lf 548880) (lf 16845766772))) (node (node (node (lf 13221568645) (lf 7674521152677973508110) (lf 13221568645) (lf 13221568645)) (lf 15638077641) (lf 141303419347121) (lf 1080973869248479272)) (node (node (lf 46732801122323) (lf 9076861023945032040484) (lf 46732801122323) (lf 46732801122323)) (lf 14295916691) (lf 141304359002361) (lf 963880283634581576)) (node (node (lf 15772016811) (lf 1153056758496673872) (lf 15772016811) (lf 15772016811)) (lf 1585320401457315920) (lf 3359063) (lf 1130531059349127182)) (node (lf 1107986125593821334) (lf 1080992019110461640) (lf 13691543628) (lf 138001863573572))) (node (node (node (lf 11208351879) (lf 1044931880103510030) (lf 11208351879) (lf 11208351879)) (lf 44535388872717) (lf 13724936101522781667380) (lf 112161729380396)) (node (node (lf 1515657) (lf 8781587019075087368230) (lf 1515657) (lf 1515657)) (lf 65426915254295) (lf 3383707) (lf 14362083414)) (node (lf 130303739076749) (lf 1876069) (lf 3178857) (lf 1130533258909286422)) (node (lf 12685058221) (lf 132507057873069) (lf 136353132675139) (lf 1130538761970434152))) (node (node (node (lf 9740205152083120300036) (lf 936839987327189012) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8707854109071898132620) (lf 140204310323415) (lf 16107552880)) (node (node (lf 88255274378863047984037892) (lf 1044949474571255888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1558297154291384394) (lf 3162391) (lf 8855392030659290234956)) (node (lf 132503030849709) (lf 15369543845) (lf 3309941) (lf 1130511269750145062)) (node (lf 97926681115943859833552900) (lf 16175194347) (lf 13422362640) (lf 792724803009429512))))) (node (node (node (node (node (lf 155655) (lf 1044931879700856840) (lf 155655) (lf 155655)) (lf 1026937276964864197) (lf 17114734831) (lf 2031632)) (node (node (lf 909820592747806859) (lf 1108015258624950292) (lf 909820592747806859) (lf 909820592747806859)) (lf 1712271) (lf 9150697582724241866934) (lf 136355549397104)) (node (node (lf 810742502000967812) (lf 135251742343256) (lf 810742502000967812) (lf 810742502000967812)) (lf 1827027) (lf 3195173) (lf 9298239993616737894484)) (node (lf 12148170899) (lf 7986864231) (lf 3277175) (lf 1130534359494672422))) (node (node (node (lf 1409359877) (lf 9076861010750892507148) (lf 1409359877) (lf 1409359877)) (lf 44535120437257) (lf 1657386792527921232) (lf 109963377180712)) (node (node (lf 44531361898509) (lf 1153022670682914852) (lf 44531361898509) (lf 44531361898509)) (lf 62128917192721) (lf 1153060609606910172) (lf 9298113875234985246772)) (node (node (lf 57727112241189) (lf 1153049061109858372) (lf 57727112241189) (lf 57727112241189)) (lf 1810637) (lf 3547567) (lf 140754333794312)) (node (lf 103366241173668) (lf 108807456308923179341512744) (lf 109962102112296) (lf 138001058037816))) (node (node (node (lf 1105927) (lf 7674584203072756809742) (lf 1105927) (lf 1105927)) (lf 128106595131529) (lf 141303419117745) (lf 963886874261880872)) (node (node (lf 1243039680132456452) (lf 936845490657034278) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 64327403610181) (lf 141304291885304) (lf 17047289928)) (node (node (lf 1351139264859242508) (lf 1108015258625015916) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 827427) (lf 3391835) (lf 138001057775636)) (node (lf 136901614297269) (lf 9224444023324234301610) (lf 786499) (lf 1130534362313244752))) (node (node (node (lf 1122313) (lf 7674728318260832927758) (lf 1122313) (lf 1122313)) (lf 100344827939109294114947084) (lf 1684411689229664342) (lf 138550008840236)) (node (node (lf 14765490316) (lf 9076861025044543668262) (lf 14765490316) (lf 14765490316)) (lf 135804653068439) (lf 3326217) (lf 2031712)) (node (lf 97318524510375) (lf 7852630117) (lf 3342697) (lf 1130504672546062372)) (node (lf 2072765) (lf 132507057823917) (lf 1135039055815114819) (lf 140754334613612)))) (node (node (node (node (lf 1106053) (lf 1153035862943596552) (lf 1106053) (lf 1106053)) (lf 1026937276964839556) (lf 140203773485231) (lf 1080973869248479248)) (node (node (lf 13758472331) (lf 7674593214670058078230) (lf 13758472331) (lf 13758472331)) (lf 1826959) (lf 141303956185273) (lf 116560312827956)) (node (node (lf 8412526040113556504708) (lf 1153029269094957112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 2056403) (lf 3162407) (lf 1130493675550572552)) (node (lf 8929043885775664726162) (lf 16577798375) (lf 3219847) (lf 138001058758712))) (node (node (node (lf 2483134469) (lf 936826793187508238) (lf 2483134469) (lf 2483134469)) (lf 57730333810761) (lf 141303419363537) (lf 16107044904)) (node (node (lf 1225023080250834952) (lf 8560226089090658467876) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 16174948553) (lf 1139548160517701820) (lf 14228570196)) (node (node (lf 31338833158153) (lf 1044949469739286608) (lf 31338833158153) (lf 31338833158153)) (lf 1827031) (lf 3260741) (lf 137998105247756)) (node (lf 101717107859607) (lf 136905372803303) (lf 1425475) (lf 138001058267192))) (node (node (node (lf 1543626759) (lf 7674593210272011567118) (lf 1543626759) (lf 1543626759)) (lf 1679563) (lf 7986913395) (lf 11678351404)) (node (node (lf 14429642899) (lf 7674674288259443916838) (lf 14429642899) (lf 14429642899)) (lf 102762974726248130400632852) (lf 3195139) (lf 16644669516)) (node (lf 103915728511141) (lf 1892581) (lf 3473761) (lf 138004279394324)) (node (lf 1548467) (lf 68727060930605) (lf 2031683) (lf 138004279394392))) (node (node (node (lf 22541129293829) (lf 1071934784022446094) (lf 22541129293829) (lf 22541129293829)) (lf 114912724033677) (lf 140204444672231) (lf 12081020980)) (node (node (lf 319523) (lf 101166881636408) (lf 319523) (lf 319523)) (lf 48934106603593) (lf 3457297) (lf 138554572243056)) (node (lf 131403519221903) (lf 7852564517) (lf 3309933) (lf 1130531060825522212)) (node (lf 1613893) (lf 139104127590573) (lf 139654889177155) (lf 17181925492)))) (node (node (node (node (lf 1138823) (lf 1153051256106614792) (lf 1138823) (lf 1138823)) (lf 14430052487) (lf 16040911023) (lf 1135023662652096528)) (node (node (lf 918828891447050372) (lf 792724804888477732) (lf 918828891447050372) (lf 918828891447050372)) (lf 53331750395977) (lf 2072827) (lf 17047126068)) (node (node (lf 1324114368157466630) (lf 1153049060304551992) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 6510321741) (lf 3309863) (lf 1130511267736879112)) (node (lf 64325255864341) (lf 16040911015) (lf 3506557) (lf 138004279984232))) (node (node (node (lf 4630814725) (lf 6124994650483552600078) (lf 4630814725) (lf 4630814725)) (lf 14027399365) (lf 132507057856721) (lf 918844280247222312)) (node (node (lf 14161207443) (lf 9076734923155465437220) (lf 14161207443) (lf 14161207443)) (lf 5839167571) (lf 1153061709118619870) (lf 16912924796)) (node (node (lf 11745468587) (lf 1153049061915164752) (lf 11745468587) (lf 11745468587)) (lf 12986944728738600517712) (lf 3457357) (lf 1130511268139532302)) (node (lf 135801968320663) (lf 136905372803273) (lf 1491107) (lf 1130531062973005892))) (node (node (node (lf 11208302727) (lf 882802293517877262) (lf 11208302727) (lf 11208302727)) (lf 1663115) (lf 1126035163082014898) (lf 9297969755648862617644)) (node (node (lf 1237129) (lf 936839987864404006) (lf 1237129) (lf 1237129)) (lf 120960574963908) (lf 3318163) (lf 16644735060)) (node (lf 130304812916909) (lf 1892515) (lf 3162467) (lf 138000521674774)) (node (lf 2056371) (lf 110016382146554406048989228) (lf 2080835) (lf 17181925464))) (node (node (node (lf 79791760605864921497911300) (lf 9076870019049658892302) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707854109071898132676) (lf 136905775308983) (lf 14228504660)) (node (node (lf 1466531) (lf 107763951403076) (lf 1466531) (lf 1466531)) (lf 778333) (lf 3277077) (lf 17047715964)) (node (lf 1071953480082866318) (lf 15638241445) (lf 3482023) (lf 140754334023716)) (node (lf 97926090784102505085681668) (lf 1957999) (lf 11543085072) (lf 792723703497785352)))) (node (node (node (node (lf 1335435) (lf 1153011673955860492) (lf 1335435) (lf 1335435)) (lf 126458200129670) (lf 62129856946281) (lf 109962840309800)) (node (node (lf 11745222795) (lf 936845490522816548) (lf 11745222795) (lf 11745222795)) (lf 53331750395921) (lf 2072701) (lf 8855355988668131672116)) (node (node (lf 1035927981061849222) (lf 140749837336632) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14832804045) (lf 3211577) (lf 1130533257969762312)) (node (lf 846777897163571364) (lf 1908841) (lf 16644333584) (lf 138005219508342))) (node (node (node (lf 11074117765) (lf 675618015336906766) (lf 11074117765) (lf 11074117765)) (lf 14027399305) (lf 132507057660081) (lf 136352864206888)) (node (node (lf 1243022085866012676) (lf 1153051257985663012) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 16309215443) (lf 141304359002353) (lf 116561655005256)) (node (node (lf 8633859947400709554314) (lf 1108015258624950360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1585320401323098192) (lf 3178841) (lf 1130533258372415502)) (node (lf 1515577) (lf 1117020816129425608) (lf 13690830915) (lf 140754334285892))) (node (node (node (lf 1171591) (lf 1062946278613024782) (lf 1171591) (lf 1171591)) (lf 59928551661581) (lf 13724904574675183108148) (lf 116559775957036)) (node (node (lf 12349259912) (lf 936839989743452198) (lf 12349259912) (lf 12349259912)) (lf 12618104422856315822162) (lf 3178761) (lf 131955757547606)) (node (lf 6936768500368374268044) (lf 7315726437) (lf 3211625) (lf 1130534358420930582)) (node (lf 1548469) (lf 139104127639757) (lf 1135019264605519939) (lf 140754334580840))) (node (node (node (lf 109960357789828) (lf 114361021104148) (lf 109960357789828) (lf 109960357789828)) (lf 8707854109071898083468) (lf 140204310323383) (lf 2031790)) (node (node (lf 88255274414891845003001860) (lf 1071971072335528016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1827037) (lf 3277079) (lf 9298113888429124780108)) (node (lf 11879694508) (lf 1892455) (lf 3342709) (lf 1130517866820010022)) (node (lf 117111747322053) (lf 132507192090799) (lf 13690830864) (lf 1153012773199069192))))))
set_option maxRecDepth 524288 in
private def p16292 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20f4135c0f3073a04720adc4d709f10026003804b009a012441b8009000e012c0248287050a210a004c04701e60e74004811c80d7111411e83c08013056c0b5800700d201ac025804912fe09ac41f81b103922114414863f070e08f411b884110760b24004426b800e05a603380de82b7001c02580491071033607983930239002e23383430751002600580011315001e06680ab00d201ac026804902b609ac42788d701b2233c43e877f0112011c21b828b0522002446c8391043e08e4469873b0592226400380f106ee06440868109002605240a7815301aa0f1c1ad80b5831a076a004c29111ba1dfc023895d1312226446980f100860df400480a3132205a405a84d503b5002614888dd1312234c4ae889906fa010c078828b010a0b940048213130a083418f827c85cb0df402180f102a6043c0c882e5000d002646e877f11b60f1c004443791ae0364467887d05b6034c10884950d760b9616588de84d70334024804d050e214406c882b00d201ac023826b050a215417288531312213411b821f0c7e0e6424942e5847a0a061c8821e84d70334024804d050e2144415815b00d201ac16d82e501822134140826a82b70334055804d0092212c14388c6819b25fc0668437073a03cc055806900d6011c226811d009206bc4318869105e1ce41ce804701a6087c0d980f302da2584436815b0472219c39d82c9108e001c1bb814f032204220adc04900ce21ac125815b108e0df402184d5829e042a226c39d01e6011c19fc16b023900261ad844d001105c6283851e80130e040058009078a107c1af834d067e0eaa0adc95d105d033621b839d01e602ac034806b009221640b888f512fe06bc0db81b3120223b43c9804701a6033443f821f05220a3c11c88ff097623f41c3895d113e0df40218991010a076c27a850d083a112c1d5815b0ac6043c26a81910a420702286c4c9120513d60f081e5021d05c61ce80f3008e04740558049086e21643c9839d01e601a4035806702e214340d781b311da076c0f7804701a621fc47d821f0592092c39d889f06ee001c0c881e30211001e003800109ea0702286c4370156217a21bc39d01e6011c08e850d086e0124023897f03660a1c1ce80d3043e0abc11b873712c2078c0c1482d81e6047a286c39d01e6011c286811c8e770dc400580010592064c0fd8973038114361ce804710ae087c11e82af050a0a0421b8287105a06cc0db81ef00d201ac044804900ce011c0058001019a20d443883630a1a0e0c1d4886f1062157c16484d10a5607ea286c50d10661cec424886112c121c60b380f30e7a021c4b08021008a21860a7818290670e1c005800106c60ea42af84d10a5607ec16482c7106520d6439887110ee262441a4857886e084406989628977126425d4437873a01a40358049008e0a1c21b8857046e087c0698626886f01240358069073a011c21b8861043d10de1088436932b15cc290499181e2010c010495d8326257227ac0c509ea147a4aec00900020e041b2899084e30de4138820e892b0b144ae819711bd09ae11b873501b20ba4171831304d6111c22284950c7d264e18f831292bb001c000895c89eb163c27a45718b1a15c22bec4d70af90a0e140828305c60c4a135c26b056526461d480ff131f141c2af498586fa010c105495f8a9214c241bc287106d03061648007000203024aec0c512be0bd2283c58f0a0d217616d82f48a1b0e041b18009000225741d4808b0ace03f426cc4d90a1920b642e8985131e02ac034806b009a01240238007000225fc427887d11ae05bc16488dd105a23641c8821f05b603024bfc04712fd263e055804d0092011c108897f109e1dfc0b4828f0516035405a80b703b60394189498590ba26144b1c06900d601340248047050e0a144bf882b10a22154164882d10a611141c8821f05b6258c12c82b2931b021c010498590ba0224034806b009a01240238281050e0a141418211047a035405a80b7130a0c14072896110562144429885513130b24416496182ce076a42ec0ab10ba217e026804712fe231a42ec98d086d20b60058001131110de035804d0092011c143884b10b620b41ce82c9043e0b6c4b1825904be0acc42f8961086e21724c6c06900d60124430c00b00020a1c142823d10b620b442e8861059226261b183811311262e1b18989875215d40fd40c185ea15042c784f50181261e0cb86a492c30d8c005800112c207ea4c2c3131307074c073483d907a05ac4474981872a0e740ba497f81e625aa281c28712fd137628184dd0a960cea41cc287107125fe142817692fb03cc090497b863e0b4a4bcc967067525de24c8333083212e24bac0f3073a04824b9c52b0b1e147a4aec38112b90b6619182d892e315cc27b456b8b0a15aa4afc95f09e925be24b84ac92db163c295496b873a047a4b4c56b0b0a14b229ec5990a79146e2c9851a92cf155c2a649658a6215242854963801600040fb896185ea14ac4afc58f0a810cf61a6833d0a5112d624c84b492bb002c000836303f20ea42bac52b0b1e157a1e1c13702e90f061e0834f0785136e26d857492b707540bd495981ea03dc0ed4957826e058a4aac50f0b1a14a24a9c18512a304dc0ee81da929f1634287494d811202b22c8c2b905a9155e2c98590867f157419ec58d0aad0bde19f82f70679) (q (ReplayFast.packedGroup 6 0x22a443c82c9114a22d40d282d9130d07e643c88a5116a06940fc453181e62142291c07b089e119c4b9851889fb21e41a3c0b30592032c17a85010a4a150a0fcc1970d3507361c98247132d070e01a82c9016607ec06585290b1a13f2034c8af03860e44034835d116a0d9c1b688b1115208e40e6889e836703cc0db8850819b0d1c1a0811480fb010441a406f8b1a137c272406980d2237c037876b114a04a444c889f01e60e4c4d480cd023e207403e81b301c225820dac24f052501f603788a5113e04a444c888f116601a44d4881d036a22dc1c388ad11160b7445a844f08ce160c2c0858f0b1a14ac29f807c836b0e4c079811f0ed606d4291814b0872060a0e6c439077901be44f806f009a01244d2889880f703bc03d406f90e601e427385250a8613842c7852b115a01f445a4069934601a403781cd103a02944d4889f108e22640778391133222a445681e90a6222dc1c5854902de045c459851110ba163c1dd852b087207e412f88b08a9307a40c084391162097c0fc89690b1114c6077896311b622c4298825f0a9215bc28b89af0b1306040bf841d085a050445984f7878a0f5a0e6c9a300de01a42c481cd09ed21760f48373116a22c42278871067b0f1419e44f7915a226445b838b133222a40f480ef022e14442c788d8839b268c4cc88a90b12226444f8129114a01bc034876b115a236c298852f0a9215cc28b84f7134e060c45a82c7136207340c880d910f2217444549b1835a052a4d3c0ef085a269a4d7c16f134f22cc1c48116933702cc065485d816603122c4c9a300de1dac0798393023a047c44f888f02ce22cc4cc88a9115a269c2c481b310b9162645b83870b11217642e81da8b13222c45b82dd133614c42a4858908ce113c45a49a7872603cc08e8167023e1dac4cf885d82aa21740c149a39346013402489a7113126b642e83c0934721cc4d149ab9316227a139c375008208e4105820d04e6008415e8312935302944d3c89f134b262c42349a380f2266445481e909c2163c45688d98a5623624c5c16b019925760268078906b09d410543b986ea0ee2308c32f062513964398078838722bc0e184e50c22262c4ae88b089cb0d1c1a084e51132013441a44e5931622c4272839306ba0ef411c88a906da22d24d0c46906b5262e1b388b48c230e444c5835d0c21267e0da81da931722c41b488d7933222a20e1c8af11ae070a4c4c239077925764c4895c92ff012c4bf498986e604a444c889f01e60e4c08e843902d60ef44238049115a08e44c549738a4a162a4b1c373071e184246bc8d712e6258a2bec57d0a6125ce456839101e6047444f816b108e01244c488a904720dd44b9499d89c2163c295899b90e222d24b9c39110ba0ef2291c3910ed6123445281291132227c079811f023a223c23b846d02ce087c1da852306b5235e4568999115200ac46b8899009a25cc45a48d7915a0e4446b4999872208e44cbc375077d235e079811d113e05ac423804911ae0dd44c5c8a9131322d44bfc02b12e721c4418807491af235c45c496b8782217444f4963913204a44aec8df1149233e001809c90df0eec42ec443117101f61c8807d047222a40f4802b10dd01f610f88cf10b901ee1c58114800301ec000807c877308e41dc49038362047a47fc1e9005607ea308c3bb09cb10d445c41c3915e070c44c804d00f613942a485170c2203bc08a88fd8716224445b4611809a01ec270858f0a5618420e1c8ad072203cc0e188a50012222c08f804b036201ec45b84df05ba163427e88f5819602cc43c48df891e22e2467c2cb10f1070e0e188ce8a4709541e341c3915a0e440e1888b11be22a411c852291bf00ac46d807d106320c4295452381a6087a0e1c04b00f613942a485230385237601588708c2322b430888a911b707a401588d983f60b2443c46118472184246bc39308860eea469c3930011233e1c9882c906b20d403d464d83921932448c4891171223e0b680cc90ff08d4456487d80f2139c2928567075121de1c28857105e21da0a5c1550296076a43bc35f075121ce013887890e307a41b6886f858e07ea414c23b105121b6032886b847621a601e807e90cf0b240fd48638a921392430c39900b2087a42fc0391089215e077885489d71614275411381de04a4089883300f121561c280530229214e07780b3022a032c27fc515035315cc27f41a58352073c0d2485180ca25aa427c333080e12ca426c473096911961c18361089e0e8c2ae858d0b021192425c0f1007e041a0a1c37d021d03f6499892f083e24c2017c0ed005e050c07e48498106028a422c083012d210e24c8497098d04861cd812090830c8c16a483f8576115a41ec58f0af120ee00d835a907305bc0c048378a1215ee2b9857a906b0454419c94f09bd20c62c784e0905f253c2ae482b8f5e064c3a94829807a083239dc35b093611441894739871a0eea39bc0ed12ca040235dc1e903f1147607680fc8a1b07a41b1822503f113e61b18229075113d60e0850f0b1a147226bc137010a028a17cc31f03fe09e2134c3d30945099613282f904d1135624b8321095d12b619284ac89a31274199840d097112ae24b84aa899f138424ac00d09a2133a226c375040d10de1bb83bc85cb0d9407e400981e606bc08f4007800e02ac025804d0092011c0048891111e) (ReplayFast.packedGroup 6 0x150c44e43ad80ae14ea1d5c5190a59082616a8208868b0eb41a083aa822b03bc28a812b022a14441a284948ab70164140455980b221a2129c253010d00360d4800c8aa7097435d45518aea151e1b183a68a8b09742864543914204ac44b453b82da0e5c08e453992e2003229bc39d043d044e026811280f7013403d4527825621da274c04d09d1033602980cc85cb03b417240fb81da03ea080c0ed020103fe07680fe83eb07a40fa41f783d207da0fec1e903f9045e0778116822303bc088412184520482278c52709e114962a9855089cf149427345358aee14da277c57709dd134e2c984d28a57164c29a42fd8b320bf2290c5730b0d14662c28538869b156c1a642fd8a8a0bf2269c54705f90036269800c828703c40a1436b893620fa017c36b005d13fe24c884e895b125c256400980c2002221bc393086d115e24d8456827f03d409f44b3893212ca25bc499096d12e624c84b8823b03cc08e410f81e2043a086c0f1021904260788108821703c408543c7893a0f1a254c4970951129e24b84a6831f03dc0c7410781e2041a257c497095d0d4e199835285c70e6417144fd80c2234a27cc05d131513960328974836f09bc10541ab829614a2034c229036d002e00580d700d104561c2806f81de06ac08a4069801601bc4458069009e211c1ce889f067f015c079833e87730c0c149406980d222b20abc05700fd01a6034806f0016015c2728157044208a41dc406f89ca01ba0fcc41f0745059e02980ef133613fc42a406f911622640298069070a22940ab812b044222b403781670015055e456888b001601a44528157113203bc1c2812b10aa146429285430ace13e41d488a906ba08ec41482c505ea059e16d82dd10c222da0abc00b00b203cc1ce889f10a204740b6816b02ae087c1978293061a0bac23b81f882af227c00588ad111608ec45484fd00d20d8c079839d0016016408e816d11660e040b38851115a1dac4cf8157074614842af415780d2107420f88b102ae060a27ec8b705ba13f2290c58f0a5621e4090c035024101f61bc807c8a2b04ac28a4085814605fc4248181010a10f40b2450f849e09f2280c82f074d139606e800a88b70cc425d41b7806a13e42ba8120835720bc1d4400b80d21fe40058135114a116c43c800b0ff201a409a88a5025a226403283cb116e22b4226888b05ba08d44cd81b70a01047e079811f023a06ac4b043cb81e60f2a005c7f900d221fc00543478b2614ea090c1e906c6219a005c12105b6227c3fc8069068e011c026804b00922264445884705d205ac45b800b0a4a139c0008007109220721a3c8ad0ff2048416d887909f6139c0dbc5250a860d1c45a41218242036444584e511321fe402581b689cb22b428781218ff2048444c804d036f01a41c284e4824321e40348121116e0e0c45285590ac615cc29081c1032e22d2090c06901be1fe444f8121036e05ac459884707020124272c4e509ce14942b3855980d20ea41b088b480170e0c005453f859a07ee0f481fa8a4703bc08a451581de0e1408a41b782da048603080f3036e0482005c5670b16002a226c0f30899143e0798851036222dc16e864c89f7009c03c44f5813e008222dc04d08b603cc44c445b809a012c44c888b089b06bc42843cb8736240a1a9c41909750306418807880d322bc03488df01810a3e147831285c7018c174821e839b233c0394069915e0e440348221039a226407782e300b2087c16d88ad089a0d741ba8373115222d445881e9058e0d4c45b844f09ea0e2c23385830b1e15642958579069a07f41e5845a89eb008c03f444d915e0e4403482211172227c22183bc870f0c7c16a435386a622bc1c383750a7d0e1e457839100d208841df42e3839a226445287f9009a04a4171806311160e1c45b838b115a0b740374387915e224427a42e38ff2073444c88a5115e0e440348221043e0b6c45a82e3116e0ba406f42e3825201341c58522839b2294457839100d208840798065043e0734171811f08ee22dc45a844f10f2065c4368879116a22b445481ad0afe034c292888b09f61522171c8af00ca0b8c447889e85c71fe428788b711660e1c45a844f115e01a403283910442087c16d84670b161494280844d05c6222c02588f4889b22bc1c880690442019410f88ad045622a4197844d115e01944d5450f915e22440e6c8af09ea073429f44f58ff213d4456444d85260c0c12782d5089913d645780690456235a274c19700f50ee643488a886a722444574217849e0c4a0d6c36d059a117a03dc12909ea01ea0a5c58d09d10306034822112d622ba037c85310f101a64578069008e01940318899111603bc03780c1091a22b445b88b507160b7422784670b0e15cc28a8116818301bc02f884700b21fe4031888b00ca22641c88047115a227c4cc88a9135a085c06088b705ba21bc0f4835d038621e2060c0c1087222c41b488db0a56163c28889a681831dac1dd83530182121c05281ad103a052c0c1406f80ca226402c87f9008e22941dc88fd00dd0ee644c88a50252227c0378389116610b445683b9115200ac4ce807887730e441dc406f825203bc08a806f0a1d152605982c9006a03121a3c2cb05e903061ba88a912fe22d2034c8af00d21fe406b83910482087c16d888b115a01fc01e88a910f203041a3453f915a))) (q (q (ReplayFast.packedGroup 6 0x3440a804d071206a443a80a90a46144c28b84eb10c607320d4c9450712003440a891900da06740fb8239035107de48c85a70106003440a87e500be0a04197828b04e606a6494802b02250676006881502ab08c449f41498fca0d440aa814911ce0e4c27d4149801a205449c814906a2054445e8029028201b40268079001a205401484e10a0e14741b789468293003440a82270196047e1ba892881db0e2402680a900ee0206419852280db003440a87e500da003c01181491286066c0408827008200fc49488bd110e0494097837111ce242c48c839309f2047c43a81550092091c49c80a901d9066e485814f8336053c494419b86ea032a0a7c00d102a08ac49f4081921605244a18023001a20540a788e7024a22f402189290102221a06cc0d9112902060068815010202ac0528939050e21d2040c00d102a013403a84e109be25b40a5808110ea0a1c49c825d03ee24fa040c00d102a0134040809c829f003440a84f903390526011800d102a04cc45e8043007e24a4443882706c6003440a822d033621d402480a501db01d4270896d0a7e251a036c00d102a1f940768827029201b445e81a9128604b409a88e71232053c48541a980da22f41bb890b019724fc110800d102a08c449c839105c901b6006881500da01c411088270fca04cc092812f1286239c485891901e60e4c27c84fd10ea22540408065023e0a040e882db065e027427681a901960bac058830d131905260068815004a05240cec8750092029403a84df029614820a7c065073a047c0a7819d020d14860068815014a0204024809c8293066c0a48942892b123c4a5419b80be003440a812d11ce242c0b5826a8293003440a87e5121613e44738125025222f448c8377021a042c0a781490336076a076c00d102a1f9407688bd02660494097894311ce242c48c8393092a055427dc065023d1256006881501da22f4485813312860d460c1834f8886252a123c445030503b60068815069e246407688e7025a091a1a7c00d102a04d4123c90b128604fe0a8816e81db1f9448580ed02a2042c425834f06a2066c08f8961002e04fc0ed40ed833a03b211dc25d0c6d07ee17f82ea8177033c05d416f86ee042a0acc2b90c21045616481fa801b003448540ed82b2041a035c375036d013e1be810c801b05bc43a8887022a239c02b800d0442091c11d807f125200ec01c88bd104e03b4040893f0452250c298853700d6034c0e488951232013c0c98520848f24e449f800d022a239c02b822f0446250c123892887570924172c445077908ee01e824500fd00b61be810a801b045447383ad128a015c443800d104e00e403f823b048208fc494893f128624e41c0842306c61612006c11511ce14c402b888702de21d4040802d05ca08fc29b807f05b600f401d80d3125222f444a81e901da013c059800d01950b9608a88e7075a2514443816f10ea24e405382e504760904494893f1286048412e842307550b9602b8537065e035c2c682ea822b035c08a8943127e13ec443805907220904123821f00fe24a4197803b05920bac45e82b90c7203740918918822b15441c2893f09f605bc43a8051110e0b9445e803b092a2464034892906fa042c0a88827010200b406b88950166045224ac16f10ea221c27d82e5117a00ec1c2893f00a203bc4a382cb06c201a41d489290abe0df441e810b021a05440c8882708be0204016834b092a02cc06d889485cb0e14028803306ca156417281410aee14e42ae4577874e10740c14559870a141429cc94f0a4513ee110893f09f6250c1148559125113ee49f822102de21d402880ef110e13ec494805900fe00ec01c88bd104e251c0cc80810c9a148601a81e9016614e42a444fb80b2091a19fc0590aed05be27d816f0a42250c09588e7073a0cfa290c24102de015403f803b117a037448c81310246250c27c88e68a1325c4284416f80aa24fc44385211286091c494803502de00ec45e837101ba24640c980ff0a1225c42a4864c82df015403f822102dd091e01e824700fd1486290893f110e01a4494805510d505be02a816f128615de120807e82df05bc290c37f070a0cfc473416f82de15dc29089388aef01543fc416f8072015403f816f047624a22a3c16b014505be41a88bd00aa00e403f82210aee20c449c816f0a8e1dac473837f067d20d602a803900fe08842bb88311272020c0a8809702160d3c100833f1252151c47345779062020c01c8055106a01fc45e8151012e042c10083270aed20d609884fa9063015440ec0390ff308fc03f476b806e0d941d3855f12da141c35d851d04b2050442f464d81ae22520b7c90b00aa108c4a2816f1091151e1c2876b0c9a151a3b5c55f12da24fc09088868a43209c290864d883a108c4a288391215154609584fb81ba2462181c385025a148a13fc04d025a13ea13dc27b060609fa0fbc03503ed14862a8854488cf113c43884670a4214ba0d5c08104ba06aa2ccc185033d0dae0c6836a8b2704f41ad458f860e163618682928b1715d41a24589817600822c3c55f0745161609085838aea0e8a2c0c25b0a190eae1d582a88af310b439c41f7859207da2bbc24f04ed15ce1af8425074514560298514835702740d581f68adf0d841d44545806215122b3c36d03f5158e01e83750415150e01c807e8a23) (ReplayFast.packedGroup 6 0x155626089768aa711cc1a942f985560be22a8c32703c6151e04a80e682970f340a5453f83fe0b6229cc1df034a042c0734475830a148215cc2b9108111b6236847506b50ff61fe840306b514de1978292880b07740be8103026e05821ffc3ff080a0d6a26fc23509bd0d3e1c2834e83f30e040fc452586c20a3a261c36f098506a616081a88a43077c0d1451d83c212a2276c33309d90c6e02c881c84ff0ca413f40d986360362058c3910161145e11588dc801b00d4006402d808600b2289c0650a6d050e02181428a130c5c14e833a863b061418e450187320b8410f44fd833613ee266897689e31cbc189408383ba020c0d044ed882611bc25944e389c60a4a275c2ad0a1d138e02f8848896b102425a44e188de2682181c04d0605137e1b1858311b907e61af81f88483009c197824106ea20a42b1831f0572085a0acc31f049e0562261c19901fd12560cc8624886f1404291426d84da0fc2219c05b01a910b601b83710a390f6e1b186ba846f08dc1ed43e592f2128a1edc26d1309042e01f810a86830dcc2478340829f010c0a7438d8af6117a0d6c57d0359091621c83930489042e1bd815d0215027621c83730139053e0a9814e86a3049403b434f86be04b41d3426b80ca09aa122c3730779082e1bc803d048a082a1a0c43507750cd62058174863b071c0d1428f87060ea2105c26d04150a2e0f084aa85030f6c1f2835a84ff130c25342738986073619481cc84d30f8c1ec835a84af0bdc056825189e21552038c071015d091e04980e684870ab40da423b844e089440941f7924620341198926839b079c25541b78652129a0d4c32f019e0baa0cec4c108e213fa0cdc47106a505c620484b882ab095c043414f86f6042a0a5c31d0945052622882c2823f11cc25b411d86f612ba08ac31d04d1044e2608409109904261f383dd06b5036622c84a0818b049446540b78b2e149419a408383aa0582039c5950a6a099a036c3770211009e120855a804b01ac0ca811e800700dc035896510e1000600082910005003616685668007221c0068815004a246400188e70252009c43a804900da0d04041893901520204039408380da0d04443800d102a009448c800311ce009c08980b700da0d7400082210106250c1c683bc80db01b449c8285000102de0008433121501b6443800d102a009448c800311ce04a4013887500920004054807310c61594036841d121610b44a1838504660e9a036c00d102a055401289190006239c00688150252221c0138875009202a403984e100da250c000838d12da24fc08a892901630dd44c4406d801a205444380270006239c0128919025221d402480a900e6218c2b2838504660ea2012c00d102a221c00188e710ea01240128943127e08d413f84df129e0c0a023c37d016d009600188e7001a205401288bd024a009c43a8049008e066c03c40479216053c000842d09c225b449f800d102a009c036835d06ea011a036c001071a0ef411c894710e224a2012c00106ee242c2168024808f04544944025892a1ce2001c0031215001e1be8043041d000e000816d072e019408e4001800602c4023882700da003440a8025000e0002012c0b1001a20540238827004a01b403c40038006250c4a288630aca02c41c0806d0752000c4a18361128d02de021820c8107003404188148163003440a80030106250a023c0031286003440a8047010708d449f40479216003440a80b1009221d4041804d11ce011c2a340b18006250c05888bd06ca03644a2838100da003443e881481630364036800d102a02c443a804900f2052448540b1807e03c402f8083004202c444380d900da003440a87e5050e0a2c4858151108a0c9c13b80c5028602dc0c88895009601e405f897109c5052601f88630aca052206cc00d01b220520a4c9450006250c1c0806d02a2042c1ae83a881b3009c44340038006242a065c041036d0316145828e80d7065406c400380da000c062806b01960dd41c8834f077903661b780fe819724e4413800d102a24a413d82270475031649f800d102a0314065892906ea0e440a440cb801a20540018827004a036403680c1001a20540018827004a21c44a3406b80d622f40658221001a20540018827004a036403680ab00ee13844b6814b047224a20a5c3710aa501ae1c8837700d624e422283bd00d6032e11e893880d7032c494800d102a000c413806d052a01aa065c0cb06ee000c413806d001a20541c88149127202ac0e64149888a090c1de40cb86ee032a09fc251078d02761c883bc80d709ec055825d0be9000e00688150006008c014813f1179000e001844501b201b44a2800d102a027447383890292137c03c822107220ef41bb88bd00d6148a0a4c945071203640368538813b027448c8003088a0364036800d102a052403c84e3132a08f421b88bd038206544a341498726088421b83bd117a0d744a3819501fe047e0b881c081b3003440a804d0092239c27c8874818b032c115811e813b221c0018445030603640a888bd0282003440a8027127e01b4059894706de0b2c0cc851d0a120312035c00d102a00a428b886300f2088449f822b125201040354003927201b40068815029206a447384f910ea0124054819d127e000427084df12da052c04e8003128e21c449481cd847217ca0d4c06d128a)) (q (ReplayFast.packedGroup 6 0x23ec482880510b608cc05485f2812f077c0718593034501ee0c483fc808b23bc40288c900f6241a00ec179100a23dc48288c9045a04b430f4013803a004c04b404381e22002007c291001d01060e584dc801f003c0208185008605340074043801e0114021884c808b01040078045055a11fc0af40458082003c02281858142027c42081a505b20af44c84045801e01140a6c04101be077c18e82b908650116020800f10fa01140a6844b02be131c1f4847e808b21f40078435008905d60ea818500b9057e0ef8566829b10f4022c869098d0106007887d03960104263404387d621a2020c1df0ace21a42cc804105b1003e143880300861ce4021800f03ba200c2a381cb0b4e081c0ba8045033e01540ea81d7029a057a0bac00f01e2200c0ee85470086072c2d3819102ea112c1ee850f075e0b8c3f943af8396037a0bac1cb03ba0ebc21a81a300aa06240ba84d6808b02440224803801e077443e84c7065220c2400c0f502c1095618b83150d91003e007804304aa1ce6221873884ab0a1c007804304aa10d439cc1cb0e711fce40187fd0aed1ce606f82e3092518461bd83f484ab003c0e5844b075e0ecc29081d5030a062412a861110f1143e1ce851308d60d6a252c3af076610d40d180f703aa214a008c2c10021003e43e800f0a1e131a007c043001e0a5404c887d098e078419480e70112222c17b854f09de02b4305400f801e1294426458d87220efa252c1e10652039c23fc7f31089003e426800f087a1ce2007c84d1002112c25281c503c21664073800f08fe07542c64801886a1ce60f080ba800708ac00145779002221c2f9450f83c22172138c319062a1b62042c1e1095d010e138821100be225c0ef8443087a0abc0e5824b01be010c042809f0e7102160ef817f010a143c2bb40438026010a44bc1df04e210f443e80ea909b21f42634593830e164a107c3e307d2083a2c9c1d703122132138c21104260abc43e81df00be225c225859304960de4138820f04ea039a2ccc32907d60fa442280e68b27077c00980150b26131c0e5824b01be010e021859901a9164e0ef8269065206242c9489783be0edc21a80ea912b077c39cc739034513760ef80eb898e02ee19484ae81470cb426e80ea8023061c05d400f8022003c051480786f2081a2adc3790ab5162606d858880ff016401d807e810b02140ee817e90030a8c14b85f48ac7077408185628ffb200446288cb026a1ff2400c895100e04ac4004895825a04a447846858d0a1b821f3c37b034905d609b83e702ea21520a6c08d03be25642cb814d0ad1158e2b1816091230c34420459783be25642cb81da911f03c407b81a08ce30844445405b853619c202ac05b00aa037a401c9011006231c03d88ec91171b5c17986c2910f0a7c31b487f86320c5c18a86fe90fb0a6c26086b48d0b0bb436b44d186560b7a230c33309a2118425b411f8d621bac4bb8333023e1a1243cc86d06b510ce43b843285a70c8c1694877803a0064051487587de12a239dc3990e7521ce0f284aa90df07940ed43f186f60fc2436c01f0036028a23dc3e107de11ea2b0c33306b611ec20984ba87730bfc1dc43d78ac20f5a253c32109551186270832507da129a22ec39106b5043601f83770219013e021804e868711841a1845c882b103c20a486b830a07140d14017802e003c04b486983c213523ffc03902ad0186030817a84a704ac3ff413b8276023c129486786ee0692410c1cb0e5d1fd60ff897a882f0e6c243417581ea03cc0ba43f386f60fca208c411082e0d6a3f9c03f034902963f987f5014a02a44104861897a073242fc32703be091a42ec32507d212ba267c4cf00f11fde09888ca818b1fdc45080c5100d1fde3fb812d0266225a2b0c56b0ac105ce02a805702e5216640488cd024a228a3fbc7f7024e1ff21cbc397083511ae15f846b08ad2156084885384aa0d6a40dc1f112411fd63fa881b01562162428c7130f1e04d43cb47f38fea1fcc053880290931e3c3bc81290e25135e26b884902c5213e1c78484909b0b0c189484791a21ffc097889a8ad302442b4417782ee05cc1cb883f80ae20b22b4c1dd011a165c0cf4427858e243a202c3c9084d0f9e1f3840487ab15a41ea483d880e1f92240c32f090220ca287c095064e143a41ac481097520ce20384ba8997132c0e6483187d612ba414c02d0349209e25e8976853706140e28520843b08740104071853601c23fcc35300ba0e6c0ba4571880e1fe2121c333048512b61f484ac8ad315a41fcc57107f1031e0f88264818714c40bd4005818e001406142e192ee130420482e0903b067c04680910e7303dc2cb44b582fa04dc20487390969205602a807e8ff30ccc25c47e5898221322a9c55309f513d605084f48ed7061c4a842e18666093c19382e08e730f0c1cd805c8e5f069401682d88c9b06140ee81a2881b10341ad461180ba07540e881a288af062422b41ad835a00322d3c1030349116e238845a84ab09541e34597830e00822cac08901cd164e073847f8216069a23dc47f08f51636298817480bb05d402e817685c3126425d83130732114417084868b0b25642c981da82df00fc0b7405d80ba20b22bec189034d15de0a880070acf0c8c073456383aa069a2adc041041d15660ff82768a8f0c9c2a34415882a0d6a23dc47b06b5) (ReplayFast.packedGroup 6 0x107c38f816f82a60fca0b4c2850e41059611587ce82bb0d7c20f83a4827f04fc3da82250f81056e1178794827f08a411787b2822f0a143d9410d872a1e6a07fc49d093603c41be835a81d30d9c163825b03e9038e14e83cd002d034e163836d08bd03361c283a8817f0e1421b40b3879e005a053c32d002d01d61278992806702cc01980bf09e6056c4a7850b019a03fa036c8470252048c3fd40578596189201bc12311990016244848d0f62001401b8241101500de2468169000a08e4171402380520d42002c48d091223cc244848d121e245448f80371016145c29984e70056015c0118913000a224c025807900ea02a40558865104a13e44688125114e05440b74005891212340118913121e245448f80371016145c29984e70056015c17183b7036623440268005123a0a4443280a900e90016026890f122a247c28b852f12e214a44a782830712029c453806d03220014441406d92262454141890f00da04340a9882504f60b6448d825d08421bf2011c023071e111411e83bc814f0494291403780ae122424689150506243c48f8023071e23cc01b83ab122500de17482f506da15044b681f510e2096c12e80371236209408588a680af1234244890f122a008c1c782210446244c17288f28047008c0618057051209d41ba83770912009c053847701a6088c005803701d2009449d40d392460a8431440a7814e059406140a780ae0dd41b98377091a1224053851f0a0e038c48d88bf1256034c4a440e381861224246835d06ee0dd414480570046029c28f850711f2088c4518037005e03fc411831b02b9029e02b8377091a122447988a3121a06540e04023891224240618057051209d41ba837307660ddc246818103060cfc0538023007209ec08b80e31221045e15282990be9038e00580251269034e01b806a81870dd424480c3124a1224061881109121234061891500ae0ddc01588bb004a2502061c057051209d41ba837306ee0d74246848901a6038c08b88190ff6202c01b82c7032a030c0354117891212341bb83750512015c071880c81a7034c40b822b1255034e06980e38456243c49688ab00520092069c3cf079a1fec40c880d058e10b401b80d280af0a241ba8377076a12341c7848901d2015c0d580e3045608043fd84770246211c032882c80af122408b80e906ee0e3c45d812300ae238a08bc0e906ea0ddc1c78489022e22ac091805711a9045e1468275027e0f3c1e680e905120dd41bb83b506ba12341c78489044605e40138477107e070c44d82e306360a14149881f111a014c4608031071207f44aa8116827f0dcc1bb848d071e122409f805780ae0bbc41640e985121224246891506ea243c11183b512260a1c171886501d2224a146c31d051a0a241bb848d0912038c1d786e8863b0a3418e43af85e21b8c23b86b6863b1adc177c477004d05961d981830302029e09b837306ee0c6c14280a702c9040601b810085d30b6c01342939156230c16388ba851b0dcc24481b685130ed435584730d8d09d62468377034a09d2141c427123d09d61d98691076a0ecc360827506ea0b6213ac48907660dcc0db82750daa116435984770dbe0bbc4a0427587661bba0d5c1ab1019080610087fb0246202a100c513108d07960f2860f052e184a0f2c2a3053e1bea0e1c0370246070c475850b058e257c0fe41c38202048c0ca88ea835722ac097890e82f3002c491893b02ba00dc163873703f9057e15082a70c190576005893b032a244a09fc91b117e048c47440eb8a2611dc29840e3922a22ec097881081a725940fe40c3906e0d0a053c1d1076a0a1c061817b08ee144a04bc4bd08c1020e1ef813e80f70fb4257404583ca21d2021c0330985010605381aa803b07a40e1401786320f92009c1cb0349003e18583110525001e00e80df001e110400382af10fa0b8c249843b03ba03aa007c00703ba003c43e8013086210f41dc80e702a2010406f801700c615a200bc1dd111d004e0098007001e007406f80170852010a00bc1dd0772112c03180e702ba2072009c007001e21f421583b90722110c21a842b0ac6040c04284c7091e1482003c01d0e5e0074007887d00f6004c214842f0816100c21880df000e005c06880d312fa1ff40af80e2802f100c031821e800f092c108828d0512001c193809704f9004e03d801d0402020c223801301be005c1748492802f037c0c8851305c61ff40bc80448027007404182ad10fa077c42184c701be0ca4073801700260a6c14180d4810700740078083077214e2107c39d06b5020e007820100f6007406f82e30926020a100c07b001e0abc1dc824b042600740ef80e7029a001c100820e840f1b6417686e2800f001c0d2407b803a003c43e842b0882163c1dc843503be081c03d420f8a42040e07b8102840f122422b84a4830b14dc10f414d84ea156a081c1d50312214a00ec1cb003a003c43e84c710d210ec214884111220c1c149401d803a10a4081401d801e21f400e843d088e0ee403d401d820610ec21a800f10fa131c1f4814d100e00720a6c3e904260532081c87d09b900760e2853111160072041c3b910fa01ee04284c68087077402180830346040c03d417982f218e4176863a82f30bcc178864682bf190c179864a82730d6c09c8854829b092c0f0820f000e00542be826881c7)))) (q (q (q (ReplayFast.packedGroup 6 0x10620e82a50f3100c60748117021a1f443f087e3058e0164000802d00621e64148853b0e7e1e140288040821b000414a804f093a126c078837b051a04341ad4117893a126c07887b90f760dec1ca835a81d3000414a804f01d21ee4077c28d0f2103a61c08001084600b41b183a30abe25b42a280e9024209b2074c31106160c14187828880af00340008295009e1f641468796801b000401680ef001a015c3db87db0f9e03a4297897101ae03743ad874f0f52065c2a44057822e1eec3de8305061e1ed416882390efa03743d1812b0f46074c0eb87490346065c02b41178002016414a816d04d6045c0b7c53b001f05ac00741178f3a05b4187830505a2000412d842507920a54027816f0896045c3e9416f82de0b34163874c82df09ac20586fc82db0004016816d0ef20e143ce879502c7058c074416d805a05b43c380d701ba1d7c29387ac82db000412d842506be0a54027803502d31e24182830f05a21e0416381ab0df900d61c28001005a00d42c1850c806b00b401a8583005a07d411e874c801b03bc0008295009e00b438e87210e2e096c39181690ae6157c4b6800c82d31c741c283830e221c94032853b079621440a7c24b0c6d03be0a78381000210841e2802d01de07e20b1c96d0abe15ca0a7c7db00021edc12d8295009e0c1418787cf05a212641638700822f0b1c37e4087891e0eea03fc4470365000603f80010506021c24b84990fbe032e22384c880ff0a0c3cb8001800201fc08b87ba80ff000404380cb00fe05a2065c001010e032c14287e9029e10740d987ec829f058c3c38385029d058e29881b10fd60e0c0a7c4df0fa502fe096804d017d032e0008087050a1eb409a84970932032c20e84c90fd9032e01687d30fd2162c28b4001810e0e04000841f078a032c077c3f90ab90036006870c819700041af802d074501a61a7877880030a0c0a78285019605bc3dc87e1070200043dc87d100d21d42000c16f00fe1c7c015802d02c604b43c2839d0a6200240d8875d0fc600043e882dd08cd032e0ec816d01de1de409680cb00ff08fc03f416d8f2205b41b1802d0f360e041d4416d805a157c4b6879902161cac01883db04b20a4c21d87a0820b0764077c50304d5021e027808705d21f12043c1ad0f660a0c3e18363005a021c3e380ef03f1021e04387a505061f0c0d687b306c600b424e8499072a0cfc082841d08361e4c0a8816d0e5a1dfc11281c2820b0a0c3e180870f4a0cfc3e487b3005a0d142af896d001a1d2a043c2830f861f2401680870efe14c403281b10f9604143e3853b0f25041620f8464810f1f240d680870f6503be2af896d03860b94396408781de041414187c306c600b40ec831103ae0c3c078874b001a25b42af81f9019a1f1c09687930e320a440a88059010e1622077c2830f860e14077836303d200b424e831109360c2c18280f10e760d6c3e5874b072a113c006833d0f8d06b614187c3009e00b40d6872d05ea1f143e487b306c6070c4b6855f04be1e940fc87c7063a0cfe09a812b0f261c641d6877e85eb127424b861084bf1ecc12f82f50f660c1424b830f0f820b4416386fe85eb1ecc1b181c312da157c0fc87c704be0c1418787cd05ea122c3e587c105a20e0c16383a3079e19aa17ac66d079e1e4c2188702835b0a0c3e187b3009e00b4085884b0f8a06443e482f50e960b3400681ad063614bc227857b0f961f341a1848b079a0f3c336431d8f921ecc1828497061e1f0416882c70c8a18741e9864886370d8c00681ad12da0d242c342f590960bbe0e981d703450ba6146879285cb05443c942a582a2060a149c49d092e0fc2146c49d092e0dec0a983f485131f4408584f0838700c40e1427984b60974136c75102161ca211ec2c70ea508e61d68790846f126c24c839b03621212110c6410c72116431141b3892e12642644179893a12640b683968197032c38f416581b61c9a0b1c7ab026a1c7a0a7c7d902de1e5a065c16f0e25013e188830504f2042c13b402d844200b403f80ca805b00b414181650f6e0884023c047130a0c3c1c3402d82ca0884119823502c6053c1d0812d0f6a1274188830b060a03c4016837d009e03fc4c280470282083c39d8191072a096416281b30f161e1c27b87890ada113c1c6414f81e21ed4016837d01fe26140a0820f06fe0e5412c81790fa603fc1bf837d046e0e940ae841d04da053c3e842378aba253c181417983661e1c1e2841f07ae05720b1c16504721ed2065c2830e3a032c1b0872281970a0c38e824102c60d2c0b287170442011c162804f0322032c2b6857b08be1c8a0b1c0f102ca1c5c1be820f0e2203bc07f83950e420c2c182849d06221cec392837f04420a0c38e823d0e3208dc065871f0ad60f141a6844f0e45032e07f83950e42261412c802d02820df4141871d03b2074c11b80cb02c61c7c0bc84f682cb0594114822d044201fc38d4165850608840b2807f0e390a0e0788377040109ee0158580841f127424d820e84db127424b879904da1e4a13ac49b09320e6c24142418e3208f6117871a84730d7c1b087e3046e1f22112c5750199080624e849b08b907f601f8151108905be21f816e8183030447f41c384be1aea0e0c2350f0106ce3bf877d046e1e120d5c4310f1905be24e849702dd045e1ca80ff022d05e624e8497083a) (ReplayFast.packedGroup 6 0x1041ba82d1078211043ca879d0f2600d43c88713058e08c434c40438f4e1e8c1158714808308041ab83be806b00043c78765032a1e72012c01d001200140eb80d7006a00e40ab81b9004a00ec187830b05d600040eb81d3033e1e540eb81b90eae1e7c16e868a8077000401d87670ee6065c3a1403b905606540cc8746806b0c144c140258912053a00ec7970012007438e80010ede00a43d4812f004a1f6a00ec0010ede00243d4800500fe035c3a7875b03260074019c3ad001d00763c181230065002601a8009000a007403f8796806b0074002803b006a1de402081d906160c3c28982eb0a0606bc2724041891608da01ac0350932049c06e87130f2a08d4321403b800a01fc00e4035800201fc3b2401d803a01040258043000204b40998762803b0374025803b000a0024020801d00021c6438887210e1e0e142118127006a15744a78110809700240298009008200043b78783024a010e315803b8012012a00ec01d0f2e1e4c0ad801d0f2e00043b283650ef2049c1c283a90f3a157c28380430e89007624b84990862131424580dd10720004025801d00761c94387870b0e220e0c1b28051024e01ba01dc05906ca00a409980650aba00ec4a783030efd019606683a907061e2a01dc55d0aca253c431830300761cd202cc0010ec61dcc3ba812d060620bc292401d80021dbc3e187830fba1cf41c580510e3a0494054801c8097012c3e187cf0462014e06e871c80970374023c241046608d43e0404180ca144c185830f089a0f2c175400f801e09aa011c305061e0822004c00500120e442478311060a0c3c4cc83c106820b4413b84430f2a1e4c3cc87910f3a096c11182c70df100760408022801311040d94005829a00043bb830b061e0014004801d0fbe049c3c68513089a0baa00ec755000a1fc4000877703a60c1424b81d7061e0e443f781a7033200743df82d7059a1a9c2da820106e61f9c3eb8027889e0dbc06986a50afe0ecc26c86a3079e040200ec75500021ddc3f7819903ae074c0d3849d09360c14187837506b61f5c16a82cb0b6900263eb80050fe20c2c0eb830f00121efc00e876105d60b7428981bd0d7a08a411587df004e1c9a00ec0090f7e053400e822b02c9007600487bf060a0c3c3f782d1058e18e2004c00500120e741c887df003a010411a80d70e4d01060028009073a0e4400e878d0096011c393401d8fe21f7c3c6876105ba059c3aa4009800a1fc4000877706160c3c00e87df06ca0104147855d129e00243b082eb10ae144c3c64009800a0074020814d008e1c9c02580090f19012e00087770fe21f7c1b2828f00521594431895c808f036c0a64041800a1fc400e87df07060534185830f046a08bc39387cd00b20a141058287043e1fb43f3874105d60574226855d0f1a253c0288522803b127424d837510760d6c10f8015041a0c142c84005829a06fc24d849907320b8c3b0804b0fbe001411b84830f1a0b6c029804113321f5c00087770f7e0dc400e8754808305340df804b0fbe001411b878d0fae00043bb8047024a266439387a10f7e010408b4047829a06fc02587df000a1f5c000877703a60c140eb830f13321efc16887ef0eaa069c02384948097053402580dd0e4d012e0a687d705c61d840008777005208d4099804b00f2218c2b28365019a1e3403283ca829b053439380010eee1ec4014812f004a1fba0a7c49b0932213a0a6c05903a60c142a180e68243074c18287ff01cd045e11187cc81870f041c780c30779043607c8146820f053425740ff854e0bda076c51101da048c3fb40ef80021db43b482c70ee503b6462812711e103a611d81f6808f0b1c02340bf83ca0a740af40ab8a6a153a03bc87d0ae101a60e6843d095d015e1f5827e809f079c073404d854e0cea023c2c9111101061248445078100ee02480a9046601da01ac365074d00c61e78319094500b63bc812b0f1d003614f87028003000407f8213008e00060008295006a09ac032816f05061e5c0788035041e0d742988031050600340338001052a013c01684250f22096c13d896d0abe053c42881b10f3e0e0c1d14035806a1e440008031005a003414180350f2e109413d896d0abe01a201ac03105060034000802d006a1edc015836904b61aec29685190076125c24c82a9083a13243ef403b850600340008295009e02a4055873d03fa1cc201ac031001a0004016842506be00d405f877c806b00040188425001a0a54027802d04b609ec4b6855f069e1e2401a81630f0100d61c081690f0d00c6141800d00020a54027802d006200d43dc87d90056097439987e300761e141c2812d009a1e640fe873f015201dc43185650add00ee01a803b0fc2019429d8798807700d43cc8035000200ec3c2826b07ee0a54007403b806a000401887b904ba1ccc14187d9001a00ac14a804f005a04b4076873f03fa1e6201ac03100020a54027810b051a00d412e872a806b000414a804f01dd00c600680670506000414a824b050600340008295009e00b4188863700620a343ec812d0f0a09ac1ce80650a7605ac0c240318506003407887970f3204b41bd820f0ef100361418001052a013c006805700621c7c1468712806303a4086879901d2045c08680310e6601043f087e306c6016401d8001005a14ec0a88785020e00d40c8831b04f1)) (q (ReplayFast.packedGroup 6 0xae42f5802f0112178c2d0832d05e2176407580e90bb903ae3fa8307004a16c2074c1e903d60c5c14f826301560cea070c319009607b40f580e5065a0bf42a5833b0b3a0a8c07082a701d1039607285d70b5e066c2e740e98b76010c2e540e58b860bb42e040e18b3a0a7c2df404b8096173a007c401001d012e07085d10096171a070c1cd097a175a025c32d03d607b418c84d30a9a012a06dc4c9023d034e0f38329020e00ba015c371045600aa043c333106501f648b881302522392019c137039e062c0b08087007e0082012c24f03ce01ec0128321092e0c4c03a80bb00660af401b80b3027601f2066c3eb097e06da021c1ff05a6010c15d82130081032e1c783bb090e15e4242844305ce12e2062c8090252233200ac4050105002600a8008804f0054013407f802a01fa04bc015012d030e00a847a818300542b040bb802a104205bc015082902ce00a84f48163005427040a9802a042204ec01507fd014e00a846c808f00541344041802a0a0201bc01506b500860108015802a03cc2d280f1008e03b401b80f70b6e01042e6404380860c343fa4047806e169407880f3002a037406280530882123c1ab83410106005401b84c7008e02a42cf886d01c2029201bc5a5002a00da036c1f701d224dc116880e807b01b446888a7024a202a00ac5d50b8a00f42d680f706ae12641aa83590b0a03944bb843d01c213ac223817d01e2166c2d480150b7a0a7c005403d807a02c404e85ec8163166c2e480b106320a9c1968183067615342ab84a3079a15442de40b1823e00f4264809d893202740c140a98932256204ec1e312b102562038242803f0a9c059401b863202dc06c4015802a03d400d801f0b4a165c07c85b280eb0aec03a408782fa255a041c1e7017500ae01580c080870c7c021403b897e00ea040c3210b2101ee192807a80ff0ff409c407d86ae0872038c08b00e101e60e3864c80df12f4253406b897e12b2034c1e710b901960f384d50a7e0b6403e802e800708440014059892e21ba029c35706aa021a01bc0f301e2216406e803680a3079c1948068809f02644a6404b86320ce2001c00302b1011e07980f5066900de07980f1114600dc4794017879e0a8400b404385621562020c489037500f624b81e712b100ee1ec84b905fe0c244b781d1078d003e23e800e806b102425d4033827a020a017c329009d00b6178802985460bda002c32b0009009e23e847906b500960f38329048d008e09b808d013e055200ec0ab04c1003e19884b28013104c2064005862a0ce2001c00f00060e7c004800501d6124a002c009000a00040eb81d3034200ec34d4005801e000c0028023004a08d41148717003a1e42012c7b5045a00a438d4023800a0024001800f004a00b40798023041e0de43e88027005300743ca402780021db409880470e360a1401487d300d60e044c7815c804708bc11a8023004e011c0198792804f0a14390801d0f35008e079820f06f208d4011871f003a1e62011c381045e08d4012802d0002075c0e981a106c2125c01180470e1e04c40ca815d0abe141c01780fb0e120504389826f088e009a011c01d00461e4a012c025003a1e3a016c7d5045e00b439187c90047041400ec4970932032c019400f800600240118035003a00940078723005b08d43ea40258f4e08d438a401d83821c42007c00103ae074c0d0801d001e1c3c0ca804105c606e4310400f8002075c0e981a1003a08d43b68029001e01ac029850505c6253c28a875880470094002802d0862111c21e800303b20c441828035027e00f440a817b004605fc04a827c806b0024001801d0002074c0eb819f0076188a00ec001006a00743b34035800204c40958762805b035c0048003005a075c0dc86270012000c0eb81b9005a1e543bc87450eae1ac41788166804b06cc002401d8262049c3bd4003801200ec001400f8f4e06543ea4003803a000c182830f004a0dd401e800e804b007400280250886000c1e084890012048401a809d061e0c14168800103ae074c0d08311092e12640258042806b075c0dd800103a60684077805100a60b1c3d780350f11014e0eb81bb0f4e00d43c0405183ae06ec3d180350ef9012e35186a7079a1a74065827680870c3c18282d10002075c0e981a10fa21eac3dc87e30ee21e1416381230c49009e01380430ca60f3432a404387a60f3c34f40278d42195c1e886a88007007400280250886002400081d3060a125c0eb830f00061c54387871b01861c940d08723032a01041c98245077a1c7c1ba82d10e2e0b1c01386a680830004387871503ae1c440dd803582461882001c01d004a00140048002801f0b5410640038886000c14a8035001e08c411380b10f69003e00081d703a606841888305061e02c404e82d104ee010409781250ef605e40074041892e18f432082210c6e0f343f1403580021db4118829500020c44182830f01620274168876901de09dc3b8825b0df1000e00084970932000c065800a8007110c0588003092e126409780cb0f49000e00081d703a6068424b84990086032c3e087c900061eca012c01d004a001400482ef060a0c3c020804b06ea0b443ca879d006a1c4c3c882c704561a62021c30f060a0b4424b87af00860882025c48903ae080407981bb01e621242d14041800a002418782ef060a) (ReplayFast.packedGroup 6 0xe601c80158c160cb4003802700ca005402586d5062a00fc00286c10422029a025c065054e0bdc19d83150d1e012c05382f10d7e0aac00580f90c590056378860b0d720a9c2a784db0392020c00a83ed07be014c24940478666011c12781e7005e009403d811080d7079c03540638286092a008c2bd022d001e0c8805b002220840034051867219940288606806f13040b840118022001c14d85550d71004e30586f700661b4a008c007002609c41968011006e029c14d865900c60bb410386d5003e1802008c007002609c41968011014e19a401c800506761b541538600802301b400380110026072c0ef818300ee217c19381a301ce07540478093025205cc06f4077865a01dc2ff810f0c0901de19680f700720cea036c06d0cbe0bcc108865a80db001c009832d0cd200e419c82f7022a0a9c04840398a9a155c01c4013865200bc009810b0109018e19683390a9614f435782b706a6118c26840558dda1bcc00f860680731bc401886f6806f072c235847108b602dc4338492801f08443634007800e00dc0f0886b01ba068c01c81d5001e05da01cc0390241014606780430de600cc367403d8ce21a1201bc29b00c21ae2007c0510305001e00381c50d69001e003800f099600da003c037000e073201bc475001e131c01b818300c600dc19680d6806f003c263847500aa00dc298803d00fa0ddc108858c80c714c40464037801e11d406f805501a2131c0ef80630816068c0ea81d7031214c40bd809f023a01b443384450872032c01b8103076215da036c4c704220a1c31f882900d9018e205852103aa26040ba405581be11d40ef81a3030e018c06a400f88ea018419480df0a4207540c48187024a048c0c18055001e0352030c07709f5015602a8060824b1fe4091c0b707ce0212090c09f0142225208ec85f0b2d045e24c8333042d010612782ad065e138c10c804109d5045618c83150e0d043e07186088203005c07ec2110bf903be19880ee80b7016c337403f85e600fa075c297024903a622a818e81af17c430d862f003e18ca067c6e105e21b0a01fc2a3066d009e0f38329023a00fa007c4bf001e009a064c4bd0191031e14c80c6808b12f428e81cb07c2011424840c9822e0bfc25c84b7081e0112062c2af0015030e09b81308183078c01040bf898210243f284b48163199c0718662814b020c1f783e101860dac06040a387a21bba019c29f02010006000803280370bcc00d4073862e01ca03ac307024100360068126808b12f4022400585da0012023c49b00e900ee00480a6804f12fc01d81e105160c0425483e3008e009c22b4073820204541e982fb00e500fe087803f005d00e601c802e806704dc019408d818a23ca019c11903b6063408d803280fb01f4046880b025a234202bc08904ad00de49d891311c224f444284e9101d002615c80088043126409b81da80130024010403583c604ca004c05708e20cc401a846b01e2002425d40358aa2084402b8861033a00d405f8091065a0cec2a6855701a500d615c8057006a11c40f181a9006e02c410d8132806f084402b803508e206a40648861033606742a882b3017e21fc01b8099014500de068812301ae06040524035857200863388057006a04ac01780cf066200dc17582c1004100de2a880cd0652127c0f1814108f211f40758027006e0d740748211056602fc4998931125e03f41e2838107a9033e06880cf024600ba095c3e1010500d615c867100690036153800c806b015c09580350cfd04ae02b84cd09fa060448440f7854e0a7c366405780ae182a069c6010c1203642fc40b1860207ea048c319062a185a046c0f700f901e617b8251015d015e02b86f500f21ae2010c08d0122086c010405780ae0ae42a8812a80af0ae437a86970aa21b6c19686d3053e0cec2a6855701b21bdc02b80d304221b4c05886c682530344094413381ce048e046812282570c54095413183160162097c6d10d920364346412b862e1c02058c2b3016100d60be81370662102401a883508fa0172094c0cf0041049e30a829d0c3102c6179881a808b01140584125862e0bcc0f88337015702ac13241238122008200ac39f0029029e05386e48243048c0da40a7814e0484370412385561402090c4bd12ee19e208fc091005d045e25e887282230024271410981160f440a2403787de0f8401b4107933e114c20b40a7814e1b8a082c20505b103ee24c824f06a60ccc0a48312814f1b8433c80fb014e1b7430186df065a007c2a88660814f19e407d80a682030c6419d8967022903ee2aa86e4814f180c36e86cb053e1b7c1e680a681ef04d412940b5893602d200ec01d099d03d62288877058503ce2c782bd016501fe260807e806702a401940f18396169a03fc4ff080e11a427680a900fe0ecc22440ed849e0be201dc3fb00750396044802e803b00742e3404b8652125c19780ec803b0074072804a81df125c19480ed849e0c4c160821b005e024e0478093004103ae25884aa81d30dcc04140e187de020a00ec0e1009603a407585ef093200742ef80ed02b21792076c01d0bbe0bc429f85da803b0cb4191801d0bce20f42dc401d853a0c5c0f481eb003a14241e8854d0b5614ac0f1859504c503ae0f384d5079201bc13985e900ca1784196801d83d207ac18b829d003a1422074c04b01c2))) (q (q (ReplayFast.packedGroup 5 0xcb419c854d0a36181c08486ec8027000c367800b8006001c005865d0ca20c5c19685f7053e0cec327854d0aae004c33380d90162197c4208307006e19a2009c00b0c9e209c334400b8026002c196803301c61814305883d0bf5002e00b8013062e001c304832d053e0cec2a6854f0a3613bc319808b0d2a01c407c86c5015e0434033801d076e0abc031800a803b0f4c0514017802e029c040827310c21b6c0f38329003a0f24257401d90c20cb40098317002e029c0728007003a0a7c19d854d0a361a5c0868634803b18141e880eb01f9005e139832b03ce004c430801709aa00bc16c83c9011207bc3788019853a02ac284401790c21b6c002854f09de1534295851b05da004c0728007004e0c5c37883d1053a031c132826703e6093400b860b0d2e174c08680bd00f202b4024801c802f00142a6834705da0adc18b82cf10f61ae434b81c9032a2202009c003002e1ab419685ff0da2007c366883d0025005e0018675104e1b4a00ac1e700dd004625f81cc801f0bb4382400380061994007865908e60d4c3274003801e0c9c0018025001e000c0358015014e0cac0088043002e00b436283190ae213040284017865618242fe831905e20ce2008c0a7000a0c9c30080290666045c04a84070982155407a84b2800700440018011002e006400a821104e20cb4020803f008d00663028609065a040200bc00f01de004600a800f064e029c19580050032005c0168041002200c4023c6c1003e1b12020c271009a1b5200bc3270c0a18243008011002e17f4018c0ed042a024a00cc015014e00140078019012e00c402382950556033c17b40318daa1a1407f4019800a01943004015801e0c9c00a8019004b045c2038481057e0b840204019802a152c29e800f064e029c1958117012a0ad402f8571010e1304231850105be010c34240158a9a155c0078015003213f433e80310d01006600a80ef001d005600780a70656005400c8025003e19f42a986b2807309c425084590da9009634085530d6d006600a800f0666025c00c80250cfd006604b86ed012e153c27782a70cfe0c9c08b8353083203ec00c802f009e01d200ac54d0aae003c30280310c12025c303400f8cd2014c0018053000e0cb400a860b0072012c138833b0546003a029c007065a005430580390096015402980a680ab010c37b86c706320a8c19d4053802a001c01c804b000a1b6a025c54d0aae0c9c34b86f701b21a0c36d82d505b2041415d8203013a0ab4079403980d20052014c6d700861b0c0678028802b0cb400a8055099600563788039002a182c19682a7003e0bdc19d82710006029c178853f0d89) (ReplayFast.packedGroup 4 0x3602d8005800a003c00680150322000c00980110cf9004e00684c10ae1003e196841d001a001400a81910006154400780118182154c0088840801f1a040718674800b00344308025000609c4196800f003e029c002833b0c020a7c364400f86660cb400681910a9a155c09780d3053e003c01b807f055e004a007c32d001e154c35b80e30071003e33e814b0d01003600e800d0006029435a400d804a007c053801d004e000c0668619001a003c0108686804f007420e801f001a181c34280030cfe00860f3802106a6106400c809900ae00ba012c5510005007e0048002803b000c004867f03c6030427d800b8812005c0058352803700ec00140198016256a00bc17d0785004e3398681003619da005c2750015004605c80e8801707540834003801619941968013062e007c14f833b0a9e13bc01980070006002c008801700321bcc013801c803f002c3034019858a0c5c19686070d260034376808b06760f442a6854f0032146c277810d028e02b4057809b0055005e00983170016001c303832d00660ce4379854f004e13bc00b86ed003b181c00e86c300e218c200bc317065a0ce42a6851b02110046005803d0016004c008860701160a7c03986f28023002c00b80110de900763038693053e18c407c80c4802f000c005801304aa)) (q (ReplayFast.packedGroup 3 0x4001849f01b6154c002400980021ac2003c0010dcd0016000867a8007000437486eb10c21b9a000c0030aa2000c0f1800700120014011840b0001001600286b8800305f409b80b5002e046c00080a902c10026004801b0656001436986f101c61bda004c003000e001407086b9065204dc0f180c3016a016401a80bb023202844ad40078d0600160068003000a02fc00481e300160302002c005000e003424c80c112a6003c003813700c20d4c20c80f1039611bc02e81a502a6040a007c005000e003424c876b018200240ee8045023e02cc1a9841900310016002800f001a154c344400f801a001400180c90d25) (ReplayFast.packedGroup 0 0x900020014003800302261baa001c0010d62)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16292 : (runProg 6 (evenMask 217) (s16292,get4 s16292 0) p16292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h31 h60 h64 h74 h76 h78 h80 h84 h99 h103 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u31 (R u29 (R u15 Z1556 15) 29) 31)
  have u27 := (R u31 (R u29 (R u15 Z1565 15) 29) 31)
  have u23 := (R u31 (R u29 (R u15 Z1567 15) 29) 31)
  have u63 := (R u31 (R u29 (R u15 Z1569 15) 29) 31)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s16292 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6818 u24 24),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1750,Z2818,(R (R (R Z4852 u32 32) u72 72) u96 96)⟩,⟨⟨(R u1 Z195 1),(R (R Z7241 u74 74) u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u103 (R u99 Z2004 99) 103),Z3044,(R (R (R Z5540 u23 23) u32 32) u96 96)⟩,⟨⟨Z908,(R Z7665 u24 24),Z908,Z908⟩,(R u109 Z2314 109),Z3430,(R Z5801 u63 63)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R u49 Z2576 49),Z3850,(R Z6424 u108 108)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z6974 u24 24),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,Z1818,Z2843,(R (R Z5340 u27 27) u84 84)⟩,⟨⟨(R u103 Z345 103),(R Z7506 u24 24),(R u103 Z345 103),(R u103 Z345 103)⟩,Z2047,(R (R (R Z3181 u30 30) u61 61) u64 64),Z5623⟩,⟨⟨Z988,(R Z7741 u108 108),Z988,Z988⟩,(R u109 Z2361 109),Z3585,Z6016⟩,⟨(R Z1355 u122 122),Z2647,(R (R Z4039 u60 60) u72 72),(R (R Z6492 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7062,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u99 Z1854 99),Z2883,(R Z5380 u84 84)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z7563 u64 64),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u109 Z2122 109),Z3295,(R (R Z5713 u32 32) u96 96)⟩,⟨⟨Z1095,(R (R (R Z7831 u64 64) u108 108) u122 122),Z1095,Z1095⟩,(R u49 Z2490 49),Z3726,(R Z6168 u64 64)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R Z2679 u84 84),(R (R Z4527 u32 32) u96 96),(R Z6604 u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7114 u24 24),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1945,(R Z2972 u60 60),(R (R Z5458 u32 32) u96 96)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z7611 u64 64),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,(R u99 Z2229 99),Z3352,(R (R (R Z5740 u32 32) u60 60) u96 96)⟩,⟨Z1143,(R u49 Z2524 49),Z3795,(R Z6292 u64 64)⟩,⟨(R u93 Z1533 93),Z2769,(R Z4619 u63 63),Z6676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6828 u24 24) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1760 u97 97),Z2822,(R (R (R Z4857 u32 32) u72 72) u96 96)⟩,⟨⟨Z247,(R (R (R Z7291 u64 64) u74 74) u122 122),Z247,Z247⟩,(R u103 (R u99 Z2015 99) 103),Z3083,(R (R (R Z5587 u27 27) u32 32) u96 96)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z7672 u24 24) u64 64) u108 108),(R Z931 u84 84),(R Z931 u84 84)⟩,(R u109 Z2319 109),Z3493,Z5956⟩,⟨(R u93 Z1287 93),(R u49 Z2588 49),Z3856,(R Z6440 u122 122)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7037 u74 74),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1832,Z2868,(R (R (R Z5358 u27 27) u84 84) u112 112)⟩,⟨⟨Z360,Z7523,Z360,Z360⟩,(R Z2053 u39 39),(R Z3206 u122 122),Z5648⟩,⟨⟨Z997,Z7761,Z997,Z997⟩,(R u109 (R u78 Z2365 78) 109),Z3632,(R Z6036 u74 74)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z2652 u60 60),(R (R Z4326 u32 32) u96 96),Z6512⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7088 u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1863,Z2887,(R Z5401 u84 84)⟩,⟨⟨Z512,(R (R Z7571 u24 24) u108 108),Z512,Z512⟩,Z2151,(R (R Z3314 u96 96) u112 112),(R (R Z5718 u32 32) u96 96)⟩,⟨⟨Z1122,(R (R Z7847 u64 64) u122 122),Z1122,Z1122⟩,(R u49 Z2496 49),Z3756,(R Z6196 u74 74)⟩,⟨(R u76 Z1449 76),Z2734,(R (R Z4538 u32 32) u96 96),(R Z6620 u122 122)⟩⟩,⟨⟨⟨Z147,(R Z7145 u108 108),Z147,Z147⟩,Z1950,Z3026,(R (R (R Z5463 u32 32) u63 63) u96 96)⟩,⟨⟨(R u31 (R u15 Z741 15) 31),(R Z7626 u64 64),(R u31 (R u15 Z741 15) 31),(R u31 (R u15 Z741 15) 31)⟩,(R u99 Z2235 99),Z3382,(R (R (R Z5745 u32 32) u96 96) u112 112)⟩,⟨Z1177,(R u49 Z2528 49),Z3810,Z6364⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2774,(R Z4719 u63 63),(R Z6692 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6868 u64 64) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u103 (R u99 Z1796 99) 103),(R u103 Z2829 103),(R (R Z4865 u60 60) u72 72)⟩,⟨⟨(R u78 Z290 78),(R Z7335 u24 24),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u103 (R u99 Z2022 99) 103),(R (R Z3101 u108 108) u122 122),(R (R Z5604 u32 32) u96 96)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z7705 u108 108),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,(R u109 Z2325 109),Z3500,Z5980⟩,⟨Z1307,(R u113 (R u99 Z2604 99) 113),Z3874,(R Z6456 u24 24)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7049 u74 74),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1836,Z2875,(R (R (R (R Z5370 u32 32) u60 60) u84 84) u96 96)⟩,⟨⟨Z406,Z7541,Z406,Z406⟩,Z2068,Z3242,(R (R (R (R Z5658 u27 27) u32 32) u96 96) u112 112)⟩,⟨⟨Z1004,(R Z7798 u108 108),Z1004,Z1004⟩,(R u109 Z2420 109),Z3639,Z6080⟩,⟨Z1395,Z2660,(R (R Z4411 u23 23) u60 60),(R Z6532 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7100 u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u109 Z1905 109),(R u113 Z2933 113),(R (R Z5432 u32 32) u96 96)⟩,⟨⟨(R u76 Z547 76),(R Z7587 u64 64),(R u76 Z547 76),(R u76 Z547 76)⟩,(R (R Z2183 u108 108) u122 122),Z3320,(R (R Z5723 u32 32) u96 96)⟩,⟨Z1133,(R u113 Z2507 113),Z3762,(R Z6216 u74 74)⟩,⟨(R u93 Z1486 93),Z2750,(R (R Z4547 u32 32) u96 96),(R Z6636 u108 108)⟩⟩,⟨⟨⟨Z160,(R Z7156 u108 108),Z160,Z160⟩,Z1967,Z3031,(R (R (R (R Z5521 u23 23) u27 27) u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7637 u24 24),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2247,Z3399,(R (R (R Z5749 u32 32) u63 63) u96 96)⟩,⟨Z1186,(R u49 Z2532 49),Z3818,Z6384⟩,⟨Z1723,Z2781,(R (R (R (R Z4788 u32 32) u72 72) u84 84) u96 96),(R Z6712 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6882 u64 64) u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u103 (R u99 Z1808 99) 103),(R u103 Z2833 103),(R (R Z4898 u60 60) u72 72)⟩,⟨⟨Z300,Z7493,Z300,Z300⟩,Z2042,(R u109 (R u93 Z3147 93) 109),Z5610⟩,⟨⟨Z979,Z7725,Z979,Z979⟩,(R u45 Z2332 45),Z3506,Z6000⟩,⟨Z1327,(R u113 (R u99 Z2615 99) 113),Z3881,(R Z6476 u24 24)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7056 u24 24),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u99 Z1847 99),Z2879,(R Z5375 u84 84)⟩,⟨⟨(R u65 Z452 65),(R Z7545 u64 64),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u109 Z2110 109),(R Z3261 u95 95),(R (R (R (R Z5662 u27 27) u32 32) u63 63) u96 96)⟩,⟨⟨(R u93 Z1077 93),Z7810,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R Z2458 u16 16) u64 64),Z3691,Z6140⟩,⟨(R Z1407 u95 95),Z2675,(R Z4507 u27 27),Z6552⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z7110 u24 24),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,Z1924,Z2965,(R (R (R Z5443 u27 27) u32 32) u96 96)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z7606,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,(R (R (R Z2188 u74 74) u108 108) u122 122),Z3328,(R (R Z5736 u32 32) u96 96)⟩,⟨Z1138,(R u113 Z2519 113),Z3767,(R Z6268 u108 108)⟩,⟨(R u93 Z1497 93),Z2762,(R Z4579 u60 60),Z6656⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z7207 u74 74),(R Z165 u12 12),(R Z165 u12 12)⟩,Z1972,Z3037,(R (R (R Z5536 u23 23) u32 32) u96 96)⟩,⟨⟨Z894,(R (R Z7651 u24 24) u64 64),Z894,Z894⟩,(R u45 Z2299 45),Z3418,Z5754⟩,⟨(R Z1199 u95 95),(R u113 Z2554 113),Z3843,(R Z6404 u24 24)⟩,⟨Z1735,(R (R Z2808 u39 39) u63 63),(R (R (R Z4827 u32 32) u72 72) u96 96),Z6798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6821 u24 24),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1755,(R u103 Z2819 103),(R (R (R Z4853 u32 32) u72 72) u96 96)⟩,⟨⟨(R u65 Z221 65),(R (R Z7247 u64 64) u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u103 (R u99 Z2008 99) 103),Z3046,(R (R (R (R Z5541 u23 23) u32 32) u63 63) u96 96)⟩,⟨⟨Z927,(R (R Z7666 u24 24) u64 64),Z927,Z927⟩,(R u109 Z2315 109),Z3460,(R Z5811 u60 60)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R u49 Z2577 49),Z3852,Z6428⟩⟩,⟨⟨⟨Z35,(R (R Z6981 u24 24) u64 64),Z35,Z35⟩,Z1829,Z2846,(R Z5342 u84 84)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z7511 u24 24) u64 64),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z2048,(R (R (R Z3182 u30 30) u61 61) u64 64),Z5634⟩,⟨⟨Z991,(R Z7747 u64 64),Z991,Z991⟩,(R u109 (R u78 Z2362 78) 109),Z3586,(R Z6020 u122 122)⟩,⟨(R (R Z1356 u74 74) u122 122),(R Z2649 u60 60),(R (R Z4266 u27 27) u84 84),Z6496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7064,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1856,Z2884,(R (R Z5381 u63 63) u84 84)⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z7565 u64 64) u122 122),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,(R Z2133 u97 97),Z3301,(R (R (R Z5714 u32 32) u60 60) u96 96)⟩,⟨⟨Z1114,Z7835,Z1114,Z1114⟩,(R u49 Z2492 49),Z3732,(R Z6180 u74 74)⟩,⟨(R (R (R (R Z1438 u12 12) u27 27) u32 32) u60 60),(R Z2680 u84 84),(R (R Z4531 u32 32) u96 96),Z6608⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z7120,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,Z1946,Z2999,(R (R Z5460 u32 32) u96 96)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z7617 u64 64) u108 108),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,(R u99 Z2230 99),Z3355,(R (R Z5741 u32 32) u96 96)⟩,⟨Z1145,(R u49 Z2525 49),Z3797,Z6352⟩,⟨(R u93 (R u78 Z1534 78) 93),Z2771,(R Z4683 u60 60),(R Z6680 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6838 u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1761 u97 97),(R u103 Z2823 103),(R (R (R (R Z4858 u32 32) u63 63) u72 72) u96 96)⟩,⟨⟨Z263,Z7312,Z263,Z263⟩,(R u103 (R u99 Z2016 99) 103),Z3085,(R Z5592 u27 27)⟩,⟨⟨(R Z932 u84 84),(R Z7680 u24 24),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z2320 109),Z3495,Z5960⟩,⟨(R u93 Z1292 93),(R u49 Z2590 49),Z3857,Z6444⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7040 u74 74),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1833,Z2871,(R (R (R Z5363 u32 32) u84 84) u96 96)⟩,⟨⟨Z366,(R Z7530 u64 64),Z366,Z366⟩,(R u103 Z2057 103),(R Z3207 u122 122),(R (R (R Z5653 u27 27) u32 32) u96 96)⟩,⟨⟨Z998,(R Z7762 u64 64),Z998,Z998⟩,(R u45 Z2383 45),Z3633,(R Z6056 u24 24)⟩,⟨Z1388,(R Z2653 u60 60),Z4363,Z6516⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7095 u24 24),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1870 u108 108),Z2889,(R (R Z5402 u63 63) u84 84)⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R Z7572 u24 24),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,Z2152,(R (R Z3315 u96 96) u112 112),(R (R Z5719 u32 32) u96 96)⟩,⟨⟨Z1124,(R Z7848 u64 64),Z1124,Z1124⟩,(R u49 Z2502 49),Z3758,(R Z6204 u74 74)⟩,⟨(R u76 Z1455 76),Z2742,(R (R Z4539 u32 32) u96 96),Z6624⟩⟩,⟨⟨⟨Z148,Z7146,Z148,Z148⟩,Z1961,Z3028,Z5474⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z7631 u64 64) u122 122),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,(R Z2238 u108 108),Z3385,(R (R (R (R Z5746 u32 32) u63 63) u96 96) u112 112)⟩,⟨Z1180,(R u49 Z2529 49),Z3813,Z6372⟩,⟨(R u49 (R u1 Z1678 1) 49),Z2775,(R Z4723 u60 60),Z6696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6873 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u103 (R u99 Z1797 99) 103),(R u103 Z2830 103),(R Z4872 u72 72)⟩,⟨⟨(R u78 Z291 78),(R Z7352 u64 64),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u103 Z2027 103),(R (R Z3102 u108 108) u122 122),(R (R (R Z5605 u32 32) u60 60) u96 96)⟩,⟨⟨(R Z959 u23 23),(R Z7711 u64 64),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 (R Z2328 u77 77) 109),Z3501,(R Z5984 u24 24)⟩,⟨Z1321,(R u113 Z2605 113),Z3875,(R Z6464 u24 24)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7050 u74 74) u122 122),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1837,Z2876,(R (R (R Z5371 u32 32) u84 84) u96 96)⟩,⟨⟨(R u1 Z408 1),Z7542,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z2082 u72 72) u112 112),Z3258,(R (R (R Z5659 u27 27) u32 32) u96 96)⟩,⟨⟨Z1005,(R Z7799 u108 108),Z1005,Z1005⟩,(R u109 (R u103 Z2422 103) 109),Z3641,Z6084⟩,⟨Z1400,Z2665,(R (R Z4426 u32 32) u96 96),Z6540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7101,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u109 Z1906 109),(R u113 Z2934 113),Z5434⟩,⟨⟨(R u76 Z548 76),Z7589,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R Z2184 u74 74) u108 108),Z3323,(R (R (R Z5724 u32 32) u63 63) u96 96)⟩,⟨Z1134,(R u113 Z2508 113),Z3763,(R (R Z6224 u74 74) u122 122)⟩,⟨(R u93 Z1488 93),Z2754,(R (R (R Z4549 u32 32) u63 63) u96 96),(R Z6640 u108 108)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z7161,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1968,Z3032,(R (R (R Z5532 u23 23) u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7642 u24 24) u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2253,Z3412,(R (R (R Z5750 u32 32) u60 60) u96 96)⟩,⟨(R Z1195 u95 95),(R u113 Z2549 113),Z3823,(R Z6392 u122 122)⟩,⟨Z1730,Z2782,(R (R Z4789 u72 72) u84 84),(R Z6719 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6889 u24 24),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u103 (R u99 Z1809 99) 103),Z2835,(R (R (R Z5316 u32 32) u84 84) u96 96)⟩,⟨⟨(R u15 Z305 15),(R Z7500 u64 64),(R u15 Z305 15),(R u15 Z305 15)⟩,Z2043,(R u109 (R u93 Z3150 93) 109),(R Z5614 u60 60)⟩,⟨⟨Z980,(R Z7726 u64 64),Z980,Z980⟩,(R u45 Z2335 45),Z3528,(R Z6004 u108 108)⟩,⟨Z1335,(R u113 Z2616 113),(R (R (R Z4006 u32 32) u72 72) u96 96),(R Z6480 u24 24)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u99 Z1848 99),Z2880,(R Z5376 u84 84)⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z7551 u64 64) u108 108),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,(R u109 Z2115 109),(R Z3263 u95 95),(R Z5665 u27 27)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7816 u64 64) u122 122),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R Z2459 u16 16) u64 64),Z3708,(R Z6144 u108 108)⟩,⟨(R Z1408 u95 95),(R Z2676 u84 84),(R (R Z4515 u32 32) u96 96),Z6556⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7111 u24 24) u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1936,(R Z2967 u60 60),(R (R Z5454 u32 32) u96 96)⟩,⟨⟨(R u76 Z599 76),Z7607,(R u76 Z599 76),(R u76 Z599 76)⟩,Z2189,Z3335,(R (R (R Z5737 u32 32) u63 63) u96 96)⟩,⟨Z1139,(R u113 (R Z2521 u97 97) 113),Z3769,Z6272⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),Z2763,Z4583,(R Z6664 u122 122)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z7208 u74 74) u108 108),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1973,Z3038,(R (R (R (R Z5537 u23 23) u32 32) u96 96) u112 112)⟩,⟨⟨Z905,(R (R Z7660 u24 24) u108 108),Z905,Z905⟩,(R u45 Z2303 45),Z3420,Z5757⟩,⟨(R Z1200 u95 95),(R u113 Z2555 113),Z3847,Z6408⟩,⟨Z1736,Z2815,(R (R (R (R Z4838 u27 27) u32 32) u72 72) u96 96),(R Z6805 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6822 u24 24) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1756,Z2820,(R (R (R Z4855 u32 32) u72 72) u96 96)⟩,⟨⟨(R u65 Z232 65),(R (R Z7271 u64 64) u74 74),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u103 (R u99 Z2009 99) 103),Z3047,(R (R (R Z5578 u23 23) u60 60) u112 112)⟩,⟨⟨Z928,(R (R Z7667 u24 24) u108 108),Z928,Z928⟩,(R u109 Z2316 109),Z3488,(R Z5847 u60 60)⟩,⟨(R u93 Z1281 93),(R u49 Z2579 49),Z3854,Z6432⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6991 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1830,Z2852,(R Z5345 u84 84)⟩,⟨⟨Z354,Z7514,Z354,Z354⟩,Z2049,Z3198,(R Z5635 u60 60)⟩,⟨⟨Z992,(R (R Z7753 u64 64) u108 108),Z992,Z992⟩,(R u109 Z2363 109),Z3613,Z6024⟩,⟨(R (R Z1357 u74 74) u122 122),(R Z2650 u60 60),(R (R (R Z4270 u32 32) u84 84) u96 96),Z6504⟩⟩,⟨⟨⟨(R Z87 u74 74),Z7066,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1857,Z2885,(R Z5383 u84 84)⟩,⟨⟨(R Z483 u12 12),(R Z7567 u24 24),(R Z483 u12 12),(R Z483 u12 12)⟩,Z2136,(R Z3312 u96 96),(R (R Z5715 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z7844,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,(R u49 Z2493 49),Z3733,(R (R Z6188 u24 24) u74 74)⟩,⟨(R u76 Z1442 76),(R u49 Z2682 49),(R (R (R Z4534 u32 32) u96 96) u112 112),Z6612⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z7127 u64 64),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,Z1947,(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R (R Z5461 u32 32) u60 60) u96 96)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z7622 u64 64),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,(R u99 Z2233 99),Z3357,(R (R (R Z5742 u32 32) u63 63) u96 96)⟩,⟨Z1146,(R u49 Z2526 49),Z3799,(R Z6356 u24 24)⟩,⟨(R u93 Z1535 93),Z2772,Z4687,Z6684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6847 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1762 u97 97),(R u103 Z2827 103),(R Z4859 u72 72)⟩,⟨⟨(R u78 Z281 78),(R Z7319 u64 64),(R u78 Z281 78),(R u78 Z281 78)⟩,(R u103 (R u99 Z2020 99) 103),Z3087,(R (R Z5599 u32 32) u96 96)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z7686 u24 24) u64 64) u122 122),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u109 Z2322 109),Z3496,(R Z5964 u74 74)⟩,⟨(R u93 Z1293 93),(R u113 Z2602 113),Z3866,(R Z6448 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7041 u24 24) u74 74),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1834,Z2873,(R (R (R Z5366 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z7539 u108 108),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u103 Z2059 103),Z3208,(R (R (R Z5654 u27 27) u32 32) u96 96)⟩,⟨⟨Z999,(R (R Z7767 u64 64) u122 122),Z999,Z999⟩,(R u45 (R u15 Z2386 15) 45),Z3635,Z6072⟩,⟨Z1390,(R Z2654 u60 60),(R (R (R Z4378 u23 23) u32 32) u96 96),Z6520⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7097,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u45 Z1880 45),Z2893,(R (R Z5405 u60 60) u84 84)⟩,⟨⟨(R u76 Z541 76),(R (R Z7577 u24 24) u64 64),(R u76 Z541 76),(R u76 Z541 76)⟩,Z2156,(R (R Z3316 u96 96) u112 112),(R (R Z5721 u32 32) u96 96)⟩,⟨Z1127,(R u49 Z2505 49),Z3759,(R (R Z6208 u74 74) u108 108)⟩,⟨(R (R Z1461 u84 84) u96 96),Z2748,(R (R (R Z4542 u32 32) u60 60) u96 96),(R Z6628 u64 64)⟩⟩,⟨⟨⟨Z151,Z7148,Z151,Z151⟩,Z1962,Z3029,(R Z5478 u60 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7635 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2243,Z3386,(R (R (R Z5747 u32 32) u60 60) u96 96)⟩,⟨Z1181,(R u49 Z2530 49),Z3814,(R Z6376 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z2777,(R Z4730 u63 63),(R Z6700 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6876,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u103 (R u99 Z1798 99) 103),Z2831,(R (R Z4873 u60 60) u72 72)⟩,⟨⟨(R u78 Z293 78),Z7390,(R u78 Z293 78),(R u78 Z293 78)⟩,Z2030,(R Z3103 u108 108),(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R Z960 u27 27),(R (R Z7717 u64 64) u108 108),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u45 Z2330 45),Z3503,Z5988⟩,⟨Z1322,(R u113 (R u99 Z2613 99) 113),Z3877,(R (R Z6468 u24 24) u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7051 u74 74),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1838,Z2877,(R (R (R (R Z5372 u32 32) u63 63) u84 84) u96 96)⟩,⟨⟨(R u65 Z446 65),(R Z7543 u122 122),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2083,(R Z3259 u95 95),(R (R (R (R Z5660 u27 27) u32 32) u60 60) u96 96)⟩,⟨⟨Z1009,(R (R Z7800 u108 108) u122 122),Z1009,Z1009⟩,(R Z2456 u64 64),Z3672,Z6120⟩,⟨Z1401,Z2668,Z4442,(R Z6544 u108 108)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7103,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u109 (R u103 Z1911 103) 109),(R u113 Z2939 113),Z5439⟩,⟨⟨(R Z564 u79 79),(R Z7596 u64 64),(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R (R Z2185 u74 74) u108 108) u122 122),Z3324,(R (R Z5734 u32 32) u96 96)⟩,⟨Z1135,(R u113 Z2510 113),Z3764,(R (R Z6232 u64 64) u74 74)⟩,⟨(R u93 Z1493 93),Z2756,(R (R (R Z4550 u32 32) u63 63) u96 96),(R (R Z6644 u108 108) u122 122)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z7165,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1969,Z3034,(R (R (R Z5533 u23 23) u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7644 u24 24),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z2266 u12 12) u60 60),Z3413,(R (R (R (R Z5751 u32 32) u60 60) u63 63) u96 96)⟩,⟨(R Z1196 u95 95),(R u113 Z2551 113),Z3829,Z6396⟩,⟨Z1733,Z2785,(R (R Z4790 u72 72) u84 84),(R Z6736 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6951,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u103 (R u99 Z1810 99) 103),Z2840,(R Z5320 u84 84)⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R Z7501 u24 24),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z2044,(R u109 (R u93 Z3151 93) 109),Z5618⟩,⟨⟨(R Z985 u84 84),(R Z7729 u64 64),(R Z985 u84 84),(R Z985 u84 84)⟩,(R u45 Z2337 45),Z3581,Z6008⟩,⟨Z1344,(R u113 (R u99 Z2617 99) 113),(R (R (R Z4007 u32 32) u72 72) u96 96),(R (R Z6484 u24 24) u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7060,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u99 Z1850 99),Z2881,(R Z5378 u84 84)⟩,⟨⟨Z469,Z7559,Z469,Z469⟩,(R u109 Z2116 109),Z3291,(R Z5666 u27 27)⟩,⟨⟨(R u93 Z1083 93),(R Z7817 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2460 u16 16) u64 64),Z3716,Z6148⟩,⟨(R Z1412 u95 95),(R Z2677 u84 84),(R (R Z4518 u32 32) u96 96),(R Z6560 u122 122)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7112 u24 24),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1937,(R Z2969 u60 60),(R (R Z5455 u32 32) u96 96)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z7608,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,Z2199,Z3341,(R (R (R Z5738 u32 32) u96 96) u112 112)⟩,⟨Z1140,Z2522,Z3793,Z6276⟩,⟨(R u93 Z1531 93),Z2764,(R Z4611 u60 60),Z6668⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z7219 u74 74),(R Z167 u12 12),(R Z167 u12 12)⟩,Z1974,Z3042,(R (R (R Z5538 u23 23) u32 32) u96 96)⟩,⟨⟨Z906,(R Z7661 u24 24),Z906,Z906⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3422,Z5798⟩,⟨Z1231,(R u113 Z2558 113),Z3848,Z6412⟩,⟨Z1737,(R u103 Z2816 103),(R (R (R Z4849 u32 32) u72 72) u96 96),(R Z6806 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6823 u24 24),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1759 u97 97),(R u103 Z2821 103),(R (R (R (R Z4856 u32 32) u60 60) u72 72) u96 96)⟩,⟨⟨(R Z244 u77 77),(R Z7285 u74 74),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u103 (R u99 Z2010 99) 103),Z3049,(R (R Z5581 u23 23) u60 60)⟩,⟨⟨(R Z930 u84 84),(R (R Z7671 u24 24) u108 108),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u109 Z2318 109),Z3489,Z5848⟩,⟨(R u93 Z1286 93),(R u49 Z2586 49),Z3855,Z6436⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7029,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1831,(R (R Z2866 u24 24) u64 64),(R (R Z5353 u27 27) u84 84)⟩,⟨⟨Z357,(R Z7521 u64 64),Z357,Z357⟩,Z2050,(R Z3205 u122 122),Z5636⟩,⟨⟨Z993,(R Z7758 u64 64),Z993,Z993⟩,(R u109 (R u78 Z2364 78) 109),Z3620,(R Z6028 u64 64)⟩,⟨(R (R Z1358 u74 74) u122 122),Z2651,(R Z4274 u84 84),(R Z6508 u108 108)⟩⟩,⟨⟨⟨Z88,Z7087,Z88,Z88⟩,Z1860,Z2886,(R Z5397 u84 84)⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z7570 u24 24),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,Z2150,(R (R Z3313 u96 96) u112 112),(R (R (R Z5716 u32 32) u63 63) u96 96)⟩,⟨⟨(R (R Z1121 u24 24) u30 30),(R Z7846 u122 122),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u49 Z2494 49),Z3735,(R Z6192 u74 74)⟩,⟨Z1443,Z2731,(R (R (R Z4535 u32 32) u96 96) u112 112),Z6616⟩⟩,⟨⟨⟨Z141,Z7129,Z141,Z141⟩,Z1948,(R (R Z3023 u27 27) u60 60),(R (R Z5462 u32 32) u96 96)⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),Z7625,(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,Z2234,Z3359,(R (R (R (R Z5744 u32 32) u60 60) u96 96) u112 112)⟩,⟨Z1175,(R u49 Z2527 49),Z3800,Z6360⟩,⟨(R u93 (R u78 Z1536 78) 93),Z2773,Z4715,(R Z6688 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6862 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1763 u97 97),Z2828,(R Z4864 u72 72)⟩,⟨⟨(R u78 Z282 78),Z7324,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u103 (R u99 Z2021 99) 103),Z3096,(R (R Z5601 u32 32) u96 96)⟩,⟨⟨Z934,(R Z7696 u64 64),Z934,Z934⟩,(R u109 Z2323 109),Z3498,Z5976⟩,⟨Z1304,(R u113 Z2603 113),Z3868,(R Z6452 u24 24)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7045 u74 74),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1835,Z2874,(R (R (R Z5369 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z7540,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u103 Z2062 103),(R Z3209 u122 122),(R (R (R Z5656 u27 27) u32 32) u96 96)⟩,⟨⟨Z1003,(R Z7797 u108 108),Z1003,Z1003⟩,(R u109 (R u103 Z2419 103) 109),Z3637,(R Z6076 u108 108)⟩,⟨Z1394,Z2659,(R (R (R Z4379 u23 23) u32 32) u96 96),(R Z6524 u122 122)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7099,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u109 (R u103 Z1899 103) 109),(R u49 Z2895 49),(R (R (R Z5420 u23 23) u32 32) u96 96)⟩,⟨⟨(R u76 Z542 76),Z7580,(R u76 Z542 76),(R u76 Z542 76)⟩,Z2159,Z3319,(R (R (R Z5722 u32 32) u60 60) u96 96)⟩,⟨Z1132,(R u113 Z2506 113),Z3761,(R Z6212 u74 74)⟩,⟨(R u93 Z1485 93),Z2749,(R (R (R Z4543 u32 32) u60 60) u96 96),(R Z6632 u108 108)⟩⟩,⟨⟨⟨Z153,(R Z7154 u108 108),Z153,Z153⟩,Z1963,Z3030,(R (R (R Z5510 u23 23) u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7636 u24 24) u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2244,Z3395,(R (R Z5748 u32 32) u96 96)⟩,⟨Z1184,(R u49 Z2531 49),Z3816,Z6380⟩,⟨Z1712,Z2778,(R Z4731 u63 63),(R (R Z6708 u64 64) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6877 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u99 Z1800 99),(R u103 Z2832 103),(R Z4887 u72 72)⟩,⟨⟨(R Z296 u72 72),(R Z7489 u24 24),(R Z296 u72 72),(R Z296 u72 72)⟩,Z2041,(R u109 (R u93 Z3141 93) 109),(R (R (R Z5607 u32 32) u63 63) u96 96)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z7722 u64 64),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R u45 Z2331 45),Z3505,Z5992⟩,⟨Z1323,(R u113 Z2614 113),Z3878,(R Z6472 u24 24)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u99 Z1845 99),Z2878,(R Z5373 u84 84)⟩,⟨⟨(R u65 Z447 65),Z7544,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u45 Z2084 45),(R Z3260 u95 95),(R (R (R Z5661 u27 27) u32 32) u96 96)⟩,⟨⟨(R u93 Z1070 93),(R Z7807 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2457 u16 16),Z3675,Z6132⟩,⟨Z1406,Z2671,(R (R (R Z4470 u27 27) u32 32) u96 96),Z6548⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7108 u24 24),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u109 (R u103 Z1912 103) 109),(R Z2942 u122 122),Z5441⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z7605 u108 108),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R (R Z2187 u74 74) u122 122),Z3326,(R (R (R Z5735 u32 32) u60 60) u96 96)⟩,⟨Z1136,(R u113 Z2514 113),Z3765,(R Z6248 u24 24)⟩,⟨(R u93 Z1495 93),Z2757,(R (R (R Z4551 u32 32) u63 63) u96 96),(R (R Z6652 u64 64) u108 108)⟩⟩,⟨⟨⟨Z164,Z7168,Z164,Z164⟩,Z1971,Z3035,(R (R (R Z5535 u23 23) u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7645 u24 24) u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2297 45),Z3417,(R (R (R Z5752 u32 32) u63 63) u96 96)⟩,⟨(R Z1198 u95 95),(R u113 Z2552 113),Z3830,(R Z6400 u64 64)⟩,⟨Z1734,Z2787,(R (R (R Z4802 u32 32) u72 72) u96 96),(R Z6794 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6958 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u99 (R Z1815 u97 97) 99),Z2841,(R (R Z5330 u23 23) u84 84)⟩,⟨⟨(R u103 Z342 103),(R Z7504 u24 24),(R u103 Z342 103),(R u103 Z342 103)⟩,Z2045,Z3158,Z5621⟩,⟨⟨(R Z986 u84 84),(R (R Z7731 u64 64) u122 122),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 Z2360 109),Z3582,Z6012⟩,⟨(R Z1354 u74 74),Z2628,(R (R Z4038 u60 60) u72 72),(R Z6488 u24 24)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7061 u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u99 Z1851 99),Z2882,(R (R Z5379 u60 60) u84 84)⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z7560 u64 64),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u109 Z2121 109),Z3292,(R (R Z5710 u32 32) u96 96)⟩,⟨⟨Z1091,(R Z7825 u108 108),Z1091,Z1091⟩,(R (R Z2461 u16 16) u64 64),Z3725,Z6152⟩,⟨Z1413,(R Z2678 u84 84),(R (R Z4519 u32 32) u96 96),(R Z6568 u64 64)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z7113 u24 24),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,Z1943,(R Z2970 u60 60),(R (R Z5457 u32 32) u96 96)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z7609 u122 122),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,(R Z2210 u35 35),Z3351,(R (R Z5739 u32 32) u96 96)⟩,⟨Z1142,(R u49 Z2523 49),Z3794,Z6280⟩,⟨(R u93 (R u78 Z1532 78) 93),Z2768,Z4615,(R Z6672 u64 64)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z7230 u24 24) u74 74),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1976,Z3043,(R (R (R (R Z5539 u23 23) u32 32) u60 60) u96 96)⟩,⟨⟨Z907,(R Z7663 u24 24),Z907,Z907⟩,(R u109 Z2313 109),Z3427,Z5800⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z2575,Z3849,Z6420⟩,⟨Z1749,Z2817,(R (R (R Z4850 u32 32) u72 72) u96 96),(R Z6817 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16292 ok16292)
