import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s34234 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309923) (lf 8560262136579375169606) (lf 286725)) (node (lf 253979) (lf 7896161305839299887120) (lf 253979) (lf 253979)) (node (lf 44535120453641) (lf 828747553519894548) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 7674737322161552801800) (lf 15906676933) (lf 15906676933))) (node (node (lf 1677860873) (lf 954842291477438480) (lf 1677860873) (lf 1677860873)) (node (lf 7046832165) (lf 783712101901647900) (lf 7046832165) (lf 7046832165)) (node (lf 6510223437) (lf 16846323828) (lf 6510223437) (lf 6510223437)) (node (lf 140753462198504) (lf 135249863294996) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 96216999387271) (lf 954849988058570782) (lf 96216999387271) (lf 96216999387271)) (node (lf 401425) (lf 7896125292435443646508) (lf 401425) (lf 401425)) (node (lf 12617969311018801217558) (lf 1130517868027969592) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056427) (lf 118760544075846) (lf 2056427) (lf 2056427))) (node (node (lf 117110136348821) (lf 1008918477656555596) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 1062934733338279944) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 76974940848136) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 1153035864956862502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 7526983234382605828120) (lf 1302559) (lf 1302559)) (node (lf 99135754491495030974873608) (lf 738675561106538518) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257831) (lf 108861046964236) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 878297595049787416) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 8265060165114212745244) (lf 11745452171) (lf 11745452171)) (node (lf 7718232147) (lf 1062939682415673380) (lf 7718232147) (lf 7718232147)) (node (lf 7852679221) (lf 17181098006) (lf 7852679221) (lf 7852679221))) (node (node (lf 44533509398537) (lf 107213927022636) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987297813) (lf 8265060175009817395246) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 1130531062973005892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 134155988795496) (lf 3318163) (lf 3318163))) (node (node (lf 87421443301523) (lf 6641512492847125954576) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564831) (lf 747682759690207244) (lf 1564831) (lf 1564831)) (node (lf 123709890961617) (lf 8559955857719852957704) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342661) (lf 1044942872669356080) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 8264925054926368129048) (lf 1368227) (lf 1368227)) (node (lf 12249124497688531386436) (lf 1130537656955863062) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098436) (lf 878288799225069596) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062952877763674276) (lf 8264925058224903012382) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 1130522264866586662) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 17181212708) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 1008901980485435427) (lf 5570207763) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 1008918473160097864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438467608) (lf 1071965573368102982) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3490065) (lf 1153012775078117412) (lf 3490065) (lf 3490065))) (node (node (lf 7895918115861830975622) (lf 6420178585559972954128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 140747891376140) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 17180983304) (lf 843843) (lf 843843)) (node (lf 3457359) (lf 1062977062656868400) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543626759) (lf 734173610343907344) (lf 1543626759) (lf 1543626759)) (node (lf 10847144907794593103878) (lf 6346391615862070296604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 13288824902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909415) (lf 972855590743572494) (lf 909415) (lf 909415))) (node (node (lf 112711552966797) (lf 963859940924637212) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 6641611587432091074604) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406084) (lf 138002668585008) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248985305) (lf 107764488110136) (lf 17248985305) (lf 17248985305))) (node (node (lf 46732801187861) (lf 1008905279020490804) (lf 46732801187861) (lf 46732801187861)) (node (lf 466997) (lf 738675560167014408) (lf 466997) (lf 466997)) (node (lf 1810635) (lf 1044953871208480856) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 8560262117887677497380) (lf 3440927) (lf 3440927))) (node (node (lf 84122774184073) (lf 7527055287578597376016) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 936833944174329870) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 936823494652854280) (lf 1990851) (lf 1990851)) (node (lf 3440987) (lf 8560262128882793775160) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3309929) (lf 1153040265822011472) (lf 286739)) (node (lf 1269899) (lf 6346382606463792283672) (lf 1269899) (lf 1269899)) (node (lf 48933703852101) (lf 1130512368053829652) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 7969930263337716285448) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760533807327459983364) (lf 963877532305375248) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825606665) (lf 8264925057125391384604) (lf 3825606665) (lf 3825606665)) (node (lf 6510223377) (lf 2097307) (lf 6510223377) (lf 6510223377)) (node (lf 140753327947984) (lf 7305793440084505690132) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 711647915559436422) (lf 963877533244899358) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1071957876786708536) (lf 122610110881991) (lf 122610110881991)) (node (lf 25636552814) (lf 135253218738246) (lf 25636552814) (lf 25636552814))) (node (node (lf 7822230220957885309074) (lf 963886874261880899) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466539) (lf 1130537656016338952) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 78074452492296) (lf 15101321431) (lf 15101321431)) (node (lf 3375425) (lf 1153049059096592422) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 105014031999119) (lf 6420241640352802766872) (lf 105014031999119) (lf 105014031999119)) (node (lf 876619) (lf 137998776008726) (lf 876619) (lf 876619)) (node (lf 16577781959) (lf 129751768203276) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 83567716098072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 6420241643651337650206) (lf 59926672416811) (lf 59926672416811)) (node (lf 16309199059) (lf 1107975678689460260) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 972859988790083606) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697059469) (lf 918841537910636588) (lf 114908697059469) (lf 114908697059469)) (node (lf 99517816152213) (lf 918833285130944564) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1130534361507938372) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 17181802604) (lf 3482023) (lf 3482023))) (node (node (lf 10671562903) (lf 7895891089861657165840) (lf 10671562903) (lf 10671562903)) (node (lf 2621496) (lf 828747552983023628) (lf 2621496) (lf 2621496)) (node (lf 9445746397716005191888) (lf 7969669054559328321544) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293511) (lf 1044943972181000240) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 3557138469) (lf 7896017195049270280216) (lf 3557138469) (lf 3557138469)) (node (lf 12249124497688531337228) (lf 16845668388) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693613) (lf 108861181181966) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293049483) (lf 783712101566103580) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 7896017198347805163550) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308436063486623764) (lf 1130533259983028262) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023639) (lf 127554489745446) (lf 2023639) (lf 2023639))) (node (node (lf 14161191059) (lf 98960878886964) (lf 14161191059) (lf 14161191059)) (node (lf 12416508055) (lf 7896161338824648720460) (lf 12416508055) (lf 12416508055)) (node (lf 15101272279) (lf 140750776483867) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 1044925280483147812) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 7822131135164449013776) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681115943860034904130) (lf 10403037198) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 548899) (lf 7305649318299359805448) (lf 548899) (lf 548899)) (node (lf 3375445) (lf 140753461166128) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134560903) (lf 878296495001272336) (lf 10134560903) (lf 10134560903)) (node (lf 3288653861) (lf 7526983236581629083676) (lf 3288653861) (lf 3288653861)) (node (lf 5436432399) (lf 16846028880) (lf 5436432399) (lf 5436432399)) (node (lf 131407344877742) (lf 82473304375316) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7527046286980775231620) (lf 1008892084880957468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 7895990184446622285868) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 129752774836272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443449529) (lf 135252279214136) (lf 16443449529) (lf 16443449529))) (node (node (lf 117108257235091) (lf 112163272884296) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 85221278351368) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 140751985139800) (lf 1827019) (lf 1827019)) (node (lf 3309861) (lf 1153049058962374692) (lf 3309861) (lf 3309861))) (node (node (lf 119309428007063) (lf 810727102596153360) (lf 119309428007063) (lf 119309428007063)) (node (lf 98531217821732469624815622) (lf 1130531059349127182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 7231952413996934955016) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 7969885260326791331908) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 1138821) (lf 1138821)) (node (lf 156132597514252) (lf 7526974227183351070744) (lf 156132597514252) (lf 156132597514252)) (node (lf 48933166948361) (lf 1044920335634071572) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 1153040260990173192) (lf 7047274535) (lf 7047274535))) (node (node (lf 684626317392527492) (lf 734172511369134104) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606016802824) (lf 7896017197248293535772) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 53331750363153) (lf 137999715532836) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 8560226080294565445652) (lf 7852679219) (lf 7852679219))) (node (node (lf 783713206178758790) (lf 783720904101576748) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 7896017207143898185774) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 891820483057057819) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105569) (lf 130855843250256) (lf 2105569) (lf 2105569))) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 140754333794312) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1152999579059339272) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 936849882931986480) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 7822194189957278826520) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15772246155) (lf 891795194289283094) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 828739301008605196) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 954852741401444376) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416781) (lf 7822194193255813709854) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309182611) (lf 828753601303609382) (lf 16309182611) (lf 16309182611)) (node (lf 16443547829) (lf 91270471270436) (lf 16443547829) (lf 16443547829))) (node (node (lf 936828446616682632) (lf 1008900880973791267) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025317) (lf 7822338320538517733428) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348809) (lf 936857584546742342) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 17181868148) (lf 3211529) (lf 3211529))) (node (node (lf 14429659287) (lf 6420169578360718196752) (lf 14429659287) (lf 14429659287)) (node (lf 565315) (lf 972862741059141644) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 101164197019656) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375437) (lf 972891874627551280) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 963853888912949272) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301381) (lf 1269808) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 129751902421006) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743109) (lf 878300893853155356) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189316623) (lf 963857187447832606) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470319301) (lf 1130537658029604902) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896665) (lf 13153894448) (lf 16577896665) (lf 16577896665))) (node (node (lf 15944596496403) (lf 918833285130903604) (lf 15944596496403) (lf 15944596496403)) (node (lf 16577257623) (lf 138001997414427) (lf 16577257623) (lf 16577257623)) (node (lf 123709622493337) (lf 1044949473161969744) (lf 123709622493337) (lf 123709622493337)) (node (lf 3375389) (lf 7969822192339821985828) (lf 3375389) (lf 3375389))) (node (node (lf 31337759285257) (lf 6641602564839673528336) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115943859833552900) (lf 1130494775464869902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 747672308155727880) (lf 1990885) (lf 1990885)) (node (lf 3359063) (lf 7969876246530466807864) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208351879) (lf 810727101253836816) (lf 11208351879) (lf 11208351879)) (node (lf 3825606695) (lf 6420241642551826022428) (lf 3825606695) (lf 3825606695)) (node (lf 7449698319) (lf 15570526312) (lf 7449698319) (lf 7449698319)) (node (lf 17248936169) (lf 91269397528596) (lf 17248936169) (lf 17248936169))) (node (node (lf 2080514063) (lf 878296495940796446) (lf 2080514063) (lf 2080514063)) (node (lf 8781505959233624260750) (lf 7822230229749414133804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 138005084799024) (lf 65426915254343) (lf 65426915254343)) (node (lf 15638143161) (lf 118760409858116) (lf 15638143161) (lf 15638143161))) (node (node (lf 86321931657349) (lf 117653516124227) (lf 86321931657349) (lf 86321931657349)) (node (lf 417835) (lf 882790748243132424) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1071984265065775208) (lf 2056403) (lf 2056403)) (node (lf 3391789) (lf 140748628820006) (lf 3391789) (lf 3391789))) (node (node (lf 828746454143238280) (lf 8264952072126085890064) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1035945575395639430) (lf 1130538755930636302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549)) (node (lf 3473761) (lf 8560226106682844512324) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 990878240020267148) (lf 6346391613663047041048) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874249) (lf 1098963531162615828) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1153055654153191432) (lf 6912794663) (lf 6912794663))) (node (node (lf 83572548509828) (lf 734173610880778264) (lf 83572548509828) (lf 83572548509828)) (node (lf 90068884478223274941366282) (lf 963856087936204828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206673) (lf 891802896575283236) (lf 15101206673) (lf 15101206673)) (node (lf 16577880275) (lf 118757322850326) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 810742501865848876) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 963865983540854830) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976533143) (lf 1130517868833275972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 135254426697816) (lf 3219847) (lf 3219847))) (node (node (lf 47830836371475) (lf 5756068777307456864272) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685058205) (lf 10403020812) (lf 12685058205) (lf 12685058205)) (node (lf 193520556769360) (lf 7231790284410349322248) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195205) (lf 140749836845104) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 783709902878392344) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 1044920335768289302) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1153029266142167052) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888517) (lf 1008889885857701912) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532859376786292748) (lf 783713201413275678) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 46734814781461) (lf 891803996086911014) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 114360215797796) (lf 2023543) (lf 2023543))) (node (node (lf 114358941221000) (lf 810743593928343587) (lf 114358941221000) (lf 114358941221000)) (node (lf 6936804533563976614036) (lf 8265096207105371308084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 1044943975603830854) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7969741127546529169444) (lf 3244301) (lf 3244301))) (node (node (lf 10671546503) (lf 7822122127965194256400) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 1130533258238197772) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 118756383326216) (lf 827459) (lf 827459)) (node (lf 3490125) (lf 1062968266563715120) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1006706695) (lf 684626310546522128) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682161262724) (lf 8265060162915189489688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 13153894427) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7969741115451901263886) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 918820090991370268) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 8265060166213724373022) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307415701) (lf 138001863180336) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798361) (lf 15570108464) (lf 16577798361) (lf 16577798361))) (node (node (lf 46731190542357) (lf 963869287243235380) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675349635222) (lf 1130481580922486792) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 680011) (lf 1130534362313244752) (lf 680011) (lf 680011)) (node (lf 3490077) (lf 7969876235535350530084) (lf 3490077) (lf 3490077))) (node (node (lf 10330428896601853558792) (lf 7895981161854204739600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 954875284410613892) (lf 1130504671069667342) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990887) (lf 8560036922513145774088) (lf 1990887) (lf 1990887)) (node (lf 3277145) (lf 8560181064089500958776) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 107212047974416) (lf 13356032135) (lf 13356032135)) (node (lf 7046897703) (lf 7822194192156302082076) (lf 7046897703) (lf 7046897703)) (node (lf 1504262754050588686) (lf 16846258284) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 15906709713) (lf 108861583835156) (lf 15906709713) (lf 15906709713))) (node (node (lf 3154370575) (lf 86866250981406) (lf 3154370575) (lf 3154370575)) (node (lf 401455) (lf 954857684640268332) (lf 401455) (lf 401455)) (node (lf 47834326425623) (lf 1130511270958104632) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019664322756792) (lf 134153572876356) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 117108257235077) (lf 123158389325896) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 936833943771676680) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 140754334580840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457327) (lf 8560172046994641551398) (lf 3457327) (lf 3457327))) (node (node (lf 972878684850667656) (lf 1008885487811231760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729259987013) (lf 1130493676355878932) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 7969876220142187741192) (lf 16443580645) (lf 16443580645)) (node (lf 3162467) (lf 1153049061109858372) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 1153040265150922822) (lf 548869)) (node (lf 1286299) (lf 8265096187314162008080) (lf 1286299) (lf 1286299)) (node (lf 57730333745223) (lf 1130504671472320532) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 7969885227341442498568) (lf 15906676901) (lf 15906676901))) (node (node (lf 40133852274697) (lf 954870333050617872) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825508361) (lf 7527055294175667142684) (lf 3825508361) (lf 3825508361)) (node (lf 5436448785) (lf 16510050422) (lf 5436448785) (lf 5436448785)) (node (lf 130857723298000) (lf 17181081620) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 96217938927759) (lf 954849988058832926) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 1130522266074546232) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3113076) (lf 127556637229126) (lf 3113076) (lf 3113076))) (node (node (lf 117110136283269) (lf 1008918473160097859) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 1130533257969762312) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 6789032397843495747592) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 8560262118987189125158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 1288046537603203086) (lf 7822131139562495524888) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 99135754527523827993837576) (lf 747682760361295894) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577847527) (lf 114358605185036) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 810737553325326360) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 7896161312436369653788) (lf 15772016811) (lf 15772016811)) (node (lf 5839151123) (lf 1130533259848810532) (lf 5839151123) (lf 5839151123)) (node (lf 7852564533) (lf 6125057705276382412822) (lf 7852564533) (lf 7852564533))) (node (node (lf 10035389090457605750792) (lf 918828887084204067) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11363446580124630417428) (lf 7896161322331974303790) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076770979996205891734) (lf 1062957274601717828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 135255500439656) (lf 3326211) (lf 3326211))) (node (node (lf 10268893331) (lf 684626313029550096) (lf 10268893331) (lf 10268893331)) (node (lf 12819226783) (lf 1130494775330652172) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 82472499068936) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162439) (lf 140750642249776) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 810731500642664472) (lf 1400995) (lf 1400995)) (node (lf 12248998395249496195084) (lf 1130538756467507222) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315742797) (lf 9529851918) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321394720907) (lf 774708756574732316) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 810734799177547806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 1044926383417786406) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023667) (lf 11140464678) (lf 2023667) (lf 2023667))) (node (node (lf 5570224147) (lf 1008901984982138926) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 963886874261880904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 1130534361642156102) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195157) (lf 828752495148138532) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 6641539514444890226704) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 698139315632504846) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 6125057697579801018376) (lf 942187) (lf 942187)) (node (lf 3277139) (lf 1071984262045827120) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617368583) (lf 711647910458277904) (lf 2617368583) (lf 2617368583)) (node (lf 11745419399) (lf 6420178592157042720796) (lf 11745419399) (lf 11745419399)) (node (lf 8707854107422429315212) (lf 16845946950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909359) (lf 140747018207246) (lf 909359) (lf 909359))) (node (node (lf 7526974222789667537028) (lf 963856087936163868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 783720897994670124) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117540287063797563540) (lf 138003205521456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985273) (lf 108863999754296) (lf 17248985273) (lf 17248985273))) (node (node (lf 83418980840614172431630340) (lf 1008913530995081268) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 1130493675550572552) (lf 3825639449) (lf 3825639449)) (node (lf 2056413) (lf 1130531064315183192) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 8781623046772594769956) (lf 3473695) (lf 3473695))) (node (node (lf 119307280507029) (lf 7822203192758487072784) (lf 119307280507029) (lf 119307280507029)) (node (lf 5839069255) (lf 1130517865209397262) (lf 5839069255) (lf 5839069255)) (node (lf 1990819) (lf 972852292208689160) (lf 1990819) (lf 1990819)) (node (lf 3473755) (lf 8707908139066776682552) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3178861) (lf 1153049061915164752) (lf 548883)) (node (lf 1286173) (lf 6420169582758764707864) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 936833944576983060) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 8560226073697495678984) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432583) (lf 1008885487810928656) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046897713) (lf 810733699665920028) (lf 7046897713) (lf 7046897713)) (node (lf 53331750395977) (lf 2097403) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 7674728321559367811092) (lf 1990771) (lf 1990771))) (node (node (lf 783705509597364358) (lf 1008893184392323102) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308936883) (lf 810743595270570030) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881943) (lf 1130534360702631992) (lf 122610110881943) (lf 122610110881943)) (node (lf 3129462) (lf 17181491270) (lf 3129462) (lf 3129462))) (node (node (lf 7822230218758660702340) (lf 963886881576763476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466523) (lf 1130538755527983112) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 7231763262812585050120) (lf 15101321375) (lf 15101321375)) (node (lf 3408193) (lf 1153052357631524902) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 6641602569237720039448) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614411) (lf 828747553654112278) (lf 614411) (lf 614411)) (node (lf 16577781927) (lf 135249326424076) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 107212584845336) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 6641602572536254922782) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 140748495478820) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 1107967979624464406) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697059465) (lf 954857684640227372) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 954862082686779444) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348821) (lf 1130537660042870852) (lf 53332287348821) (lf 53332287348821)) (node (lf 3514795) (lf 135255903092846) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 8264825971336519286800) (lf 118208171548823) (lf 118208171548823)) (node (lf 2621488) (lf 882790748511567884) (lf 2621488) (lf 2621488)) (node (lf 1013431976714764496) (lf 90169080578056) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3342663) (lf 1062958370958917680) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 8264952076524132401176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912724082885) (lf 11141341222) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 114358739402766) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093899) (lf 878297595318222876) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 8264952079822667284510) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 1071947981182058534) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880279) (lf 135251071254566) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 107214463893556) (lf 14161207443) (lf 14161207443)) (node (lf 16577405095) (lf 8265096220299510841420) (lf 16577405095) (lf 16577405095)) (node (lf 123709622509721) (lf 140754334302278) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277079) (lf 1062939679261065252) (lf 3277079) (lf 3277079))) (node (node (lf 31337759301641) (lf 7895918111459421437968) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926090784102505085681668) (lf 16845488142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 7969732104954111623176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391829) (lf 140753998102576) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208302727) (lf 783705503086960656) (lf 11208302727) (lf 11208302727)) (node (lf 3825524773) (lf 7822131141761518780444) (lf 3825524773) (lf 3825524773)) (node (lf 7449747527) (lf 14496235547) (lf 7449747527) (lf 7449747527)) (node (lf 16040960233) (lf 6789077440436839301140) (lf 16040960233) (lf 16040960233))) (node (node (lf 7527046286980976582788) (lf 1008913529384468508) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 8264925065921484406828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834291348) (lf 138004547862576) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248887001) (lf 17181376568) (lf 17248887001) (lf 17248887001))) (node (node (lf 99516339626131) (lf 116559171977288) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515701) (lf 137997836484616) (lf 1515701) (lf 1515701)) (node (lf 2056415) (lf 140754334449752) (lf 2056415) (lf 2056415)) (node (lf 3326247) (lf 828753594659766310) (lf 3326247) (lf 3326247))) (node (node (lf 101715094446217) (lf 7527082309176361648144) (lf 101715094446217) (lf 101715094446217)) (node (lf 126458200121538) (lf 1130533258372415502) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 7305739390291907379208) (lf 7047258181) (lf 7047258181)) (node (lf 3375457) (lf 8560181070686570725444) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 103914386137229) (lf 7822122132363240767512) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 1130531059751780372) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 1153049057083326472) (lf 7986864231) (lf 7986864231))) (node (node (lf 79174032212100) (lf 702645109250031640) (lf 79174032212100) (lf 79174032212100)) (node (lf 10920940896786848186376) (lf 8264952078723155656732) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 15101206733) (lf 828752501791981604) (lf 15101206733) (lf 15101206733)) (node (lf 7986896979) (lf 101165136543766) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 783720897659125804) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 891820488761327684) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 135253889826896) (lf 3162371) (lf 3162371))) (node (node (lf 17044108140563) (lf 1008923970718318627) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056347) (lf 698136016963354636) (lf 2056347) (lf 2056347)) (node (lf 193520556769360) (lf 5534689829625983565832) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522881) (lf 972878680487821360) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 7895981166252251250712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1053954476615417994) (lf 891797948437413910) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1621353597059760200) (lf 972854491231944716) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957921293) (lf 954846689523949592) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 7895981169550786134046) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 1130504672680280102) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 11006246948) (lf 16443416757) (lf 16443416757))) (node (node (lf 936828446616682632) (lf 1008900885470511148) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 7896125296833490157620) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 1130517868967493702) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 17181884534) (lf 3326217) (lf 3326217))) (node (node (lf 10671546515) (lf 6641530507245635469328) (lf 10671546515) (lf 10671546515)) (node (lf 581699) (lf 1044920335097200652) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 107761266884616) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391821) (lf 1044949469739221040) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 107214061027363) (lf 13221798021) (lf 13221798021)) (node (lf 810742502000967812) (lf 1008889885857742872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 2056240) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 135249460641806) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787525) (lf 89620667236380) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 1008893184392626206) (lf 61026184060967) (lf 61026184060967)) (node (lf 117112149942421) (lf 101165472088112) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 13288128560) (lf 17249001705) (lf 17249001705))) (node (node (lf 29139004465171) (lf 918841538447507508) (lf 29139004465171) (lf 29139004465171)) (node (lf 855785096216887446) (lf 698134917183275016) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564368537) (lf 1130531063778312272) (lf 14564368537) (lf 14564368537)) (node (lf 3391773) (lf 8560118002699601379364) (lf 3391773) (lf 3391773))) (node (node (lf 48929945329673) (lf 774698305577123856) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377247941) (lf 85221681004558) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 6789149491433807593480) (lf 1876163) (lf 1876163)) (node (lf 3408215) (lf 8560172056890246201400) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355835527) (lf 810727102260609040) (lf 13355835527) (lf 13355835527)) (node (lf 3288653833) (lf 6641602571436743295004) (lf 3288653833) (lf 3288653833)) (node (lf 7449665551) (lf 16846225512) (lf 7449665551) (lf 7449665551)) (node (lf 16040927441) (lf 9932505108) (lf 16040927441) (lf 16040927441))) (node (node (lf 3154255887) (lf 810734797835231262) (lf 3154255887) (lf 3154255887)) (node (lf 3288719405) (lf 7896017206044386557996) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 17181138992) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153056760913527000) (lf 127556503011396) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 99516339658901) (lf 117660831105096) (lf 99516339658901) (lf 99516339658901)) (node (lf 352283) (lf 1130511267736879112) (lf 352283) (lf 352283)) (node (lf 1728667) (lf 1130534363923857512) (lf 1728667) (lf 1728667)) (node (lf 3457325) (lf 8560118003799113007142) (lf 3457325) (lf 3457325))) (node (node (lf 972861642219094152) (lf 918813493921644560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1035945575395639430) (lf 9932333076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 1153022668803866632) (lf 7852564517) (lf 7852564517)) (node (lf 3490145) (lf 1153035866970128452) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 990895282651873428) (lf 6420178589958019465240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57730333745161) (lf 1130537656821645332) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 78074720927756) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 711652308504789016) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 1008892084880998428) (lf 11745468587) (lf 11745468587)) (node (lf 123159329734800) (lf 1130512369127571492) (lf 123159329734800) (lf 123159329734800)) (node (lf 9224480056519836713138) (lf 127553416003606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398543) (lf 810742495423397932) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 1008901980485648430) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 972885282054144068) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260675) (lf 17181638744) (lf 3260675) (lf 3260675))) (node (node (lf 47830836371463) (lf 5829855753602429288464) (lf 47830836371463) (lf 47830836371463)) (node (lf 12684992669) (lf 16845471756) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 7305577260705321746440) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227973) (lf 891820483057057840) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 7527055291976643887128) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 1130531059885998102) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 8560262104693537964044) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932933) (lf 1008913529116033048) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068532859376786243596) (lf 7527055295275178770462) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 64327135158293) (lf 1130512369261789222) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896983) (lf 127554355527716) (lf 7986896983) (lf 7986896983))) (node (node (lf 1204243) (lf 107214061240366) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8265105214304626065460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972287513) (lf 1130531063107223622) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 8560036937906308562980) (lf 3293453) (lf 3293453))) (node (node (lf 118208171532423) (lf 7895909104260166680592) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630403) (lf 1071941932861472780) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 127552476479496) (lf 827427) (lf 827427)) (node (lf 3539277) (lf 1071975465952673840) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1543577607) (lf 684626312694005776) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 7896161310237346398232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 13154607172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 1153012773601722382) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049477) (lf 954852741669879836) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328842871013457958) (lf 7896161313535881281566) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 134705007206597) (lf 108862053597232) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577798329) (lf 15838576688) (lf 16577798329) (lf 16577798329))) (node (node (lf 46732801155093) (lf 963869282075697204) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287171734) (lf 1130484879457419272) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 190221015138330) (lf 1107999867945271376) (lf 190221015138330) (lf 190221015138330)) (node (lf 3522845) (lf 8560172045895129923620) (lf 3522845) (lf 3522845))) (node (node (lf 10330573028832560988180) (lf 8264916043329066860560) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1026932878448541828) (lf 882790748645785614) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 1153012773199069192) (lf 1892547) (lf 1892547)) (node (lf 3293529) (lf 1153030368606601272) (lf 3293529) (lf 3293529)))) (node (node (node (lf 7305658333200028598407) (lf 918813493921341456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046750217) (lf 7895981168451274506268) (lf 7046750217) (lf 7046750217)) (node (lf 1504262753647902734) (lf 15973179502) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 17248919761) (lf 118757188632596) (lf 17248919761) (lf 17248919761))) (node (node (lf 87420906365067) (lf 107212987498526) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 963864884029227052) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003799) (lf 891813891691561016) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153056760108089528) (lf 135253084520516) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 117110136316053) (lf 954875276826345539) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 1130522262853320712) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 1071986464089030764) (lf 15101305045) (lf 15101305045)) (node (lf 3162419) (lf 1153029267886997542) (lf 3162419) (lf 3162419))) (node (node (lf 972878684850651272) (lf 7822338300747308433424) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 40136939708425) (lf 747682760227078164) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477)) (node (lf 3195235) (lf 7969930297422576746566) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 548871) (lf 3178857) (lf 1153049061244076102) (lf 548871)) (node (lf 1302683) (lf 8265105194513416765456) (lf 1302683) (lf 1302683)) (node (lf 48933166964745) (lf 1130511268542185492) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845))) (node (node (lf 4899086345) (lf 963849490866135056) (lf 4899086345) (lf 4899086345)) (node (lf 7046897701) (lf 7822203199355556839452) (lf 7046897701) (lf 7046897701)) (node (lf 6510223433) (lf 16846340214) (lf 6510223433) (lf 6510223433)) (node (lf 140753462198480) (lf 6125057704176870785044) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96217938911371) (lf 954870333990141982) (lf 96217938911371) (lf 96217938911371)) (node (lf 11289920812058490978322) (lf 7896161321232462676012) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311441748167) (lf 1044936279022436408) (lf 119311441748167) (lf 119311441748167)) (node (lf 3113068) (lf 129755660517446) (lf 3113068) (lf 3113068))) (node (node (lf 6641530511650192507012) (lf 1008918479804039244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564827) (lf 1071941932593037320) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 8559919828922833928200) (lf 14832738461) (lf 14832738461)) (node (lf 3506491) (lf 8781623047872106397734) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3162487) (lf 1597579) (lf 1597579)) (node (lf 157232243359766) (lf 7895918115857467949080) (lf 157232243359766) (lf 157232243359766)) (node (lf 1663051) (lf 1130494776001740822) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 118756651761676) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 810731500307120152) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 8265096193911231774748) (lf 1417261) (lf 1417261)) (node (lf 102158438002440724053245970) (lf 1071946881670430756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852433461) (lf 8560027923010472411158) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035389090457605734408) (lf 918828892922937388) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973740197) (lf 8265096203806836424750) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 1130533261996294212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 17181769832) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 7526956208386795044880) (lf 118207768879251) (lf 118207768879251)) (node (lf 21475295280) (lf 85221546786828) (lf 21475295280) (lf 21475295280)) (node (lf 141302345474257) (lf 6051207670890045292552) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211591) (lf 936857579513495600) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 7527082313574408159256) (lf 1466531) (lf 1466531)) (node (lf 12249124497688531386380) (lf 11006148635) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742765) (lf 101164599672846) (lf 7315742765) (lf 7315742765))) (node (node (lf 95117487743115) (lf 878296495806578716) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 7527082316872943042590) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308436063486623812) (lf 1130531060959739942) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 101166210285606) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1008901980485607470) (lf 10134659219) (lf 10134659219)) (node (lf 12416606375) (lf 1008922871206674504) (lf 12416606375) (lf 12416606375)) (node (lf 14564384981) (lf 1098987171132375110) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 891802890870849572) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 711647910793822224) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 698140415144149006) (lf 55531042086981) (lf 55531042086981)) (node (lf 876611) (lf 738665108900970504) (lf 876611) (lf 876611)) (node (lf 3293523) (lf 140753058463792) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764917767) (lf 774708755769425936) (lf 4764917767) (lf 4764917767)) (node (lf 15503581351) (lf 6641539521041959993372) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898083468) (lf 13959299099) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 8781623034677966864398) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046280383705464964) (lf 963877533110681628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 7527055302971760164908) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 127553751547952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580633) (lf 118759604551736) (lf 16443580633) (lf 16443580633))) (node (node (lf 86321931657363) (lf 112155286896675) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 747682759421771784) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 1071975468972752984) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 1153040262869221412) (lf 3490079) (lf 3490079))) (node (node (lf 101715094462601) (lf 7895990169053459496976) (lf 101715094462601) (lf 101715094462601)) (node (lf 6912925767) (lf 1130522263255973902) (lf 6912925767) (lf 6912925767)) (node (lf 8929278100447367282850) (lf 1044909887320358920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490139) (lf 1153049060304551992) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195245) (lf 8707908156658962727000) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 6641530511643681980440) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 972862741596012564) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1153035862943596552) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432581) (lf 1008885487811190800) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046832137) (lf 7527082315773431414812) (lf 7046832137) (lf 7046832137)) (node (lf 44535388905489) (lf 747687708499165220) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913395) (lf 8560172037099036901396) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908618) (lf 1008893184392585246) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466515) (lf 7527082325669036064814) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 1130537659237564472) (lf 135804250415303) (lf 135804250415303)) (node (lf 3129454) (lf 118761215164496) (lf 3129454) (lf 3129454))) (node (node (lf 7822230220957683957892) (lf 1008922875703066708) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 140746615382024) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 7969633025762309292040) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 882806686598234160) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3309943) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 774702703623634968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15772262603) (lf 1130504671606538262) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 17181016076) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 918817891968114712) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 774706002158518302) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309215443) (lf 91269867372582) (lf 16309215443) (lf 16309215443)) (node (lf 134706483601589) (lf 7305739397988488773654) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114908697043081) (lf 963864884029186092) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447589) (lf 963869282075738164) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603593) (lf 1130538759554515012) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 17181818990) (lf 3547567) (lf 3547567))) (node (node (lf 10268893319) (lf 5829873768000938803216) (lf 10268893319) (lf 10268893319)) (node (lf 21475295280) (lf 891797947766325260) (lf 21475295280) (lf 21475295280)) (node (lf 1153045214564942040) (lf 91268592222216) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375433) (lf 1107994367903711280) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 918817891968155672) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 16845684774) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429720636300764741676) (lf 118756785979406) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835723) (lf 810737553593761820) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349415) (lf 918821190503039006) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307530437) (lf 1130534359494672422) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249001717) (lf 17181229094) (lf 17249001717) (lf 17249001717))) (node (node (lf 7748434236364146507923) (lf 918833285130780707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013854871) (lf 8265105227498765598796) (lf 12013854871) (lf 12013854871)) (node (lf 14564384921) (lf 972891879123910736) (lf 14564384921) (lf 14564384921)) (node (lf 3326231) (lf 140748494602276) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346057) (lf 8264852992934283558928) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681079912863791333380) (lf 738675560569667598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 8560027915313891016712) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 7305793459875714990136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355786375) (lf 783715955024183312) (lf 13355786375) (lf 13355786375)) (node (lf 2617548809) (lf 7895918118056491204636) (lf 2617548809) (lf 2617548809)) (node (lf 5436399631) (lf 14496784472) (lf 5436399631) (lf 5436399631)) (node (lf 17248936173) (lf 7969669061156398088212) (lf 17248936173) (lf 17248936173))) (node (node (lf 1171471) (lf 774708756708950046) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 810742495758942252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 130852286480432) (lf 1761367) (lf 1761367)) (node (lf 17248886969) (lf 108864805060676) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525670547) (lf 116553870278723) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515673) (lf 828747552714588168) (lf 1515673) (lf 1515673)) (node (lf 1826971) (lf 1062977065811017832) (lf 1826971) (lf 1826971)) (node (lf 3457321) (lf 972868784883105830) (lf 3457321) (lf 3457321))) (node (node (lf 119307280490633) (lf 7822230214356251344912) (lf 119307280490633) (lf 119307280490633)) (node (lf 117661100425350) (lf 1071941932995690510) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852630117) (lf 7969822176946659196936) (lf 7852630117) (lf 7852630117)) (node (lf 3408225) (lf 1153030369411907652) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 121506572181645) (lf 7895909108658213191704) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333810761) (lf 1071941933398343700) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 1153051256106614792) (lf 7449927751) (lf 7449927751))) (node (node (lf 83572078723204) (lf 878287699444989976) (lf 83572078723204) (lf 83572078723204)) (node (lf 1400875) (lf 918820090991411228) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 1130504672546062372) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986896947) (lf 107762206408726) (lf 7986896947) (lf 7986896947))) (node (node (lf 26939175854093) (lf 878297596391964716) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579221) (lf 918829986596061230) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164759) (lf 1130512371275055172) (lf 135804116164759) (lf 135804116164759)) (node (lf 3187075) (lf 17181573200) (lf 3187075) (lf 3187075))) (node (node (lf 17044108140551) (lf 1008923970718318659) (lf 17044108140551) (lf 17044108140551)) (node (lf 9224227824150015983770) (lf 1130481581190922252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 23623114840) (lf 81372987424776) (lf 23623114840) (lf 23623114840)) (node (lf 3547567) (lf 1044936275599491120) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 8264916047727113371672) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 936833944711200790) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 140746883989516) (lf 1908967) (lf 1908967))) (node (node (lf 42333143965709) (lf 963859940656201752) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068262641749675245580) (lf 8264916051025648255006) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1744981) (lf 882796796832153638) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 101166076067876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114358941237388) (lf 1008900880973979692) (lf 114358941237388) (lf 114358941237388)) (node (lf 103915996881045) (lf 8265060178308352278580) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106505241) (lf 972886381565771846) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 747687701318516772) (lf 3178765) (lf 3178765))) (node (node (lf 118208171532435) (lf 702640711539064848) (lf 118208171532435) (lf 118208171532435)) (node (lf 614467) (lf 1130531059214909452) (lf 614467) (lf 614467)) (node (lf 843877) (lf 108860778528776) (lf 843877) (lf 843877)) (node (lf 3440973) (lf 140751447654448) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7231862348606289805445) (lf 98966985793588) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682631049378) (lf 7822338305145354944536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724033677) (lf 12349300792) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 17181032462) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 85766739353628) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 7822338308443889827870) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237781) (lf 138001057775664) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249001689) (lf 13959299120) (lf 17249001689) (lf 17249001689))) (node (node (lf 46731190509587) (lf 954862087988478004) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974287270054) (lf 1130480481410842632) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272217) (lf 1062963871671484496) (lf 15101272217) (lf 15101272217)) (node (lf 3440925) (lf 8707691955289546227748) (lf 3440925) (lf 3440925))) (node (node (lf 48932092846101) (lf 7527046280379342618640) (lf 48932092846101) (lf 48932092846101)) (node (lf 117111747289221) (lf 137998239137806) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 7231871349203642138632) (lf 1876131) (lf 1876131)) (node (lf 3424599) (lf 1153029269094957112) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 878300893047848976) (lf 11208417415) (lf 11208417415)) (node (lf 7046832167) (lf 774704902646890524) (lf 7046832167) (lf 7046832167)) (node (lf 1504262754050588742) (lf 15838576667) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 17248936145) (lf 101165002326036) (lf 17248936145) (lf 17248936145))) (node (node (lf 2080497675) (lf 810737553727979550) (lf 2080497675) (lf 2080497675)) (node (lf 3288719405) (lf 8264952087519248678956) (lf 3288719405) (lf 3288719405)) (node (lf 65426915254295) (lf 17181925424) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153056760913526968) (lf 129755526299716) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117108525703317) (lf 123151745351715) (lf 117108525703317) (lf 117108525703317)) (node (lf 172626681348122) (lf 891797947497889800) (lf 172626681348122) (lf 172626681348122)) (node (lf 2056395) (lf 1130537662458789992) (lf 2056395) (lf 2056395)) (node (lf 3506477) (lf 1153022670817132582) (lf 3506477) (lf 3506477))) (node (node (lf 972878684850667668) (lf 954842291477479440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 44535120453701) (lf 10403086356) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 7305793433487435923464) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 8560262135479863541828) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 990895282651873420) (lf 6641539518842936737816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 99135754527527676485877828) (lf 10403102742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 774702703288090648) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 7822338307344378200092) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 972867689868099620) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 134150485868566) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 878300894926897196) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 7822338317239982850094) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 1130522266879852612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3285391) (lf 129757942218856) (lf 3285391) (lf 3285391))) (node (node (lf 10256524826167014998022) (lf 6346364587667236257808) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103915929829532) (lf 738675560435449868) (lf 103915929829532) (lf 103915929829532)) (node (lf 141302345490649) (lf 7674512142180183867400) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260741) (lf 936856480001851440) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 7822203197156533583896) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 1071941933532561430) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 8707836057283482812428) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 734173611149213724) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 7822203200455068467230) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 936839992360697894) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798679) (lf 129753378816036) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 918829992434565166) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 954875276826345544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287234073) (lf 1062958374113345606) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326221) (lf 8781397866791225835556) (lf 3326221) (lf 3326221))) (node (node (lf 14429708439) (lf 8264843985735028801552) (lf 14429708439) (lf 14429708439)) (node (lf 1663171) (lf 1130534357749841932) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 134149546344456) (lf 876647) (lf 876647)) (node (lf 3359055) (lf 1108004263508508720) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617319431) (lf 878285499884830736) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 16845930564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 828740400520232974) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 954848888547205148) (lf 112710479093893) (lf 112710479093893)) (node (lf 11142328842871013457934) (lf 8265096195010743402526) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 121510330671253) (lf 138001997414448) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577667257) (lf 16509747248) (lf 16577667257) (lf 16577667257))) (node (node (lf 29139004465157) (lf 1008905279020367907) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989973884518550) (lf 10402988040) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827037) (lf 140751448268880) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 1153029267752779812) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028832560988168) (lf 6641611572038928285712) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1026937276495052932) (lf 1130511268139532302) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 882780298319101960) (lf 1990891) (lf 1990891)) (node (lf 3359067) (lf 7969930289725995352120) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 918813493921603600) (lf 1122313) (lf 1122313)) (node (lf 3825606693) (lf 8264916049926136627228) (lf 3825606693) (lf 3825606693)) (node (lf 1712209) (lf 16846274670) (lf 1712209) (lf 1712209)) (node (lf 17248886993) (lf 127553281785876) (lf 17248886993) (lf 17248886993))) (node (node (lf 96216999387275) (lf 918821190502998046) (lf 96216999387275) (lf 96216999387275)) (node (lf 401453) (lf 1008900880974020652) (lf 401453) (lf 401453)) (node (lf 65426780905495) (lf 1130512370469748792) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153055660596461752) (lf 17181474884) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 99516339626117) (lf 963882476215304227) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 1044920334828765192) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1130534364192292972) (lf 15101305037) (lf 15101305037)) (node (lf 3277107) (lf 1153030367398641702) (lf 3277107) (lf 3277107))) (node (node (lf 1269787) (lf 7896125277042280857616) (lf 1269787) (lf 1269787)) (node (lf 48933703852103) (lf 1130494775867523092) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 8707745983091911983112) (lf 15638241445) (lf 15638241445)) (node (lf 3228003) (lf 8560226107782356140102) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 548875) (lf 3211625) (lf 8560262142076933308496) (lf 548875)) (node (lf 1269907) (lf 5829873772398985314328) (lf 1269907) (lf 1269907)) (node (lf 57729259986953) (lf 891797948303196180) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1153030365385375752) (lf 16443547813) (lf 16443547813))) (node (node (lf 4899151881) (lf 963849490866397200) (lf 4899151881) (lf 4899151881)) (node (lf 7046733833) (lf 7895990175650529263644) (lf 7046733833) (lf 7046733833)) (node (lf 5436416017) (lf 2097179) (lf 5436416017) (lf 5436416017)) (node (lf 140753462165712) (lf 7969822183543728963604) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 96217938911367) (lf 963857187447791646) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482931) (lf 8265096202707324796972) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 1130531062167699512) (lf 119311441748119) (lf 119311441748119)) (node (lf 25502318700) (lf 134153707094086) (lf 25502318700) (lf 25502318700))) (node (node (lf 7822122132367603810436) (lf 963886879429279828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056383) (lf 1130534357481406472) (lf 2056383) (lf 2056383)) (node (lf 1008927826794610844) (lf 1152998479547695112) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3350935) (lf 1153040263003439142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3211639) (lf 1335443) (lf 1335443)) (node (lf 157232243359758) (lf 8264852997332330070040) (lf 157232243359758) (lf 157232243359758)) (node (lf 630859) (lf 85222217875478) (lf 630859) (lf 630859)) (node (lf 16040911015) (lf 127552744914956) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 89620398800920) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 8265105201110486532124) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 1130537657895387172) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 891795194289455126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724190736521) (lf 918828887084392492) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 8265105211006091182126) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1071964473856475204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 135255768875116) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301511) (lf 7822104113566684741648) (lf 87421443301511) (lf 87421443301511)) (node (lf 21475295280) (lf 137998104920076) (lf 21475295280) (lf 21475295280)) (node (lf 141302345441489) (lf 6789077433839769534472) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260743) (lf 972886377069330480) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 7822230218754297856024) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 11007123492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 107761669537806) (lf 7315693645) (lf 7315693645))) (node (node (lf 112709673787531) (lf 783715955829489692) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 7822230222052832739358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544182333624451366932) (lf 1062940781927301158) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023655) (lf 114360350015526) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 98966985834548) (lf 12013707411) (lf 12013707411)) (node (lf 12819308711) (lf 1008923970718318664) (lf 12819308711) (lf 12819308711)) (node (lf 119311441764505) (lf 1130537660177088582) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162391) (lf 972867685371478052) (lf 3162391) (lf 3162391))) (node (node (lf 31337759301653) (lf 7526983229984559317008) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412128261) (lf 1130485979371716622) (lf 46734412128261) (lf 46734412128261)) (node (lf 942147) (lf 6789140484234552836104) (lf 942147) (lf 942147)) (node (lf 3342675) (lf 140753326932016) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597689991) (lf 774698305241579536) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 711654507863588892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747531) (lf 13959913552) (lf 7449747531) (lf 7449747531)) (node (lf 16040911023) (lf 1153040261392826382) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582794) (lf 1008895937198424092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 7822203208151649861676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9002984002601856041108) (lf 138004279394352) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443580601) (lf 127555697705016) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516071190675) (lf 112155286896707) (lf 99516071190675) (lf 99516071190675)) (node (lf 466969) (lf 1130494775062216712) (lf 466969) (lf 466969)) (node (lf 1827027) (lf 1130537661385048152) (lf 1827027) (lf 1827027)) (node (lf 3522847) (lf 8707908128071660404772) (lf 3522847) (lf 3522847))) (node (node (lf 119307280507017) (lf 8264925050528321617936) (lf 119307280507017) (lf 119307280507017)) (node (lf 5839052807) (lf 1044920335231418382) (lf 5839052807) (lf 5839052807)) (node (lf 7315726437) (lf 140746615554056) (lf 7315726437) (lf 7315726437)) (node (lf 3539291) (lf 7674737355146901635140) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1153049062452035672) (lf 1106053)) (node (lf 156132597514260) (lf 702645109585575960) (lf 156132597514260) (lf 156132597514260)) (node (lf 57730333745221) (lf 1130522263658627092) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 8560262102494514708488) (lf 7047274567) (lf 7047274567))) (node (node (lf 684626317392527492) (lf 1008913528579162128) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897673) (lf 7822230220953321111580) (lf 7046897673) (lf 7046897673)) (node (lf 53331750395921) (lf 90170355744804) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679251) (lf 7674737328758622568468) (lf 7852679251) (lf 7852679251))) (node (node (lf 783713206245908614) (lf 783720896249823267) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1990835) (lf 7822230230848925761582) (lf 1990835) (lf 1990835)) (node (lf 119311441649815) (lf 1130538758749208632) (lf 119311441649815) (lf 119311441649815)) (node (lf 25636552814) (lf 127557308317776) (lf 25636552814) (lf 25636552814))) (node (node (lf 7822230220957885309060) (lf 1008922871206674499) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1400987) (lf 140747891343368) (lf 1400987) (lf 1400987)) (node (lf 123160269340830) (lf 8559928836122088685576) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473729) (lf 891813885987192880) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3342711) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 7527046284777389129752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13758980235) (lf 1130511268676403222) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 6789140486433576091660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957888523) (lf 918841536568459288) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 7527046288075924013086) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 137999849750566) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 7969822184643240591382) (lf 16443547861) (lf 16443547861))) (node (node (lf 79724123619464) (lf 963877534184423468) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 1008905279020531764) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 140750642249755) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 135256305746036) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879239) (lf 6346382602065745772560) (lf 118207768879239) (lf 118207768879239)) (node (lf 1597507) (lf 936833944040112140) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942032) (lf 9127198728) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457353) (lf 140750776483888) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 954846689523990552) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 393243) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 127552879132686) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321394720901) (lf 810733699330375708) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060971) (lf 954849988058873886) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311307530389) (lf 1098969578946330662) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896681) (lf 12348489776) (lf 16577896681) (lf 16577896681))) (node (node (lf 1220629) (lf 918833290969448500) (lf 1220629) (lf 1220629)) (node (lf 12819161239) (lf 8265105231896812109908) (lf 12819161239) (lf 12819161239)) (node (lf 15101272277) (lf 1130522267685158992) (lf 15101272277) (lf 15101272277)) (node (lf 3424537) (lf 7305739405685070168100) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846103) (lf 6420241635954756255760) (lf 48932092846103) (lf 48932092846103)) (node (lf 97926681115941660810297348) (lf 747682759824424974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1153011673687425032) (lf 1925349) (lf 1925349)) (node (lf 3473749) (lf 7674728341350577111096) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10134610055) (lf 783705504496336912) (lf 10134610055) (lf 10134610055)) (node (lf 7046750245) (lf 8264852999531353325596) (lf 7046750245) (lf 7046750245)) (node (lf 7449747471) (lf 16846094424) (lf 7449747471) (lf 7449747471)) (node (lf 16040960209) (lf 90169885884436) (lf 16040960209) (lf 16040960209))) (node (node (lf 25840603766799) (lf 774706001822973982) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 7527082324569524437036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254355) (lf 138004682096688) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248755897) (lf 114362363281476) (lf 17248755897) (lf 17248755897))) (node (node (lf 117110136283283) (lf 116561319460936) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 1130504670667014152) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1130533264412213352) (lf 1728715) (lf 1728715)) (node (lf 3326251) (lf 1044926379994775590) (lf 3326251) (lf 3326251))) (node (node (lf 119309428007049) (lf 7896017190651223769104) (lf 119309428007049) (lf 119309428007049)) (node (lf 126457193447558) (lf 1130534357884059662) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693637) (lf 8560117987306438590472) (lf 7315693637) (lf 7315693637)) (node (lf 3440993) (lf 7969930296323065118788) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 846763051944411276) (lf 8264843990133075312664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852041) (lf 1130534358286712852) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 1153052355618258952) (lf 7986798663) (lf 7986798663))) (node (node (lf 83572548509830) (lf 711652306357305368) (lf 83572548509830) (lf 83572548509830)) (node (lf 3154485291) (lf 954848888547246108) (lf 3154485291) (lf 3154485291)) (node (lf 14027432081) (lf 882795697320525860) (lf 14027432081) (lf 14027432081)) (node (lf 16443662547) (lf 108861718052886) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 810742494416699427) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864371) (lf 954858784151896110) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804653068487) (lf 936856485035114564) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 127557845188696) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 1008923977362178134) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 698139315498287116) (lf 12685058221) (lf 12685058221)) (node (lf 23623114832) (lf 6789068426640514777096) (lf 23623114832) (lf 23623114832)) (node (lf 3178821) (lf 1062950674377408560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 6641611576436974796824) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 1130522263792844822) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908965) (lf 8707691942095406694412) (lf 1908965) (lf 1908965))) (node (node (lf 42334217707533) (lf 963853888912908312) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532859376786292772) (lf 6641611579735509680158) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 64327403610195) (lf 1130511269750145062) (lf 64327403610195) (lf 64327403610195)) (node (lf 1103514964915290292) (lf 108862657576996) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114358941237384) (lf 1008913530458210348) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322458773) (lf 7896161325630509187124) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 1130522267014070342) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 6789149506826970382372) (lf 3195149) (lf 3195149))) (node (node (lf 14429642899) (lf 7526974222785304559632) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 1062934733606715404) (lf 680003) (lf 680003)) (node (lf 942181) (lf 114358336749576) (lf 942181) (lf 942181)) (node (lf 3457357) (lf 1044953867785797680) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 13086818339) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 7896125281440327368728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306960629957) (lf 16845832248) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 7969732108252646506510) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 107212853280796) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049810471) (lf 7896125284738862252062) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771141) (lf 107762541953072) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001657) (lf 14496235568) (lf 17249001657) (lf 17249001657))) (node (node (lf 29139004497941) (lf 963869282075574307) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287270038) (lf 698136016694919176) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008925627905638552) (lf 1071971070926241872) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3473693) (lf 1153022670682914852) (lf 3473693) (lf 3473693))) (node (node (lf 48932092846089) (lf 7822194185559232315408) (lf 48932092846089) (lf 48932092846089)) (node (lf 1026937276964839618) (lf 828747553117241358) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925351) (lf 7969741112153366380552) (lf 1925351) (lf 1925351)) (node (lf 3211609) (lf 7674737348549831868472) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 79169669586960) (lf 13355901063) (lf 13355901063)) (node (lf 3825524745) (lf 7527046286976412385308) (lf 3825524745) (lf 3825524745)) (node (lf 1504246260973486094) (lf 15838961772) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 17248919785) (lf 107762072190996) (lf 17248919785) (lf 17248919785))) (node (node (lf 2080497671) (lf 810734798842003486) (lf 2080497671) (lf 2080497671)) (node (lf 26941189365777) (lf 918828887084433452) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426781003847) (lf 882806692436803640) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153056760913395896) (lf 130855037943876) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 99516071190661) (lf 123151745351747) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 1130512367248523272) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130538761970434152) (lf 1663131) (lf 1663131)) (node (lf 3522861) (lf 7969876236634862157862) (lf 3522861) (lf 3522861))) (node (node (lf 7969822186296669536392) (lf 963849490866438160) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 48933166964805) (lf 16845537300) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 7674728314962298044424) (lf 15906709733) (lf 15906709733)) (node (lf 3539297) (lf 1153040265016705092) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3228021) (lf 1597575) (lf 1597575)) (node (lf 8117414155484147122316) (lf 711652308840333336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99135164195684672269221896) (lf 16845553686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 9395634188) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 878296495538143256) (lf 5033271307) (lf 5033271307)) (node (lf 15772000427) (lf 7896125283639350624284) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 1044925283906158628) (lf 5839167571) (lf 5839167571)) (node (lf 7852679253) (lf 135249997512726) (lf 7852679253) (lf 7852679253))) (node (node (lf 44533509398541) (lf 94562832375852) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 7896125293534955274286) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 1044942876092203076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 130857453863016) (lf 3293443) (lf 3293443))) (node (node (lf 10256777027746147745798) (lf 6420151563962208682000) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564847) (lf 1130493675819008012) (lf 1564847) (lf 1564847)) (node (lf 141302345490641) (lf 7969660047360073564168) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293509) (lf 972885277557686320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 7895990173451506008088) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 1130534358420930582) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1153040261258608652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 711654507528044572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 7895990176750040891422) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1130517866820010022) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684411689229664342) (lf 135250937036836) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 3422724115) (lf 918829986596020270) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 963882476215304264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 1130533262130511942) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3457297) (lf 9002758795676143108132) (lf 3457297) (lf 3457297))) (node (node (lf 14429642887) (lf 6346391609265000529936) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 1098963530625744908) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 135249057988616) (lf 942183) (lf 942183)) (node (lf 3408207) (lf 140751984590896) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764803079) (lf 702640711203520528) (lf 4764803079) (lf 4764803079)) (node (lf 6912532487) (lf 8265105198911463276568) (lf 6912532487) (lf 6912532487)) (node (lf 8707800064226900869260) (lf 13288128539) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909419) (lf 891790796242944014) (lf 909419) (lf 909419))) (node (node (lf 112711552835717) (lf 954870333855924252) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328842871013425166) (lf 8265105202209998159902) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134704470204565) (lf 114359611818032) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985321) (lf 2097200) (lf 17248985321) (lf 17248985321))) (node (node (lf 46731190509573) (lf 1008905283517022260) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 16845438984) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 140754334384208) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 1153030367264423972) (lf 3408159) (lf 3408159))) (node (node (lf 10330573028832560971784) (lf 783705504831881232) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670172895966150788) (lf 1130512367651176462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 891787497708060680) (lf 1925315) (lf 1925315)) (node (lf 3391835) (lf 8560226100085774745656) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1677795335) (lf 918841536031588368) (lf 1677795335) (lf 1677795335)) (node (lf 3288637449) (lf 6641611578635998052380) (lf 3288637449) (lf 3288637449)) (node (lf 5436448841) (lf 16375513115) (lf 5436448841) (lf 5436448841)) (node (lf 1153052362330144976) (lf 134150351650836) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 87420906365063) (lf 918841536971112478) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288702993) (lf 7822338316140471222316) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713788998) (lf 936849887965347896) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056435) (lf 114362497499206) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670533) (lf 963882476215304259) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056381) (lf 1130531058946473992) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 1099009161364930670) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 7969930279830390702118) (lf 3424565) (lf 3424565))) (node (node (lf 237595) (lf 8265060158517142978576) (lf 237595) (lf 237595)) (node (lf 57729796874311) (lf 137998641790996) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1153029265873731592) (lf 16443613413) (lf 16443613413)) (node (lf 3260771) (lf 1153035867104346182) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p34234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e123b5c7870ed545562af851c868b0d141ca4809808e442a3cfc8090f3d454e1d0822aa1f3161487c51518fda1f2e41d87caa21f0ec42f5910ea29f411c1d2514d8766453234bc6970af2052c25950f180f241ba26ec4dd21e10f3e1d883cea29b13cc1f4514b814615e28a4c07320e145060f59140a257145c89544cf899e15e23fdc58109c91d3630f83ef877601b41f740098c2618e435f8827105e20d43c387fb0e9a172c004819e901b20d440651478be2130c3535145856217bc21f912ea28707b48a0c043012944762fd84d922391e06423878106e944fe09e81c9097e00fc0b1513d8f0e1d3289dc1ed0086024289cc6c906b113ae0f0809489cf139c2af84eaa26f1b2429143dd87720f7289ac583043144ce2b785690a3944c61c482e68e8f00fc25f813d079e067c3cb88330e8d11661dc8458a25f18e4326512d895615e222cc04d08b20f6a895c5110af144a602f911aa24f20d43fd85ca8e431c843cf5125903620964198824a2470ec401a83cea23b0ee488e51218ea61d7a866c2a307291e668668798a23f084c0c64525806a149288ec05107b9446e1d9861709e20fa288cc4d9030d1ea63d48809901218ca285c5dd0cd1141e28585070af120263f488088a4b0ec42f884bd079d148e29185670a49445e02881f0a22b01e483d51138a8e44462538520a21f12fc1e744d78c0a135c862410f8772043a886c61709fa0fa2885c1e707e301a404a435b8c5201b41f8435986b20e041ad5109801e07021f5c3bb07d51d2e40b874a868701cc1f7433f86860de419f422584021c2c8128224a20f06ac2c68520a20b05d42c184e4a2070104047801901c9440688091031d760a0c7735103850e0a3c75a51019b7636c41428daaa1ff08fc0258252a1fb43f473d8ee5038e3a6287ed0fd1cea073c73450fd83aa072474950fb828a061287cc02101961fe287bc0b72166192c15c90f5907e1dce40c87728eef1e543bb42dd852e0b72879c60904b543c62698578a1df0e7c1a950ed828a0702875c7110b6140de81b82dca1d305140c550e78b9a173c3348682a1cb028408550e1814203922d9c16d21c116c62d9855d0b61438e1dc860507be160c26f9016a1c3160c80b421d8406087286fc58b0b55437605080e2a1b712a434d481d906a207286cc0a102110c9e1938184a1af090c14e802aa1ab00742f24821902e2082869c3070729434612086270bc9433e0a585070965433641a87308f471e8c419872ea197343418d8c1aa1931314863c83d0f9b20c43e650c58772011c1ee48398bca1bfc34c85788e4b20e439290c38fda16521e6c3b10799430641987a2a17f42fc8608ec904d23aea860c28104ea3ac285fceb31db209bc76150bd80d2024234bc6ff0d2d42ee1d885eb08160f3234bc6970af1046e08d811f022a392a08dce1b0236388a85cc145030d42de213844281d706ac2c6823281cf039c00880ea8f270e843c950afa15e165285ac20101f2089a859c64b0e0942c62cb90af875642b63f987f50f2108be102822ea15714dc2c945038a06083e3938760831f07fc2ca84c1041d06260c48013031d026611f80450c0e0cc412c40978132003c04b50a980a20f6238cc4af0052006c290851f0c520fba38bc00d0e321c5a1f9c07707e5429e2cb90a58e1a428e42287ea8e9f20c43a743f38776146c31483f2a14317ec1eb44db89a2136c2bc509f861e0e5284ec58108c1426e35986f8a1330c1c1aa47d980a2062a38ec71d0fb214fa1f6c3bb07d9425e1dc823f00a600aa84ac4a70af1424e300845707ad208e14d82be8e8720d43a147218e42208a5f6cbef17da15e2848c60900a60f6a847c7e90f3d0fb628783eca11b187c841508b897e293a844c147072902a610480a8a10f205c3ec508587760fb2841c3bb07dd41fe312862d05d141ee1dd907e8ebb41ec3ae50818cba0bb281ac4770ec71ca43b147c1a06a1f0283fc62d07dd40662bf9018a0fb0e6c10d47bd88ee165c3de907b908e1faa83cc17f02da00aa83bc16902f200aa83ac29b05d9086e2c1821aa0e71604271507187760fca837c3bb0c5a0fca414c79b0e7320a439c506d908e1ef2835c1630f3a1d1640b8744901f20a44075069906a1e623e8c8470fa1419e3a987ec8e531ca43e0477190761dc2832d02b0fd91f563e88847106d1c9e39387d4a0c714fc3cc88350fad406e2c2901aa0c308141048108a0bf0a6c174505d8eb2210282dc0ab0c82413282cc0811b5d415e0c183d509d541564228836a0a70d741c482f0a0a3037410e504f848609141ca504d85360b12825c067012600440845049a07a0ea2823c78b0ea720ec3a94741a07a0e9a395c72b0e8108c60838230a08b0ef41df8578a087053c34e84e4a0830c1c81fc29b072e0e5281ed02b0f1540ee1cc8173202d40e607c89c48ff3087410c839903151e4e10281a9045d043e30283dc821b043400c810e8e5b1cb43c947158e2a1fe42e55037a0661c3281ac819109940ce426877990321de2818c145005540be1028230a05b129c272502b907620e2814c789204f211c3ae5025909e1d963fa8764908b211c422502381560b12810c3970581407e1d5901d908a211c3c4501b8406038480cc39b04391d6639587588437080c0ba821aa02f080c10d501583fe083a809c2010449404631f838f0af1) (ReplayFast.packedGroup 6 0x49962b784608883482c22052478e22491a931c427088149860bd84e4a4bf15fc80c9017009203240b2802aa4bb18141ed52558736495292dc4ab029949661368f6ea4af098c08082e6a4ab15fc902525381aa085c16282bf02e2180c12c52518c821c12927c17306794936253851ea4971a7419e524981aa085a923c4990b6149162c4854b0b59490e0bd833ca48301c4015523f90821ee42c9523d826a04e415f8067241d48ee32c80d9058948e607c82228ec71d8c23c50f58b161e4a15bd0f5056d0b6e3bc82daa4330e8c90c52378e16409411352358c520faa919c7c108e948b6213922ca463198c386522f82ae4052916c70d0f8211e2915c181202d48a63c3884ea44f1e0c42752258f9a1312911c5890a9216b2910c57b242e153c2b384e0a42b162490a521fa422110a90ec0bd2437058410652178a9e485a90cc103102d485e2bd85aca42b150c2d6521382060bb2908c7b70ead483e0228094a41b1ae4385520b8f0e2102904c60704a9481e2198578a40b035410e5203809e094a900c1910d720d5a8ffc72908ed47f62fe8254a3f7095412985cd001e099a8fcc57f043947de03b9084a1db0784876506383aa12fc01f9063079d47d64cf80f9133547ce2fe91f1808a095a818c06f206147be0399156a2f3130c8bc47e78c121f9a8ccc0712331447e024911f031a413c40c4031806210448d751ed8096095a8f5c789075514263048508a3af013c8eb51e98b1a40ba88fc049223d479e3048053235547960278607066e09628f1c04d07b1478628c907087bf182402983dea3bf0514197818a8a13014c1ee45058a1214142bc51dd89b242a28edc5fb0fcd476602991ac821f014408747e7809a1f9a8ebc5fd23ab0cbc12c51d380f242328e8c0772119473e30f8342a02317d480851cd885a18fa8e5c30706ad472631682668f471e8c04451c780d6025285ec1e721794716022910aa387181c12c51c1860e0e7c1ab51bf8aba14828dec5cd210546ee1cb904ca373036422f51b7834a05328dac06903ca02528d9c04500d646b28d8c5fd04ad46be25f83cea35b18842fe91ab84ce09648208256a353182412c51a785ea26728d2c3830589468e3048256a3434534279871d8e3a1e9a8cfc04504a54676023809288cb05cc1cc8585202d117e22f856108c9466e32c8682a3330b943ff44d587420d5a267c4d5099d45fe2f5917ea29b01948a65197893e46562ca877d0fd9464e1838338a32318ac133518f861e436a8c6c2a30bc9462e0a6802aa3131acc27048298bde026c01d82b1017e20a41e650bb887242ea8c3c5e70f5146163a99014a3070dec10e51818bce18ca8bfc79f106545f64038632a2f705bc0a64833807620ca8bcc5f1079d45de1bb835ca2eb011c8b9c5fb07b545c62b485aea2df0c240a6516d80d6024a8b5c24100564596186814c900320047a98f3704ea3d0a8a9c585043139062618b3c89bf137c720510d86da0d62418c58b0459137e85b88311d71043e26f810ea16f01b4842505780da1ff2829c42f0151326e64c8c9b0af141461cf9052a02310ec1e648478dca13a241dc62520e120d6153831506e920ce21d90ba906311b475b482b873e0d5240cc0c30055205e2c5902e900715fc10c480190023d241388f3a900309e41458f348fff189c13347458e8a00323fec61f20e11d1e0e487468d2f411434b47f980ce420a3fac2030ff11fce10291528fd31c0480847e787724592193c3b32219051e0a383268fcb120485b47958b02415a113c201044d092e2c29050846f08dc125421183fe0842106c1ff04190f261d883c887970ec41e543d187620f42111c2010445098611c826087d30ecc1f44231874608c23b3c7950ecd1d6e3ca875a8f071fd43c147b98fea1fca3c3c7f50f710a663c382988e471e1c391473d8f0e1cf2399c7870e651dee3f4877a8e3f1fa438f47db8fd21f6a39dc7e90e751ede40c87b68f5f20643d7476d90321db239fc8190e7d1dfe418877e8efb20ec3be437590760dd23d9c83b0f651f0e42387c28edf205c3b7471b902e1c6a3f1c81710551cde41a8736860b20cc182471390661c4a2e5c8030b951f8640085ca8fbf1ffc2e547dd8ffa172a2adc7e70ab51f1e3f0855a8f8b1f8c2ad47c38fba156a3c1c7e50ab51df63ef855a894b1f1c252477b8f8a12923b7c7c309490dd63c18374860b1dec182471b8efa0c1214cc76f0531003638d800c8e271c4c006471f8e3e0032391c723001944d61019134a2d318941f5516783de025a894c40522510d0e1dd8342a1e708fc87950db8dfe436a867c3bf219d03ae10280eaa1530ee485443ed80ee0fb2849c3b9212542861dc90a0a033080c80c414d840e053234dc6ff0d35099e120826688670ef421942178406085a10cc2030431087e101821e84b708fc12d4259847e096212ac23f04a9095e11f825687b30ee41ec43df87720f7a31fc7010c7d12ce1df84b284a708fc129422d840a08b2119c205046508ae102822a87b70ee41ed43d787720f5a848c3b92121459622a83daa2c70e241c18354a2c300ac2ed8266a2bf0684015510f8b06062a164c5eb0f3e443a161c2c306f60b228aec6c90df1456e0a781f48f0b156c1ba87850fc9443e01f910ea2b301b48abc62521050d6e1dd850d06b511663008458a0830e7c82047858fea)) (q (ReplayFast.packedGroup 6 0xf3230ac61507660ac431c8621192e324c67b85fd0bde451421f85e51016248c3458714992f18841c5857306920d2c64b85fd198f1794650d2f10d35325e2b683e10ae6149c64b8c21195210fc27e8b009783005400b838b0ae6014c64f8ca119252dc61c78385118a0ba42b2856d0aee15cc3f48869002a005c1c58bc116e20f0448a828104fa2df45b68ca18c4217ec1a585e50dce1a6a5b8cbc116a60ac41be838f058a21a41c288c505da31ec016857703fa080c2b28209040a118c5b885ef228a10fc4098a77155e1cec84783d102122fb60768113017e027c113875f0ea61df425c901497830e3c1c288c505da31ec5e0812b0d064234633846b18c12f061048205071e0e14462810905d92ede261832115e1245648a8053008e2d8248acb71008a325a462c8c5122a311a492cb6116ca0a341338621193d245648a88c516ca09fc14082670c422df248acb990aca15dc434804708c60df41c782c5118a31ec97c8047122a249464b4915808e0a041348915087e347c5c08cb4974b04445f648c5918a31ea5c0c62104cd23162b285770412081c84b846310d201141be838f058a23145a982731742099c310828d1765231615888c5124b10fc48ac66315c923165b88273196a099c310828d1a3d21a61be838f058a35b469e837d071e0b14103838504122e9488d92f9124a245417682e9048200ac1dc88692602231497a8bb30cfa2f02462c3b9087e316a434d2f9040623141dc8bb71942348c05a843b10d23554095827f1701245697c8207041224546748d7b05a6331c8b0c24122c133a648a8209040a0444103820919d2090401583b925fd4be697c92fb176d446e5d28d3d06fa0e3c1628577040e0e142b2820908c60ee4015824105d2335c674891525f2446c5db52f9855a0ac46504ce999d20b541688cca99d315dc2b685650ae62f3c1698bec99af08241028110974b34f41be838f058a15dc10383850aca08241028ce9174a33b46478cd70566118c1dc802b04820ba4656891505b204445e94d3d86fa0e3c1628577040e15941048d3d19d22e9497c8c8f19ae118423183b900560904656826f0ce6339266bcc8f0566081c1048925087e335c1dc802b0baa0f6a97cc37d071e0b146b6511b97422e4c5ce82d1055e24526b6c20704124c0a69ecd6d06fa0e3c1628207041234f415782b126062e72830c3f512d134f66b6837d071e0b1469e8577040e1594104911b08c64be4492930120c22d94981c257047e174c0154925840e0824492892900554c06980843d08722eaa980cbaf087e345a97cc38f040e0e14104820505ce245497f802b11da4be449252ff840a24a447892f981f22f6c21f8b9296cb4be4134827f16c94be6646827316c14bde97b828104ea323297bcc9f04d2330a88dc37d071e0b141048207077200ac2ea8d3d0aee15941ed846122360a0413486731985446e1048207212e311a830c12b20c135b61be838f058a34f41038209198e446c015823f1ad9446e1be838f058a34f466392f71adb09a46504d3d8aee081c2b28209048200ac1dc85d308c64be45db8d3d04ae328269ec3b91a460ab4494843b1aaa34f43398d6c9a7b0eec69e83b92236348a97cc5650aee0ee423192f9055e24a497f930105022eca980c5650aee0ee423182af12524bfc5d584390ce62eba97fc3b9087e10f468b92fd850219cc68f52f98ba60ee497c82b1125210fc12b8c96a5f3095c5ce52f586fa0e3c1628bb7174a4bd45d28275174124561038209122a244401552f5840e0824120802b07722eac97c92f525f70abc5ce52f98482081c104828d16a6011401592f78ba6095a97ac3bb175a446e1fc89208e3b13c438e911aa5e718b403c91e6a5e30cc412a52ef817a0842976c6672105195632786550bc94bae8248704a5d3163436481bd0a414b9e2c180a7014215e41bf821ca5cb06d40dd802aa5c707fc3be52e185420bb296fc3b9077a116a96ac29701e64b5296ec3a10b1a06f411752db874206a411552d98b1a06ac11652d78b1a06ac11752d585ee4b4e3319036a5a30e840dc822aa59f4b048338594a59b1224965d2c120ce165a964c0f10912089c3ae8598a58f037410f52c5844e4b0e3ae8594a55f151c95752c18166084295fcff11c160fec7fe52bd815603b409a52bb8ad2118422e805124dd13263528707218e132295cc549248d4ace2c485490b55132624f852f0991177617a92b285df177435b42eb85de0e0c17552b782ea44d294fc399253d4ad691f90b2a5670a5c15c52b1893e1f0a957c17509c54ab68b182e8a5571cb42ad52a98afe40ea425c84b0e15407680e870aa54f035c10c52a58e2216b2951c0ab042d43de14b82f721ed4a86257814ca5270fcc8378354907b4a4c41e529f82e6085a925c14f24954a7690e86a50eb6210c94b508181da420294dc60304a948562bd9214a533198c38752978c961c1a94ac5550b594a4e3e684c8a523098c877528f8cae4a3632885e4a517023409c52898d3a1c0a943c361074d4a162a79246a5071a9438152818736035410b816502e2022c86b9252a4ff109c3e1515b8322456a93dc0d124f549f62aa9246a4f703140155279860e0cf293bc56908c149d624c8138a4e740f43815271885e118422e926f8c020f72936c783108149ae3a08702a4d30e9c933d03d0e09) (ReplayFast.packedGroup 6 0x32846aa84b9005a15dc103856d0aca15cc10490970cd60304235827f19490b961728bac8067081c1048033212e2eaa017c02f079735545ba830508d62e12182cc51005a32844348d550cd612e2017cc511aaa15dc103856d0aca15cc104802f080210346899097018309fc64d402f98a221a46508d55097200bc0608bac85cb11ac5dd41fd88da2e845c940c1805a11ac691405d9a2619ac38b402f98a209fc62888691942355425c802d0aee15b42b28573005e326c23582e4805f01746288869193a32846aa84b90182082410390971a2600bc0fe8273051232e467d834923ae30cc1828c06818321a41048207212e01740178c51193a32846aa84b900be16d43d287ab20d21cdc3998bbf018202241398289038611ac39783cb096a056460685ba8e5f349c3978bda8b7716ec5fd9199178516d6434805d18a232746508d55097200b414485b48e5f466465a45b58b6a1cbc235846d0cd615dc1c7856d070a15942b98209040a0ba45d2472f8412081c84b802f03fa0d24335871708d616ec1828c3c8e2f11ac69345b580be00bc1398cb10e5e1cc404485b50f361ce438b45b583860824103909719ee08141e683cb0b6a12d41f48c0d09da30040e081c518551cbe39b8717977e2f5c8cc846b1a1101760178c5110d200b46508d55097217dc15282ad00ba1cc4397906921821c5c3cc866b0412081c84b8d6d009e211c2358cfb1a26301c97891791a89211e69385bb1a1245e49788d7e8f3315dc2b685650ae6326c649805f16ca0d241a58c21064e32a238bc28918a10b963358ca480bb31446aa82e500be017402d8cb918660d242dbc28919f50b9662882ad005e21a464e8ca11aaa12e4044827305120b9465c8c9919f60d248eb8c33038a301a172cc51051209cc1568207041211ac23685b7212e3234652892505ca2f322dbcc51055a32844348d55097200b42bb856508ba19ac2db85bb994a34248eb8c148b6f074c0a78203152a056433588471ac912e62bb8207040615941048bb316fa354469c802f193a10041d9805f097216dc1568c9f047e425c22e8d1f152a25944b480af0056013c60885bb0e6202241398289038a330c66b8d048b7741a438b8155079516de5d98b7d1aa234e464e84b900be10040178577040e080c2b2820904fe327c11f909708ba347c54a8af712d200ac027824d18222ca40ab816101121e641e544b9840e082421d8d1f212e2fb2182c05b027a071404487310e5e41a439b83cd079602fc06085b70b7612e40b0809f013a0c143c24d55994242346384d3d8bee0e2c2b9863d0bca1b9c36d869a9a4719ac5dd4ce98cd600b2434cca110d231c266bc3491871333e1748cd6975700bc01a8baa973b09fc1448c92806700cc0178b9c998f430427683e8994331441468b5c993b048408e8bae9833014487d43e980be0fa2606c2070406013c0c34bc18c7a43425dbc26f191d1e8e19381c50f452ea610382050a1e07025a9c601122b114c1ed48478aca15cc4238b3c918b175c32d48698cf200b60168c508c2b274c53a80b515ed00b663b886906fa0e3c162802d0c2a23145d485730aca011c02184e30aee118c5a982b1122a10fc57f8bc1181a2edc8ab8c06978312fc63649158ae61594023804309c60ac448a8d1b25fa345c980811f15ee2bfc4ea853b011a28ba5dfc09b022a02fa5dbc5770aca0f041fb846315ed2ea630a8b5c918b0df41c782c510d200b430a8b5d16a6011c62d85650aee011c2318043008a0ac421f8ba911892ec631392ed04cd231621f85650aee118c1be838b22ae2bdc60383f918221b941a088c49753455c57b8ba9172f31841fc8c7082372ea4023804500862e5c1018a7725ee466408d8a2f02ae056457786b315fd046e046811b13a92ea6023804500861b945cbc20314ee0df42b2838b0ae60d042748aef02c22bfa5a9c5770aca2d4c02380450086118c97c8b9d05022ecc5d4867326021b945cb8bab0aca15cc5d884e3097e2bfa5d4cb97173a2eac1be8565071615cc5df834109d22eda30ac61517312e86104820502220b941398ba08c2b00b4434861517522f041468be719ae0b941398cc297830a345e08d1f00a62fb613f8c9e978304741fd88289753455c1468d388c2b09fc30a4b718dca138a462c5650aee118c101857309d22dc45778a7715fe1a940b08c188c2b185403e8b65056221a41be838f058a15dc10385650ae6082484b804f0bfa118c14488c525e213a41398cb517f6333c21f84c315fd2dc63399300918b09cc6584615851200b430d82b110d20df41c782c504ce23143328614905310fc41448c586fa0e3c162856d0ae6324c1a4834b184232a43788c9d0a4213d40e6836d1465185600b837d0716013c2fe91fd21a21854355833c8c2b0e2c2b9834b194100b64348015002e0df41c782c50aee15b41c28565071615cc3f488c505d22dc413f828d05122ea40168ca51ae218546844ba9871615cc5ce8bb3175218562fe86210696331a016c5650aee21a42b685730fd20e3c1c288c505d22dc413f828d05122f0423182ed005a005400b837d058a047430a8c7117da10fc8e78d1297db0ac42b6857313aa2fb467b8d1306920d2c83786f10a412fb61588205155e080c53b81fd0bde4514409873b211e2fb41e846158c2a347c2f79145087e0fec64bc813211e))) (q (q (ReplayFast.packedGroup 6 0x1cb41d44c938d3a139a647c39b01c20b12646d0b310861cb41d54c7787420e52638c7730bb931b614f863e98ab1d9c5bc4c4b87320c9a623c17b09cd30f61b38ece98730d9c1d64c358bca1e1c1328354858f0e241634c338d3e449a3c3c6c318650ae605b82b88eeb1e1c3ba44d5860e1352619c6c70bc930ae1cc9016984f0e5c127829b0581308e33286670bc930865cc928092cb106c4b24573882215ca60ac20325cd304600890f89743160c5d04c0d894e4aba414c1151051302e1cc924e807300e48084c07807e46ba3bdc3b70ef51dbe1db876e894b0edc252471b847a1c6a14cc23b053130060368846975301dc5d44525882214925fdc03f22f12fb631291e097cf01a48764be187364812193c5832455019603283268497080c1254231840a08c23fcc3bb0ff12f6e02991a297af014c8794bd3a04e21145e7c70b20261ae40c88520979b453c97745518b1615442d64bc5a122116415f4bc3a02e08740509078977705fc10f4bb7906e210c81388450e5a2ece113870d05aa0eaa5d8c753205640549258702975f056480a4bad8d861b1c32a4bab8afa124c2d44ba585fe0e925d0c1810d6613925cec39b24bd2e6606a929e972f1fac2ca4b9381ae4ada281c503202500be04d8037005d2e3e0cb9012970b16545bed0a30e152de6213855a96eb1acc9304b6d83520e841a94b6985d20bb4050924096cb0e0c1bb865905892d862c2821c88af02d4108444f889e115c2bc49658bd61e7c2924925808e025248ac49722d921fe035862b23cd046e103820902351e663cc8d351a62102468947998f32346c1fe8d168f330fdc1fa8d4c8e6f316c63683f718c11c8681c89de8bef0e2c1c283528b6f007c86a457383a6422a172c2e5134205644d942e582c2056c4cc411b847e012c01540c184c60b9a00ecc77003a030408d82e5057a00b403c801d01820b9415e802d023601c42b9828d17ce34e4239846d1ae219bc6a84573803a030408d82e5057a00b40388cdb17a611cc2368ced0cde337a172c2e519ca0a1c64742e5851a2fb2060c2e516b9007633582e516ba00740608ced05123422060c2e50e420af45ae801d005a030403c85b700e211cc2b945b78b6e336a2b9cbd705122f4a00ec6db0ae60b9439082bd16ba00b403a807700de030400e87370bee11cc66d8273197117de5e98273179d15ce2b9838b070a18841ae45738e420af4016800f236217dc12c801f047e0e2c2b9887f06621e6243fc38507160d5a060c87f018232b243fc27304ee334a3ccc69b25190af602582bc8e430b943908b6916c20b9413e8b6d0dda2e3a390c721191e2e743768caa8e430a0c13f8cd30dda33ca0b1c05102c515de390914689bf06c40fa430583c2023a15ec603057a095a172c4df189601ac1728c51005a15dc18244df85ca31541388c5085cb0db4172879900ce01ac03680691846309c5e28c3304ea137a3ccc02d008202522bbc2bd0f31137e61c801d08e630f2172c2e5001e010401642e590fe0b9404a81910ada15cc033806b00da245400e86db0a4e137c4928269197a15dc5e7492599be15dc5e94915a5ee33945db8cac90ff0b943018257057a0e3c1be923d012d0b9604b812d005a01ac33c82e490d31bc419e4847825a010404947f9840e0824120807900551eae19784e48f47003c088474580e2044239bcced04e6332a397d02907511c5e03c91c88b6b1dcc3c7457788de11b46a044c986961482172cc5118e209d46254163840e080c88c411b823632b41468cc2823709cc13d8ce481830a24658401d803a007c30d8d3c805f1d140b1402d805a00bc33d8c8880bb1804023891480672e5c62d402f805e0304019802c805f0b9402e80c10cba00bc12083cb04ba046c689846d0e5d046e104820700ba090408d802b18a203048cc8b99023e15dc2b2802f0796117421d813510fd046e1728c510236017401780c1233201141408bcd08da3262172c05d1762030208dc02d00ba15dc2b2802f04820f2c22e80c10cd646646288b99071e081c1be82091a3e10ec17283bb0056011402182bf193e3044156811b15ee10246b042e597ce11b469c40c198ce00bc02e8241040e0824060804500560eec26440c198a200bc02e85b5018209041e5838f06fa0afc83d85770aca1174172871708762bdc1fa840b1a711c5e38b8d1281830a943cc80c10e6d1e660228d6c81831e6483d80c08f330f8417282ad08d6329239bcbaf055a3ae22ddc36d03621b241ab45b5871e0e1402e8621005e099c17687f90993319c630846b18f512e60ad84c8860b311c13e8c54818315dc2b685650ae62eb41568c9a80bb3144060805d25ee15dc2b685650ae6423418243cb840e08241dc804700550c1665c8269193503060608c6708da2f22060c05d18a2030467492f683fb27cc4da80bd13a503061c78385199d01766338209040e425c2bb856508ba08fc0178045005601745cc8209040e08fc022802b212e316c21d906080bb0eec63040338cda3572017c38f070a082410288691aaa00bc69883051aae00cc174811108e62f82019c869005e2de46aa8d310066314464e8ca10972017c103820904fe0a2475c8cff212e475c1a4834b1a2e302c61a8d5b07f61e8a017c3cb005e314465088691aaa12e401680c100ba10ec5d681fd05c903061e58c5110d2) (ReplayFast.packedGroup 6 0x1e2c62b877120560e5414a91aea4170c040ec839f060e482a6b8d20b1a4e35c2905c3ab228e1e2266fca1719be0eaa224c449241642ca9acc08114b14d5e237870ca6ab0a840659052a6a72f6c22f53518cba03b4175534f83724a429a6c17d04a3094419f534ba31a1c329a4c24304820ba29a3c263252201bc1754e319f2e3d0c1598e30a68b0ce499c8256a6870c1c35886ab1869433638090cca68311f4341533f837206cc015533d8b024ca265ac6ff19694cee024804b067d42562c09094a66b36ec6d6826f1b554cb6007810a9a8316141cc8d4099b749841d241db8ec21d3c0ed424b98960e64101858508ca092c6088cdb18554a361d0928c930326044c2802aa3db080c8228585130935b6359858326690c9e99c91ed067107669968d6d073233cc6678327013a0eac3c5878f0f1a40ac3b6874f03b146be1cc8ad90b0a1c0c10e869d015646ba8a3d027108a451a99cc3390c0e0cf299bc39902fa0cfc025821698ef0c1c63b533583024ca2999c33b0c0633b215dc0b70c960aea998c043030d4cbe0de93129adb35b4996ccf3199e49da6b6ccf3199e349c6b6532b852e0ad28d7d1af05694ca62a2902ca64f163411953258b02116a97dc19104ba4c4a7b7c759109d34e669c92c09bb30a147b747078eb61c1a6e9d2ff06ad370e6e98dc3050a376292cc5710ac6138a7a4d2fb1b623b1413d8ee69e6b411c1d44dc59b8a3d2492c8de49b8b371413d82871e694c8e033806b05cd4c860d6929086570e2419582c09b8b37141378dd0849b0e5c12692f8a63f15a406480a8a63b18d437d4cf7895a1b043558cf6a2bf457c386531b9c260a046e753198a9a148a98bc3f91c014c566ed8de704ea384a989c30706a54c461e18ff69cc7379c0338e628e0f210c383530f845e01bc817530d872e05f406d8216a617023c9808043042d4c260a68567045d4c1e872822aa60b4c0c5b7828b16fd4c0e5b58cd5051e339a980c0410121492e9258ddaa5ff18ac0388266a5fb4bf414182771d614bf66d6826b1b554bee97d827904ee36ea97dcec9051e36b2194c329072940ce7ba8ddb05063d0216fc66305be40cc38752f980820afa97bc29b05ce417c97ac0ed0cba4a069408226a5e3099417452c780d6464294cc043067d4a06812870c984f195c6134cf386024a0414d8cf304060e5c04e92c706be4b9c1d592010f1608fc8159298a5cf0d9c45d52c7a50233cc101904106d63352957c0971b5d4a6692882c085bf198c16f528d8d9206f41ab528199e60e5c04e830107561e2c3c7878d20561db43a7832724ee07661b5830714822c9404083670e061a7419d833d048e053c14881d903be09740c8852f22722c9a64fc583193d49de1d592618f12497e4229230a49f10f4382524b9b9e09bc70942df81e60b7a679c30119e548061838d7f20821bfc9004cf386d60c1c04e839707561e2c5d88cf2a4831e2c91ec36b24570e5c902c307176148061839041073e1c0461a51e78d6605ec19f51e18cb20b0a8e4cd2708ad46be123833a813b0dbc04e51a3810a379a837c06700de07ca04ec09d060e41ba8c6cc9910a145e688a8522a0f70eac3c48c51a04e328204ecc51013a0c1c83d903ea2bf4094809507b873e1e243c59027108a1d4c83d8d71228f1c2c9009012a0f71e24422907a81d70e8c075511b8ea60bfc88cc78b075543e61228ce898a30c0462850818e1a42041134c51813a314c628507b873e41ea879d05d042143b6815875304221c1486ac0ab0c8246ea81cc55d24ed31466289040813b027466783ab0f161d4c81c8ccf07561e2c815830721aa4a2460550d5999e0eac3c4902719621e2c3a98d71199e0eac3c4884521170c1c1d0907b835248341ab409d860e0274837cc0b0d3a41861808d55a4e60eaa04ecd551512027481fc3010755390e380829f072935fe1cb824f0d620cea6aac2fb072e0c1c1d587890f16409c4228bb11c8635fc6aa4e43860e0e840d48e4306ad40e65758c8d25822c842328a88a0231974341472b8e56048a6aac22714dd18ee0d3915e813b0e5c152878b1aaa1d4c815821108ae1c0c382809d0bda18ea763c0670125390e35c929899cb03846724d7f94de03bc5444d7b9a4e40526b8cab5258229ba6b6caeb25822a226b2c1a124b5358624383e308ed356e81490129aaf151c25391048c7718ec14c88150c9935563c5878903fe2ec46a8c3030f0135361038309207d351669c901499ff041c67f4d4182fa4b1a69ec10d1c8534e682e87029a6b093486e407580ea099a698c16b02fa00aa693d0470755348e81482269a3f0e5c1c48329057d32962178ca49a2f0eac3c490272169344e05582109a130e241bd838f19a534161c4837b067533fe082802a99f7059c0154cf786161a6a679cc3d142d15de2bb8bfa99db0cec19e804f04ad24ce49989370bc933a6184802a99cb161410f4cdf8f161d4c9604cdb82d600aa395c72b0f21335e7878eb904de3b1a661d01719860872669d04f231a0e52667c2fb05fe2baa665c04b2361330e02480e4997b087480b804921c132e617f8c8c996b0c2c1ca4cb181de089a163c2c7068132b61ca904f19570a7c2f24ca9849e0b0a652c22f205e01bc0854ca181e2089a192c3250729327e0c0821e993b0bec1d54bc38b062f0a15cc64b0571326e14f91cc9933)) (q (ReplayFast.packedGroup 6 0x348c1d654698b2e1fac3f687f7108a40ac396870b0e060ea435c869d06be1be2a33c61f07d520f694186a5107951960388b809acb209c35f4c11840630422a8c1691ac912c62bd855086230c442584bed80ee2fb21bec38f003a19041be82c496d34d245b452538736494a3a3c3b10e8d4a4e03b9292a14b42942ca54018a6614f429c8b429bf337e42058e0e9ccb0cec087833885a30b4472c8e6505a63982168c2d128023db2a31c1b1226d51867b79014a8bf0ddc1ab498b931625cc295896ea8bb153483851e786de479aa2dc019001e03a24c5c5310a6e262aa2ccf35042146de0b391b6a8af4174859545585f20eaa811cbb104220e2481154538fda165aa28c07720e1513e31685e4a86b01341ed5431a862268c29989f6a7df50d49f74fe18a7a14dc2458a549f273f847db8de3051e3e4a163c2c707b150e67f48df92872383aa26c0770459512e2e69070a89315bc2b084e496fb2df42cb544787020ddc19d543b8d6613a20c3c149030d371611f943a9a6b0e5c1608d3505890c966e2832519ce2dac982c27b195d4c0e9829302a86314f4a18544580e250a264fc399193d510e21f8968861312ac18454419b5e3b6413d8ec28d5b0c2c356543f88263fba63bc20518ed4fbe9f789a2a60b4c14144828d1a0d50f669890169fd33fa47fa83fb200150ee12182c0a8730fe47014fe9880e104c7f4541986025062a1bc50908bd50d629e8537134d438699d90e0a867064429154318a6226a28dbc4af236d50be17d8ae4a85b0bfc17d8a70a857142419f5429a322472aa13d09107ae42a4302833e9fc33f84144828b1c1d3f866f6828d1fc117e62fc85fd067550962fd83dc858f014c163432b872e0caaa11c99b0a722722a10c39902fa013410b50f9873243e419e833b047e34c2a0fc58508b545ee069802a86130c248bd541d8c0647c28dbc309236d23162e688c4866f424419b5405865e5012a0dd35901c5506617e89be8d5b1ab486d433789c60cdc270541786020be44ef4cad872e32b267dc04919f550567fd9007080e3822a09c01501d1504630083d6a81f010c67d8094a5870d7c1d44f5383464c4a79dc06d1bdf01140494dcda586404a196c0451d8d0c9619683249b87373479d8def04de0a1c6e14f3b9b9a0a3c13c8dc29bdf371c13d8f369b9b37346f7826b0506370a6f7cf7304da37ba6e6cf531e7609dc6e64dd7a81e504413782871bad50466e5827b1e71503e7b08e0f04da3e0a163c397009a0144163540d80de01c4989540b84d63acaa04c9e105ea2752a03c48b25695016848833109cd33a61cc8203209e33a41ca540380da04da168c2d505a23e129f8c30127e1500616c8fbaa7ff0c0417c89c0a7fb035c5b053fba7f62aa417d89bea7f70bd417f89c0a7f33ee471993f785663d1a3aec5970eba089a9fac55f02994fce17c82fd15514fc617c82fd139d4fbe29c89f4a7db14f40418491083d1cae39583aca7d70bec17f8a28a1032114813829b073e42029afc58317c11aa6354935ea7d3349c97753e797b64a6c87f845ea7cb154c83b81faa7c7127429353e1805a0e529d1c7532056084438280ab27454f7e0d6826306b14f7687f9203042d4f6e0ba821e981b160c60653d98b0608729ebcbd704b6180c22d53d58b06138a9e9c0db02e2085a996c01126594f46008800f02114f3e022808e88f303cc23c53cd83fe080453753cb81da4b6a9e4c5ff0d6d4ed62c2817127694f1e941849f24d9490e3599242a78b01040f84ce5873633929e1c64126fd4f0680d8b34a77f09ec7b84bbb8b060e6c06d8bbaa733055c9cc53bd8b1a44429ddc39f26e54826904929b21fe2f5c90181d8a773006c0c553b789ea404a9dac0dd04314ece02690e0a7631b04256851ca75f378c6f284031bbd20e63148838994b15a46524c8f8cb2323a23cc66308f1142e2ec850aa75b0044010818aa7571b242a286f6a29f0d8c8a7922ea753096416153a7a6d61d7a9b3d36720294e96010801b02154e8e32082c2a7430c3c1aa539f8cde0b0a258c4b10d354e769c8870ca737409c4229080a7074054381814f27054e660ad8aa4a72f056c7415395a6ca4174941538b8b1a4e2a9c9c3631e6a48ba9c8c84910a24e3e9b58c9888f3109c2418478a71b0c341ab538b8a8a44429c4c2ab0f014e1e30f85e4a3d30e848f4538581e248da9c1c69d265105760a9815d0e45374e96d81a91ba62db29c0c60326e94dfe14d904d26fb0b04025937b8bfa09629bcc30f26ef1aa486d5375808a09629b9d027108a451c1c49080a6e31b240d891390e2e4c629b7c64108bd4db634e86f6a6d71d4c8159369a02a0c7c381536786421c0a9b2c1612029416e3a9902b0422416c38251a980a646a29b1c06702154d86009801b011d4d7e35785e48e0f1c1c108535d858a0b048e1c04b23851fa63f485b6a6b70efc1dc84e0a6b3012c02483389ae3003c0c34cf3a1724d1266fc33d009e0cea125c2ed05d201c486c40e58032003c072409d86d602720ecc58108c615bc274409d99e6337c6b8820503b20e8c1cc82ff18a6413c767809d060e4d3c089930b25ce36bc1258c8d26b1337e679809d05fe30f466f4cf3813a33cc51a83011879482e023845ea35f4d1402283389ae30dac04e81d9073e0c1c67983011ae2080c1cc920b156a289c1d58367191a) (q (ReplayFast.packedGroup 6 0x7c09d87010dfe0e3411f824f0ed634ec670c5fd0bca18741ae476b864e01a409d806b070e0e3426b8cfd03de1daa26bc35f06a5093e193806b049e100c1fc87ab06be09e41bf838d198232dc0f684d68f570dfc1c6876b03de07b467c84d789ae0cf23b5c13b0ac615c470b8d030a1202643d5424f864e01a4035824f18e618741c3838d06b9093e1c38391064e019c03582e70116007c38086ff047e17942fe824f27e2339a193c04502760e441bf8095064e0ee42e9825704b2338442382c50ed6385c33c8d631a760fdc690476b812a0dfc1c6876b0dca34066398e6307723172670c37f071a34dc70c876b0dca34ec65fcd2107ea354a193c045012602541c8857506fe0e348ce91df064e353c9c391a8864f15d41c88045012646748ef8021012a04ec1bf838d047e34dc8a181ef197e49ec1938252997f011404a813b0aea0e44049919d23be34dc0f7910b070e02a407e91a1285232fc62e83f518c532fe6708d0104e232fa8efc847025602a28cec045012a0e342b8823f005646746a788472342503c0d1814c9a9f011404a813b0ac615c469b91a916ea142269bd1df289e34dc1fa8d4ea89f10241fb8d32a3bf345468c83fd1a3946861c8837f04a6096430182c4a33b442c8a1814c827704ec62e91a1233a3cec1c8837f23bd4e1e26b876aa3bf2f6c91d9090a34304ec7f991a11a42476e7f9823f0c123ed48e1ccc504e6339a003c81b103e1c5439c8007017d468609d828d04f6468488a8cb6a34308fc3048fb5195d467611f813b16e6182441ccfb516ce3fcc5bf826184ea2daa09dc3bb0e0215d41c9856b070e158c1c6823f04c23ed441c813b00ee0d7209dc13b082608fc1308fb5081e102c8ce8701077615ac2b18575072620e45bd8387071a0fb41ae519d847e0eec7da83910aea0e342b880451e76095c8ce910b22860534015927b015204ac6708275197d4676671827519811dae8a181ef0679098609d840f0826015e30386030b9a17ac1d88387071a0d0c8de805700ee01e40368b6716f62e0c5c48b590c222d4c5c3863905b209845c586dd06a5098611c868d0b961dac130503387760e442ba837f047e300404a80a9058a00ac8db825282773fcc639406384720c4c04a81c307620e442ba838d0ae204ac0968be9176a02a4031802b281e04ec0a68c13005e442c25f8d629fe708fc2fe8f5e9f9329343258a2c9f6b1c0437f83bb289d3e2e3218001224d3e1e02791de9f030fe45fd4f7b8bd6104c89147e780a60e441bf87e696a71c041c883870c4a47bc17386688fcf1f9c5a982c49ebf1c0437f83bb270d340e681840319f93d761c6838706a5398e1fc8c629c3338641ff840b1a29386669983f91a31385e70b83f90806347270bcd37081e345270ac1e121d137be38086ff047e0ee430485e49b0f17b425e8439079135ae2f585e91a5535a60358dee9abf1ea48a645058b421412655c6052059245627886170d7d21fe99a828704f63ac240ec4970cb21a12408c0f109121d723f4c78b0f2217ce3a9902b0f7208de0c78702807b00f42f982368faf0cc48e14517a34213cc2df853f0d4e20743eb44eb80d2010c27545118c6e1b3c30e86d90da6144400b800f002a145c02880470fd23d7c13388110f0e19e433982a3239a18fca2490a08fd31b4ca3f85110a2e011c36d80530fd12046408887f20061004804487f880a105c7ff48119c2238341fe8e068fd340cc13b826b1b9d1a2e6b58fff1fda102480145178a2251fc36c86d30a2e01143458f5f1ad209f43f4468b8a22145c02286d9001e51fc369868b1abe35a23f4cfbf1f5e0fdc7d1468b8c3a420a28bc61d0a22003c36c86d3122a204484187e88a2318dc30e86d30db221fc28886cf28fe1a2c40885170fd33fb420890028a2f1b2491a45118da61b6430e86cf0c6e51fc43f868b0a22384480191d304ee3e1a288c63707b61b4c36c861d0d9e51fc43f868b1022105c28884531ffe3ed48e982731f01144631b83dd07b61604a3f86d3195619cc225851105123eba288c6370c3a48d484686c10a22145c3f44cab85123ed2408c6d31c0e1b4c8e98ddb28fe09c46f3468b922a0ee41ee83db096a10d473183fd080a386470691db16a619cc6c38e151bce385c15885ed0c721934408882104fa373c11f937b04ae0c4c1cb86a7058a1a2c6554e639c220a247df4915922a38441fd8ff6922b0fdc2028dfe90ff1b64369887f122a3c6c72dc3f71df935ae6b58ff707ea40226b5c3e107fa3fca6b4cf5d1ec9357e135827d1ef63db26aec0d708bd21fe43f89158da63c2c364905690ff1b4c36c947f10fe3efc6b48d6b04e209f47c391b31ec921fe1fe89150da635746af947f1cc63ae443f8e5b1f01398e13e8fb49cb709c47da49158c6e0f6c03e947f0da624543398497233a3b1c7318f8b08e6396a731c2711cc611cc7e4548380ce0242a40c1cd09e614faa3fc6d30db63baa64bc43f0076325c8a24ff39fe60fdc7ff547d9d6a3b141368db0a8f714ac2ca5479a03a0eaa82ad0550e153df62bd84e09ef73df41fb8f7aa8ef37741fb8ddea8eb15bc2b084e0a8e71604270547180d6099a7afc6c921e135c600d8d709ebb3d7c1fb8f5ca8df15fc10f502d8af6150c816546d8b2651ae8328702a6df1fb43a9902b04221c14055936ea243405489090129a47) (ReplayFast.packedGroup 6 0xdfc16283e91ade0ac457b4573859200d402e866d07d235e21e6cbe917aa09d45e84035859204ec3b5805d0e0208fc23580351afa0af4301865b177a10ec1e68d7307d3183c8bf43cd8dfe25a431a928e806b11ac164805d0bde10e41f48b8700be00d41e687a120d21ccc403857319de048414482730112342c66691d70692305c0e28c3e8ae735cc307918087d31904235813b0ed61a0c022839106fe47cc9bd846d17de0b14193c067008a158c09390dd20764f3a164c13b1a320fa469083271a4a19ac16443278276346416483270c820fa469085fd0e020e4437f837f047e186c2f2801704ae0b141f48d210bfa08fc37f87010c36179400b825904ae466465b85b702761dac1c8856319b209cc5b98127279e40ec69a432782760c9c68c43e982763464235846d1a522f748cc87a6864f11b45ee42c988d634a211cc13b18d107ae2368bea83d311b45ca413b83d214a409d805d0dfe07ac11c8d2116fe017c164860723ca496460986b70ae6074c25f833103ee1c746838d7704ee0d4466242c9827608e469081eb16fe07a402e8d75097a14943cb879d2182421c89494811aee30ec1a891c2847307ac164823916e50b2609d81e90a5207ac37f93030592181c8f2833124b21ada164c13b03d207ac30793030bd60174164860317c6353c146896519e10b260f4813b03d6183c98183b300ba0b245c4828d19e10b2625e896517221b5c1e78b8a83d704ec19391e5013231cc0f582c918060a2c5ff41eb82760c9c04c81eb18e50b2602e813b03d231cc30782c8864f04ec63981e90a5215c42b184e100ba183c6b583271a560fa48a68c410f520d24668827519e11ea619387a887d301743d29069180e306c1f487a997ca34321f4cbe3065e0fa4301886924050c9e6b5860f03d201746af83270f522454659828b195d245613c827519a91ea63d48c2504ea30a23d4c04523691e9e65b827519b10c9e0f48d6b0c1e14a42b8856309c201743d48327229a1e9c3f18c1f097a34b43468914983f13cc2b583e10a5215c428e805d16850c9e2b583e103d214a42b8856309c235ac3d4851d00ba307c1a48c43064e30ba60fc1e90a5235ac3d4813b0df11ea630781e900ba0d2c1a887a9229a30b41458c288f53183c02e87a883d730dc67c41e998de33840f581e919161b546878c0f8516314a5f2c28b19e107ae0f48c850dba04ec6b1860f1ac6340c68e805d0ac615c4022809909c2359c5f28c0f22820cbc0f593b897cb17ac69943e9808a0cbc0f59361031508e61468cd883d332fc5f28c5d0dd204ec60f81e9047212d47c38c8109862fda11cc2390bd604ec60f81e9238a1ba430b83b300ba158c2b883e917c613a46638d4f97122d6c699c79f17f5331e8918d53198e1e5a1f4c05d0c060d241e78b8904f633421e7c5eb0d1a18cc40390691ef60f3c1e48f8b170508e609d8c1f03d247143748617076601742b185711aea2dfc2f8868d1a661e5c86083e909da353c6a984e917c6180c1a48d6f198a08e438a86391ae619d46bc4d53949e155c040849913e9353e25a84c31f0e304a699c5f100ba2fec8918c13096a3e1a60fcc7300ba185c2f58633100a43040328c1e97cb04ec6b18cbf17ca340e5bd828d19c532fe65f8c6e99eb325c5da4cbf997e338609d8c72997f32fc2f586170276017431988052182019498191c5183d32fe67c813b1a4230de1458cd897cb011468e85eb0c2e01742b18571013213846b38633100e201483490c11f0201946078c37065e38525f1c04f23a904ee09d867d0c6a17f402e87010dfe08fc2f28879060233d209dcbe3070e04ec0948cbf0c420e4433982e917ca314a65fc5fd0e020e4437f837f047e179433c8017058a095a5f2d46504e631325f1c67318fa11cc5e5413b8cf22f8c09d8b8297c717f438086ff008a47cc43480930c6a16da434c39106fe2f8a09dcb730bde04ec4348b8b0da62e42434cb8916e60f8402e856b0ac615c435c8b910dd613845bd851d064f12f42788b4282772dcc02e91e50dca2d6c5bd86e70d9e2dbc5c584f120c5017619388692352142402e813b09ae44746318b5f080a31ba434c05d0276318c5af83fb18b91dae2ba856308ba0af422d44d786fe158c1c685710d6621a4272432798e604ec02e8c63080e2d7a02ec13b07220dfc022832700ba4dec12991a904b2180c3b58d3b1c32385c26b809717c704b416244d780d601a41c3838d03de135c67e476b80ba46a4022937b064e01a4035813b0ed64684096809718ba0fe41fb8d6303de3d723b5ce19197d017619380670276017400f87010dfe08fc3b58e1917c634cc5ef8d3b0bfa33842f24be3864e04ec02e876b1c32007c38086ff047e32fc2fe87ab8c6a17923b5c32700d601745ed90911a061dac03380690f56025c1c3838d17c60ff45f281ef06a51eae3b5832700ba2f6c6f790911a06025c1e0838700d601a41c6846d08e6356430d8c7309ae1eaa3b5c13b064e01745ed8def2122340c04b80671a662f7c3b58d3b19c3186c6704d0387220dfc91d4ce188de350a127c46b17dd017609d839106fe093c04b812d18c633841fc8c5d17b6017416247e78fce2f6a670c13b064e019c0358069003e0e1c38086ff071a08fc6818ce117d1340e63187010dfe08fc63985fd0bca186c2398c7c849f0e1c193806900d6))))) (q (q (q (ReplayFast.packedGroup 6 0xd6e26183d086973ef427e8ea8868f46cc33c82c2868b0d1c1a2432f80d64502196c4c317f60c7c83543278afe4364192c58b0b5908e611c8f171e1a0ffc78043059e060a0476942d985b23a5c27a8f0885b313cc2788e9e85930b2473b84bd1cfd0b2626084bf1df10af62368e5282770a0409d427986da07d2130c55309cd093e84880d917b508e611c8f0f08063bfa11cc41507fa3c0a0f5c57b0b5504ee03282851f2101967ef827d1f65017602980350ff24bca02bd1a90d66142201ac057006a31a202bc7e7000100d601a800123522f6c848850900ba0e441bf806502f6015a032c37f071a1acc19e405d8002142484880350c122f6c1c8837f0ae202645f187fb03de015e91d8096806b000401a805700ba476c0008def1a76188466e82731975017602b8035027600048d48057047e18247da863100b9015e00080350c1208fc41c8b76806b00046f7860907721c0437f80350c4243440008bdb08fa466c8484035800237bc02b803517b607ac30d80651add07ae01a800117b611ac6be80658cb2424202bc631000246a402e8260806b11f40008def0c8200d411c81eb00ae2ddc01a823903d62dfc5b582bd006a07ac000860907721c0437f90d100c907ae11c800117b619041c8837f058a37bc16481eb0c4e093c69d8cdd04ea32ea127c1eb00022f6c320839106fe0b1413c8def0c4e08e423683cc83d700045ed864107220dfc16281eb049e09e600091a900a60ee41c68571047e09e20f5c00117b619041c8837f058a0b240f58d42859300045ed8f3b01b242420f5c64100022f6c1c8837f03d60b1213cc067024e028486c808f212e18ec67d814c83d700045ed909101b23cec0f5423980022f6c320839106fe0b1401a8def23523fcc30d823922ea142406c809702f6135a127c46d049d08e65bb806588d62e1a031cbe30ff5017603e839107260e1c981828d064900d6320847d000237bc01a8ff300af18943414035806a31f42358c62806b00046f786270c3600d2000c065222a00040328ff3006b08e48e1400180ae11f43b5803500ba0e441bf823f000217f47f98d1516ee01148f9937b04f234fc16284390592350c193806285931c0437f861b12d2179213cc0351fe619dc6a5400180020192031c46f17bd000611f800100c609e45c186031f6a098215ec27516cd09e613c8c7907761c0437f823f0c063ed42f2862519de09d46664279847e09e469286031f6a1e9a13cc05d0c16015c2f58633100e41a4419806d008a0eec23e876b047e09e415e86031f6a15ca13cc37f0ac62ee4164846f17d5018e00083bb00ae11f43b5805d0e020e4437f8387047e35bc69082bd0c062ed47da85e519ce10ec66286251ae60ba41698b14800300046398c5d008a0e1c1c6806300da0d6c04a910b03de0d5a031c06300da08fc7da86070c5a41c48ae856b0ae20d24264406380ae10e42f380450c820eec23e876b00ba1c0437f823f0d0618942f2860704f232bc66882d91982361c031879b0b7a203c17e864c85b3334403685630ae2450c5fe84e91c8109e6036861104ea09e46788cd500c6338c0f4c1ef0129018e0f48d868003018c1dd805700ba1c0437f823f16fe2e1c5b985e70c4a0ec421c85e50c0e2e2416c9181100e201483488252176361c1e4800116f630cc2e1830504c309845b343058c4a01e483884ed0a1a1afc5c542d996fe18443068b6717160d2c98142c9824e028486e808f0056059480b41e9a0d2201c8c040638c8219749a08057806a017463480630c82015c0f482c91a7634845bf85ef18a6300467a82d885933fcc5bb91f30ce621a40f58d4283d3015c01a81e91a760b243768d4a859300d467e8035051233720f4c0571fe6339c13991151989015e02b82c903d10bc6034830483d300d463182d903d22e1a16cd15918f90b2602b8c69059200d46a186751a950b2688a8239851a4c1202bc05718a507ae022865d00ba0e442b583871ad23b1c0498cbb17be0bc403482d913be08cc0788ab880af31a4031864100ca015c022806d1e7604ac43490332896095a02bc057051a2dca02bcc6900ca182c03185e70c82017464b81eb051a2d543eb8b890f3e0ec4305805d17f62d6c5f18057097a0f3c5c5827506962d9a0f5c6312605019601a8c6280c700d402e80631a2a34fc3018cdd0cf234ec0f58b77008a0964189828b19fa02641978d4700ca30220f5c6791a7604ee1468cdc80c708fc1dd8ff3027634846b786031f6a339c662827316fe01140368f3b00c609620f4d11516a504ee88a8c5304ea3132032c5eb17f615dc83485bf22f900d611c82c902761dac02e87010dfe08fc01a80650bfa186c2db85e5002e46c412c866b07220dfc16281e9087225a20f4c0170ac633ac0f59199199209cc5c18127260240ec86e406585920cb421c843b00ca35bc15e8bb480cb00d4164832d08761c7403282bd03d1019601a82c9065a10ec032432d806a0fa419682bd176a11b438e8b94865b0fa401a860f19ce2ed42368be9233233141398b7f024e0cb2307c03507d2019638e846d0c1e01745f583cd17aa0a2c5ec834b06922fc45e3918700c91c768cc857300961e5c657828d0e3a2d9a3cbc04b04f609d45b5871d80ce049c0494573974e09d45d143e9859215cc02e83e919cd15ce2b982c902761dac02e80ab0722) (ReplayFast.packedGroup 6 0x181c2f88017003e132404983b9108e19e424b82c31c663e7c2df8fb88c0f16dc00f84c90c0e211c33c93f88c0f0ee42f8cfb107ea3e7a2dbc3bb077216dc2f886790cee1a2a2f8c3b91e2e0fe477845b7877217c42db8f168be317c43398017003e132404a83b90c0e0fd41b686328c0f3ae413e836d1fb917c6264801f077216dc2f88707108e0b0c30347078d0a1bb431983f51d7209f47ee46339eb209f47e84607802e007c26480930256181c7b184731cad181e30382af055a38f2303c017003e132404a83bb07c6518c49745f1802e007c264809307721a0c7fa8f61201a211c24b82af058638ec2dfc43f125116de1fc82811eb10f261e48f9e8b57454426345a39fd2101420d84111fd5167e1fb84031bf5135ea23909889930ee426484d7080a0fdc6d9459d881e381226bc4c909ae0eec1dc84111dd9135e1dd8db489930eec1dc8ef11e020fec6dc43e987760ee430343d1a8d61652193c3a3205d08e62358f2a800308e401d80010afe235a000c0010e223c541dd8f0b064e00ec11c83d1077a0efc2bc858b11f611b42359280864f1c446454001807608e41e883b911ae124c24c896910f232e4490839b20320c9c1c88001191619ec16043278472126443c857f0b7e007c1de83bf099215e4193858b1caa03c447d43d18406235a11cc3bb077208e201dc3bb077201fc01d823987a20fa411c873718c20fd42d543e98776318c1fc83f50e3a31ca11cc3e907a20ef41df84c9047216742d1857884730eec319871d047113261de83bf0b3e16942bc43e987a20eec785861107ee16ac78d43d187d20eec1dc8c5d1dfa3bb462d83fd09923bc201dc03b07720eec776807f0e0e1c7477984031de2101c6d9801f002e3b4404a81ef877207bc1458ee0807701fc383871d003e1dac1fd83f707f23c3c78b8dbb0ede3b9c01d80ab025a084489d87530eb639f43f688430b321c0c18f825e807701fc3b583f90e0e1c7478783f71e2e0fec6dd876f1dce3c94014801f002e0094713803b0f3e17c489d90bd012239f474d81c3027a0f443f6859904be223c4c093950b6e26421e8c4d726d641ac1e845f180fe1c1c38e876b07f2389c7928f0f1db217c415887968be301fc3b583f90e0e1c741fd8dbb1e1e04ac7278ed91e4a389c3cf803b07ee00a400f8017004a2efc39c879b07a21fb42cc849713010f4681584d70e0617c41e8479f887e1e5e33d8f1c8edf007c00b81e88ed701fc1dd87070e3a3c0c785840f1e020eec3778ee305163b4a38ec3bb0e3a3bfc33e8f0a8e3b1c741d7801f002e0fec1fb876b1e2a3c6c6e085110dca3ccc79885f10d1a19cc33c8093012a442c7968f290256070c7508e5500c213f4004476b8e3a0fdc375867d1e191c761dc8efd0cfa3bba383c07f07760ee430886210dd618cc77683fd1de118ce20483f51e0118861dd83b90c423bb41ff8ef28c430fd42058f028c230eec1dc8efd07ea3c2a307c413262d1836014801f002e009423f8485130116de2c085df0bb6174c1de85e1077216dc231869d1a72196449945b7877a0ee41df858109d2118c0a786410b6e4052305d45725dd181e7ed8fd507f23f922f5c23b047a0dd22d5c5ab18ce31a42648f148bcf0e8c11745c3816a487a1f4c5c307d20ee42cf85a518ba316c82245c387723bba264c5a30b3a41121e7c7550f9a131a1e6c3670751097e447809d12c505063a9902b249e084203fc14112f201fc264896f04be0f343f6859708fa0f3c24089688b6f4174382425f80fe0ee477885b70fda1d4c815825f04221c142c094428b6f05042ca8978899305044bc807f0772132477890c309af1d4c815901509861c0a264c14112f201fc1dd83b9079a10e426b88491dda11ac386414180fe491c0a089690afa124c26445778d3a053c6a2414190f201fc10580170772009421a80b508ae038c3ad88430e061a740a0896f0e2238e421c8e3e82830ee41df8f7c80ff05042db896f093e01fc294857712d215544b781ff11562ebc2dec75b16f116de2a7807e84bf0ee41df875320564054381814f0d3a13a203fc1410a5215dc4b481ff12f216543f687532056405410892ef0e061c1401b80ab086e02c44908641087e191c321877d093e128c250896f0aa6215c1d78029003e005c1dc8025115648bc4a586a72376206c8b080950e2a01fc38941418a5215dc4b4885703fe0ebc014801f002e0ee401289730a9225e42ca87ed0ea640ac80a821125de1c0c3828037015610dc05889210c8210fc32386430efa12ec34781410ede25bc3ef800d0a8e22ac917894b2376458404a807f80fe097c6ea45ab8b4e32242df45778b5611f42bb85bd0b7e25e42ca946d0b6e1fb42c0875312de130c80a45bf8b4e166c2d08c8b208916f623e85650b6e25e42d38c888b6f0ee41df859528da1fb434e8753202a053c26184e912dd15de2bb85ab877213242be897926de16522bbc57712f2169c1f4457788fa0ee42cc946d0fda1a743a9902b202a0844382814f015619040ec896f272a2ebc4a588ab06de0c1c19e8397124215ce15890ae8a1b15743c944d7879a514a264c3bd07724b7c22e8641015612fe8798704887312f425f8d4487d30ee477e43cf877a0ee41df858109c24c9422e869d0c8202ac38343cda0561d4c1dc8703202a1a740a784c109ce25ba1e4c3fb1f4d)) (q (ReplayFast.packedGroup 6 0x125c46585872506141c8e088d083bf01fc308807f04ae15143fc935f0b06312c1dc83bf0dc213a40a7800103c601fc12b85290dd618842cc87ef0e9e183444f808703be22561b1891d256a254a3fcc03b00fe095c1dd88e5112a184437783e306ce3b8a03fcb830ff223ec03f860d10ae165c3ae87eb0fda03e4815893b210225a23fcc7f90b1a258c5ad8595214a1fdc331872d12760e8408182ed053624a449047f9840a2d6c193893b00fe198c63e90a5208a160c45746118c221fe2465d23111952f467258f1108e63bfa4b7c0d5057d22be294825712dd227e45792b5113d2e1e925826d050e3e22400c801170e09f414082691ee52e1e5c3826b1bb125a649090b312d1228691888a09743007c5d04bc78e4a1c125dec7b9176b12242cb4ba38bde325a5d0d13b202d2e561ff84191be92e4638885ae9717127c0ad883c9713344c09a4b879ed609bc7ca4b5b96b62e0e00081e292df25bc29c88aa96ef040c8f44b5b96ee2d6c42b4b7f8316087a5bdc59109352d6e5ad8b778cba429a5aacdff16aa381a5adc3bd077211f45ad941f0076121446b432782060c9a5b9c705106e2d9e422870c96b719043828837108a19743864b5587f2384a5a9c3bb1a01265e01d88c093230ac4108498b806a0e441bf82c0930b160c9ad498183a239b24bcc72f171d258e4b188aa9297252c941896e92cb18841dd83b91dde3bfc1fc8f0e92c714cc4b947f987721fe477e4633873618ca465c03b119524ce2038df6925f1edc3f848f191f623fca0388f092530bf41d548eba15a0ea209dc4810b2d019609d8064917716442ab488f8406161482248798db61a2243ac48910e9215e240848512d120e601a91aa90671ae4403c3a10352472a3cfc6b30aa6311a319c0d5209917860ba855310f1097e1dd83bf0a9a163431941e784920bf47a141e38bc2097c0f185e1111e22ec040830104be0d840f383a50f1a1d3c0ef85290f3d17864038991107220cc45d85e110ad20ce01d88eb100e26440f1883290af079c4bc853b010e077a41cc03b11d6201c4c8836125ce20ce4198978900f24a400b8029004a007c30689810b060fa497385d307720efc1d4878b20561c0c382869d0c82201c27480d503024ea2419c25f12c6079c014801f002e0ee4012860d02e626041e18e768bc31d3c3c683a883c70c4c0f385d30bc20f441f4854d12f2264435b89970d4a39fc0f188388bbf00a400b839b0bbd18361de83b90b0a125c06b845c8bbf03549af818b042d0fa62a983d083cf24a41f485630aba47b42c1899112f20f0c0f388bb02b6258c1cc825f0b0a215c0a785df0ba60eec1dc860d042e3bb477780d5080e04b4403865b1bf90fa60f388bb029e20cc0a788570c62079c45d83b9077e21e4274892f0dd21b844bc896306c60fa242bc933002e079c00f809110ad24de100849f18aa2e3a499c1e71176053c4bc82571266258c0ab815b11d626441b183bf0772160c27485df0ba607bc9af89850cb6201c37486e51fc524ce4bc814f007623ac1cc8915130a312c4c883c3042e26142ef85d30772035432d88071de924be1dc83bf0b0650ea494c03b11d520ce4c8815b106524562c280d7043d215e42b879e90f30ee41df93d490af24a40f388bb122a24bc43c8856925f079c97348578de21b941dc8df110ae37a248ac9151b75215e26189910a8a215a494c1e711760eec3cf892910f23812494c1e707761bc448a92e71bd524560f388bb10f3021c4bc48339856258a0f7c585254d079e1e8854d0aa6265c4bc89911066079c43c862103de130c41c86e10ff107be1dc8ef303de3b4243cc3bb07721b9436c883909863a5477684fd1df520ce1e889790a9a265c1dd83b910660f8c776483387a225e42a98991098620cc37286e10c421fe2434c3fb1b7520ce1dd83b91b7a20cc783485792f20f8c4cb483987760ee474e8ef91e0e0fe427e8f210db23cba419c3fb1df11d063a09282904b411c80a481b87c63c2a403c64b126d201624092b48ff30eec785871d07f23c923f3c837250516de97e947c87a30f442db8257129516de000825707720efc4bc803b0f2e235c2db879912de1f5e3f687a9a0564a0a3d3c36107511e7e12b89788f33262c2ca43d1860e0dbc3cb803b0002095c1df897911ae2e84605898b0d3a0f423cbc3bb28c51dbe24785968ed706448094737884e4b8a383d0a30b2501fe03f88d68d170a041348f8286970d2c7d346338356147a2dbc17527a9095e12b870707fa1a2c319871d0b6d18ce12b870708061a2c31983b90cfa3bca383c3b90d160eec776468b84ae0fdc207840907761c74781463384ae0eec78583b91cb5181e72d8f0a8be3162c2dfc57f0b5916de1dd83b90b6e3fac20a8fe68b6f100c1fe8ff089930e8c96b43478aba405a12bc5f10ba6005c2db8259003e132404a860706de16fc12b8035012618cc423812b0ce600b41a3868b04e23b92345cf8508e63962319c017003e132404a85b70b7e174c12c85db06de18cc1fa803507760ee43cc8fdd235609c47bf46338ba6005c2ed8035003e0ee468d8fd1235609c47bb460787723bc42f883f91e2d17c61dd8f008b7f0eec1dc85bf0c0e3e9a2dfc017003e132404983bb07723e9c2f8812b0ce639842398fba8b6f0eec78083b90b6e16fc303cfb707f23e7a2dfc5b70772) (q (ReplayFast.packedGroup 6 0x2fa5efc0a1009200025eed02f17b30ddc10e4bd58bae0dac18385d90b9a24225e1cbdb283a117a5e0c07321092ee622f8bd71d712eb641b8841204e1d64113802fa02a00bc1084ba7893e14025d0c57d092a16ba5cfc1a3035a0fa2000c00120612e76000943c9707000487c4b6f800232b25b5c00127c92da60008ce896c7000467d4b5b8002503a5a9c0011a611aa600086a896a3000499f463b800218ea4cbc001268526160008cfe92e700046694969800234224b2c0012401258e0008bc292a700045b4494b80022eb249dc001178124860008b9c923b00049474909800230d2482c00118451e1e000878691ff000497248fb800241da32ac0010ca923c6000907891cb000488f48d7800249ea465c00118412306000916a915f000486b45e580021792015c001005522ae84185d70865001e00386a6911f04ac763488986d64262441cae101f22aaa42ec0011012011c8c54819893e20f2310c04707b1008e0118621006a303c64a828119a91eae8c883568c23497c41b402398e6322c01186eb1916188430886df0ac615c43d585fb09c220646718cf111122dac66c84bd08222caa40cc03510322dbc13e8b628f571b4c1c3838d0f5609041aa47ab80021bfc38087aa903300d413f82891929184601a837f071a1842011cc730c42322c01a837f071a008c308c6df0675008e645862118e6220c37580690dbe0dfc2b18571004617ec023917507ba13940f0809127fa43ea011c00106fe1bfc40c80350e020e442ba85630cee19f431b86350582116c42e84eb0bca184480b80232825220e64586210da6220a40cc6eb06261b7c40c804306fe158c2b886d3110601a40f0814521f602440c593fd22ea1382444c03519aa324418e8cf091070e341c38356903300d440c8c95194e0c7c5fc485d95da24647af8d369033432c18e83211805184601a861119222e9c1598cea8f3301ac8a147978cea0bb2310c62118a5099e03585cd04cd184601a87970c22328a3cbc2af055a2ee2310c62118e60a0401a8c488c431bb4645461185622e7a306c5570dd213a22f0c36312f1176e253854309c1174e64e902919610306000839f05360c1c8208d4d04120df49ac802b281a0302286c38906f60ce21f4c001018e45ea1e8c001019e20621ddce931b62071473a43b98002180c5e0411b8002046c01643af8026442212fd44104be36ec1398ec884bf0a3413a8dac83c70d8417e83ac807748c481290b480670da48e0401f86be4eea00bc3010759000600b87eb003e00040f180330076235c2f085950f3214a43cb4017877600cc00081e3108a1c2c35c9027002e404c0c89319044e0804386801f12e613d412bc4fb021311c48ca4017802e23ec00fc0170066095c2a68553003e04243f5825f1212265c00b89050c1a0ee447f425f806604243f588450e161c343f6902b204e070c1d78201044e404c03087030e0a1a342f68471001213ec3e1425b86da4eea084c03304ae154c2a680010f32078a012c2ff0755007e00081e3090a096c12f803304ae153400b89090776007c012810907c6392212fc0170066095c2a989050a9a242424f800103c614a42cc87eb108a1c343f683bb0b1e11c423983b90f864b8c47f8b51111e230212dc00103c6095c29485990fd600cc2a9854d204e00040f182270402211438692c908e2220c9588888802f005c1f4803283db12248584029874206a41b491ca802f00cc0f6825f0002078c0d492db074200a400f80170f320db43f5884511961c2c08186b92396063404981f083db00cc1e880330f2600040f185290b2a1fb4815850d0c221bbc37086eb12ca217431090b10fee1cb42ae81ed17c21e9c17e891c83db157400081e30a5216543f6902b0a1a184437786eb0daa2d4c4b286e110ba07b42e980170936406c12d9101217a517c5d041ed806608142ed85d3003e005c1bc8793035215741ac901703da46ac880485d800200cc232903b253e302c2ae8381205e04a424d450d8066252c286903a8773127c1dd83b907860f8c688927e8f9b040c96d47b58f9a1ed2019cb8300762174294825711ae21742948033130a22bc42e40338066217435988ae80671a7401948758f120ea2019c85d0a52095c45587031082210c3dc872d0066165c1d4836310e92176019889f10ba237e2ca88d18fee1cb41e648a185fe42ba44fc301215d225692f87ea90af23ac2ca4853a30a1fb23fcc103074641d238ec3630751177e1b591468a0f198c85243bf8746484a1dec72d03bf0e7c1d4835f26e501fe96290af05aa4292019c00103c601fc12b80330c1a215c29485930fd62114308871d12ca19ec0ef889f0c6622820efc07f0002078c0ef82570aae00cc30688570a52164c3f588450e161c343f6902b09da0efc1de8613075e1c0c382868d0c7217b435f9231104e214c89343bf8002078c03f82570066183442b85290b261fdc39685df112a0ea21dec07f0002078c12b81df0aae00cc30688570e3a2d4c29485930fd6211438586b9204e080c1dd83bf077a157429383270322404c82088f0877b01fc00081e304ae077c2ab80330c1a215c38e8b530c221bbc29485930fd6211438586b904060ef428391c0806700040f1803b03be01fc12b85570a520eec1de83b911be18442ca86ef0daa1bac3f587ed006625945a988452056) (ReplayFast.packedGroup 6 0xb368f38bdb0f3d091618681a321dd090e06c91e083331844382401590562194121823f002a37141619021073606640558891048a51640ff80ab048208fc10887510eb6210c3818317063a1e041668eb0848b21fc2bb40159056219400a8377048608fc15f80ab0c82091417c830110d90916121823f116a12fc44840158c82090c11f8245116a224443f82cf128612fc05582bf072e0052167c243047e22d416742458c82196412282d307360b3a122c2450486007449e802310aa0e541cd88c68aef00544a142cf912207fc3208241047e1c14975883710820d7c3ac8577202a066418a831b0f020b341678f410cda3cf242ac86d016a12fa169c641003a413c1208c4d19160b4c33688d2905721941208243047e0c0441588a310c20e8c174865d0e1a21443968855075120ae11f8243116a32fc45188bd274621243c5870b07521ae41af882a916b0e6c4b748a3848208fc45188a706ee0d7c138827d1b8a200433b8f4090cb0c0417c8865122232fc476839f1145229e66a83a89147090412182e925ea0b9a44cc22705aa1c3242ac27d04e23ac23b5c4b3240d175626690ce8b970e7c1ae42d78cde0baa11ac0f11a4506361b69370804f1a8c35085ca802b22440cc8241002a009c11f818d0386055c8a781851cde09a4738418d8baa06640c68891047e08d416b8c790f161e9a16bc545094e0054013835f06da0ea4663818511321e2434e93290aba2f4a11ac199112217549c881ff0482090c122823f0e161c3435c87a70f121e2c813875320564dac80a821126ce1c0c3828319015608d43c0836d05560d541ac882b1e6e0ddc0c882bf05ae404c55445d5833222444c383a118d208d42ea86b927221c2a2eac241048a4b0c1aa42358f161e443a987b9245e22d42ca8531114d06660c684b510fe22444af85d50fd61fb43fb9027108a1d4c815872d202a1c0c0a7869d0ed625640cc88a3171e23d41d08241048a1c2c1d486b906be0d520ccc855046a070c4c388f5044e404c0308199005d175625a89470baa1a746a288db0e05251e1208015004e053c0c2901506da261c3a88c5311ea409c42289591233404c473c5950bc713d438545d58baa178c10845d58baa178e3a890270bc61dae63484a70a8a4ca436488f50aba1dac29045d5896a405446d85d50e09236e42a8241046a20dc81388db03860db44c38c5311ea2564113901300c206645d648db906e409c42188a31832256463488f51932071c80945d58baa178e2f18958916314c42ca45e38b2a14c44a345d5a70616044a7843d0b2d06362ea85e30d6e22444738027002a063445889551232236c45190150ea61fb463149199232261c47a4919848208fc3f483a907560d7c138827d05fa3cfc74289190982334a458d39512d622c24c3c241048a0db45b648b1a72622c24b5d39504820db44c6936b0fda314c4c385950a6225aa4c6c3a9047e31e43c548e790fe22444af9395131923861d0932e91a7090c1228c7b18fa0e522bbc3970aed23361a086e90671230e36e86d1067d15de122823f067615dc19c489191c2224443f88e7118614f446948c3848608fc2ca90af178e1fdc46186410e5a408438e88cc99ab1e24813884519812ede1f18fec97571c445d548c385fa230a470c8e110fe239a470c24106da314c470824516da22f45db81911b9a14c44694bb7848209141a990ef06ee231c66a8bb724a13356120824521de0d6446386b928f20bd46e288c299a7090412285951b9a1fb40c8902b06a61c141bb86411b8933462958ccd85fa42ba62dcc5b1c52332662a8e1d055e387a663d2730751331679a8bae9983089c9a8870c997f090412183a31965329e32092ea98c714e42ca4bbd977a1e4246dc8db194e22c246dcc6311b6255265dc8450f020b3c3864cb78cba1a12659c10305cd32c679c82751ec132be7aa8f97055a38da656c4970271329e45181611121328e378826c91b7055c46d4c9785ea336a64ac7110be1324677b8eed191311cc723487f8e223212136c87f266a3b241368eba990b090411f8ec11d9a09a476f4c8181e2395263cc75320564dac9b38eb490570904122882a98df0644906835898d3090412283a1037a1b241ae4c67a50640f438e45a98af6153c2d44c6382b2056c46641db832e076a630cc6118c63a3c2068e8898c70fec2008e8a98c3366c6cc83f51b39314e0d89138988f311c6294c5b98aa3af41568eda98ab0acc1588eb298a7090411f8c499d6a3b141348ece988f090411f940b1d8524ee176893b05cd310e04e89f89883167c6fa4c3f85da4d244c240e38032003c071472f8e5e404a61dc79f2122479a61bc3072521308600c800f184130d61838369067930ce05a94588ab3110c2ac84c6985f0e8c40b45998a6212442cc4c2d832e14cc6e64c298746040c1154c2587460002611c1910cba457a610c58b0c7603fc1164c1f8c224a0a281c6b90a05306e25781b50a410086010801b170530662998594982f0f8c20f4c0fa4ce0eaa603c0b322360842392c72525050ee614d907505ce41341dc82be98070dbc0fa4c0187c61402412c82507512ffe3a9902b27052ff62728c1909c12fe62c5823097e3198c8534bef85f649da5f5d027202500062c58817000208ba0edc1db20252fa63a9902b202a410c3814be58d9206c498c4be38562)))) (q (q (ReplayFast.packedGroup 6 0x492c7a0827b1ed107a691f92828243433c2bc411d8b16124c5c84119a04e211463790128133129c2a1852080c71aa40314089809e139a03cc25f0dda3b7c6e082731d99018e2c188f12651017e343863d0d11016e388922280b30d3c1a68394807304f4030871280633b740188f2300c63bec01c84131b7e0fe4784806d081e016478c403f868e08ba01cc0311e4600e42f48dbe807300c479180391d7e0a0476e4039807e00e4765806b00623c8c03180451dba0a2c2688ee91e3202648da832f05b2139c16485231685016614084d1008a3afa01fc039047100f618692a0807300c479182751db900c60188ecb0a2e016478c86f1007a36fc02c8f19238a3a7c02d8e81027a018c77d803f00723ba40e3832d1835016e01e8dbf00b23c648e2803100b501660188ecb007a36fc3a68f090c3217f4189803900c63bec02c80691d3e45343d28743227e3a0402dd1d706b1016601e8dbf0bfa01140188ecb012a0dbc76e82711dd100e601e8dbf00c63bec01c8f1907ee1d347844039807a36fc01c8ebf008a0164784806d0c3e517404a4059807a36fc01c8ebf008a018c77d83f51e2619cc4478524807b00c463d4039857a00c676e80311d7e00e46344031806200e46df8c831dba047408c8e2b1ca6012c03888bc806300f401c8dbf00c63bec1dc8e81007e3b7402f8e5300b200c43d0873301120a242088c4c80633b7402d8be5007236fc1dc8e8100c63bec64185ef00623c643728f2f06b62fec13f843f07f63afc7158f09009601e445e405f807a00e46df80631df60ee4740803f239e3c241fd805f01121cc48348bfb1e5e1b7c799405b9e2600e4090805b107104867898dbf02423b7202dc0391b7e0d2474f805b00c63bec206803d07723a0401f80890e6241a45fd8c78807b00e46df83b91d0207440e2862c8073018c77d83b91d0200fc641887f1d7e07a4715853f1ca600f476e8e531c563c4c0318efb08760ab45df81350e7209f43cd8ee90072459c2048f18807b018c77d803f0cf23c9c21f82b31dba2efc01e873b1e12204c8ac91451e5500f615980631df610fc01f8829177e0fdc39d8f190ed21b9401e8f2e8a7f07a471580631df6320c43f8ebf0bea01ac1dc8e8123323b747958bad1e26473c33c8f091e4e10fc5d1914507ee204c78c908f0dca0d6c79741e980d6010442381e9024e45b20f4ce53008201ac7898799174e3a7c03080631df6320c43f8ebf0bea01ac1dc8e8107c20fd43a38f1903d214fa3a3c2d90e8d14fe641887f0a7e3afa3cccc8310fe3afc1a4853f9dd209f476e452598fa394a1dccbd90a4a36fc1dc84ed21e20b641a48c528a4b0ee4276879920ae3c6427582d887730ee464580631df60d2474f85250f3a421c37886e71e323cbc20881cd097a14fa292c0631df61bc43738f190a4a3cba645c32f1b7d31e63738f2e87730ee441ccc531b7d0ee6275806b17020e7c8e0835700860904035830d00562e04641887f1d7e1e6478c80631df645b407e83b910720f841fb8523165a092457d4c539dd20a2476e48c780a245ca316cc8f1dd117a61468edc8a2f314c75f42bd98a63b2a031c0631db908e688a8eca80c708e47918c991d7e014c63c82bd1ca6019c03184d18516231a031c23918f2326475f860900a6142484884d100c6426c12c44d199323afc28484b50c5a3c2411c8f231e32100c15e8e5318f2019c304805309a23cbc2f486f9236a096404a8e9f0626070c28b462d98f208e479183ef0c5a322a63ccc791b7d0af615e8ebf193308e41408f22991f0d2474f4839a22a3c2215ec60900a6320c63c8dbf191e01ac02e82bd1071323e11c8f23191709d47654c7984720a3479142bd9e12189c63e42399dba08e4784874d1b7e474c63c42398472394c15e8c8b1e250af611c82bc903f203c40f4c8b8ce631f62398f2a847308e403380711b7e31ee76582731db908e611c8bd99e321bac79948c783d23ba211ccedd04723afc5ec8dbf1906231c63cc2731d952f662948053012a17f4763850906de1d347848bd91e5619c435986f684733b7411c8f1304fe36fc023888e8473314c7658edd04fe36fc3a6919904723c22634c27f1b7d31366268ee898a709a476e4c4d8de23c6260dc6e51e5d2f9633c8f2697b311ac2398f130256394a5d6c46b174f42347844b9d8d860c3c1ab4b75801e4212224c64b0891265e37b85110df9263624990ea930f129c97444cd845a08ac2ae8bd888a30f6c1ee8451089613342bc496f808a471a031c09900c525ae9418a6a92d3081c46b837c92cb0d9c9a5495f858625668d4845e80cb019475c43b9873e0de4186830f11ae0ee24aac19122bd253e5f28947a22a228a4a1c9430752073c0ea912092871e243c590270ea6404c0e49014927b1c743c48791204e21143dc8911844e24269ab859691eb3a1c0e28dec91db125c6ae486586d6219246dcb9924a5234e2958ba686b700fc1ad459f880a167a307c40b0c1d231e01a91d8917b00d48d648a386da314a178c04305e122462c68c1a8043004c01045db8af6176a01ec321007915de1c1857690ff00d48d945fd8bfa4dd2329c653193521b61cf890890cb0e7c4cb42c7a8220b1a430c399173921561b589649057154c5ba479f86de490a2bbc39112d112fe187869a863b4eec3c442d382ea3392167c29b191d) (ReplayFast.packedGroup 6 0x22ca192c3250bc714a49234325a50a15fc24c92b308920c942f1897f041e23f22f1c57f0932035c0f787110a834aec5d0432589322efa08bc117064a1c442a4854f16e90c962be811d022e152408b85290aaa0c9442d8863041e221a192c1170aaa1c442498541064a30844b845418a520edc1da83250402083c3be875f17a90c961d988f91136020c2438fff216e383208bc541022e1c4419284930b6116fe2f18b2a864b11244b3887d115a25fc192857b12f614b460d43258892259c388879d184223f208bc449022e16243888bab0b7e236208bc4490a820c942c48bab10fa23f408b8b50864b16243888bab115a0c940d5855f0a42147c31488308a83217c2c584490e222eac4b38ba312fe150429d898712f51506224887d12ce020c0e18540974711242c58bab10fa259c0418711038614d42a0485f88922e8c43b887d10c62eac2c4885f110d2e8e2248ba3131a259a5d1c1c30892020c2438b5111fa124c5d58ba30b1214d4483454187620ecc2a04ba387620ecc5d14c25804615e2610c48716a12e8e7048ffb17463fba60dc3b107663c047788bdf87d642142e6800f07b52e361ed85da970f01dc841486fa152478ca3745419c223fdc5d190028893150425a8b87089221bc23e8499183623e45ef8863171a22fa60dc3b707660ed4100877d0f7e2eb442d80f108ed2eb61da83b704021e0c42087030efa1d7c3c885c70b722e3c38e894b224a1a9a437cbad21d5217e29a820e88932e1c2a0885f256e41f405583b110de23e4477847f089121be1d883b7076a08043c187c510821edc859844308fe247a42fc85f183621ba5fdc35f22b5217e5d688bf11aa491c10083b5076e1f143db877d0ebe1e0c3c883b110be1234612486f876e0ed40ff8bdf174e2cac3c1877d0ab60d7c0c8884f10821e443af875b0e1a1c2c38183ab044e115c80a86b905aa0c7c43791c110e52f56650889a971b2e1c2a0848d171a2d4444d4b8d81061c440898b8d18960edc5bc87670e5a328438e88f6971b0ec41d98d491a5e2e8c5c646298c520d0a5c3c58b0a8215ec5d692a491bb0edc1da8b868e870e6c80c80c9202e036c3a145418a822eb421a871107620ecc7fb900307b20f5c00791bc8b870ec41db92830d4a43222a0c54111ba170c296853b1836162c5d687110be216b42af8c2117aa221c5fd885a9843224c4718bfba5b206ac5f2d1070a3e1b141a145c3983621dc3888bad0be216c446a847d0b8523762a08bad11ba491c44048dd92da2eb45ea8c9511b915065f28541120625b45d6924717f515065d68c21248e1502612c227088604541d54541876a0edc61282010f861ec42bf8bad0b220ec438885b1244611f422180ab2032310c296852f0a81310e4438cb9125930962bf88f90a5a1c44911890698432eb460d8c21184a2f7e5ef88f8984b07fc1db83b50f862cac3a8819126ca40545d7845710e6053c601885a98430edc1da88bf10be08043be875f1941306e5d6924697f722042468b5181e22d425f2c711175a3c6a5efcbd510c52f66471820f11252e7e45f8b9f11352f5624685c2977f1c445a94bad8a9e152421a871116eb0ec41d98f0b16ea3bf25d3c201076e0ed495583a89747011c48ec06d0121083e48e820f171d2dd65ba83d8879f14ec1e74b9f92060f3e1d883b702b20f3c5d74b91860e4a325c3d22724612dae859864b16c720fc3db844696b715f408e4b538b1615fc2d745c387620ed42e1845696a30ecc1da9035044d261610083b7076a14bc3be8984965708041db83b50ab61d9c80949858fa624722a0c201076e0ed43be854112d721243af8969a76e1c2a2a0c201076e0ed43be85411295258e27a94789297171c2e088490d7e1c2a08bc201076e0ed42ad87670eb6089c08b8210924347fc3e247c7a44a1f1a48ec3b70766065c28049058b1a4932345c68b1961012e14d8379061a0b04826804b005523fe47f8ff907f6401247fc413080e3fb247dc583069e13a2478c96b14c9235e8138845113122f63b7906708ad223e1da83b70ef921fe94188410f72318a436d447262521961e89183015121860b283d090bb162c42ac63b045d114e22994109073349c108482d89122fc213bcde704ee3dc2414c4f509e23ab240acc43165d204e0158185031603249ec47db809e4dea3d2c39b04391e8608182ea8f3b155419245418a821f6c416479b8f361e745078161149d1e760ab815b152d1e6e5458a4302b22caa093c69b21b6157c2b7846107bd018e0939300802b00540314799802a25a23c3c01517bd1da600a8c208e8f00545cf4743802a3092000c01500011cf600a8bd48e77005442e40c1802a03021e8c01507a10fa600a83e88e7300544304733802a2daa398c01516c51c4e00a8b5a8d5300545a94655802a1aa231dc01516a118b600a863a8c33005443245f5802a26122f7c01510a917a600a89628bcb00544a5453f802a2472292c01510d9145e00a890489a300543c343cb802a0f2a21dc01511fd0ee600a88fa86b7005432a434f802a23c21a6c01511ad0d1e00a8920848300542f2402b802a00aa11fc6412021005600a823f1909005600a8c46847f090411f86ed217d0cbe10b821906ee0cb62ae822e802b0bf400a42d989e23eba164c73d10290af61cc93fc856f443c10b4275a166192c15b4239970e)) (q (ReplayFast.packedGroup 6 0x26542c992dd12191d2608b83630f2622e22c9c117132a164c3a48789106e0eac1008117076e00ec4a2877513062de485987050ece24d43208ca10c6622323bac117059e0bf449a474986be045c81390b5277625122c9c11725ba2e9c48645018f8624d43d887b4898b192c49a4447894e151497443df87660ed423a4373835615340b98c02868312bc0da816b22dd0b4e08b88e9109622fc0ce88e310ae0d7c1698893130a2e4446742d38b1a1e4a15cc66324621f0423d420f87660ed423b419d822e0674474884b022e0674474820f0f221ee42ca420f833a22fc10783410d7206a41b683a123961e9c467419d841e0b4c26283df0572067443e848107620ed42c992b50fda0dcc433419d838606721b9c7b307364a8c221419d801600141db85b90b8a0ecc1da884b114216543f587ed20da1f4481590af0a021c140ce8749101a1934247892f022a11da15cc11707620edc1da888d13061dd449a864b016e0bfc22387bb0f6e1ddc15c83730f891dd608b907d131e045c2e1809d12c117761d883b516c61c121efc17302ea045c1ef817502e20ec41db83b5232a0f6462c43df87be263a262c2d3041e131483e821b256e0de41bb80cf0186131c055811707620edc1da85dd1306243449a82010c961f0c3d884468bbb212c3f244ff834606b41e844c78aa22efc316822a898b083c16984ff098a05940b8814f07620edc1da8775098e1f243e787d10f6e1f4c05580d50bba23f43da88ee8bbb045c3f285dd13051f4e0b28171022e1f4c5ec890c8fa705cc0b28171029e0ecc4698191110213365df84cc8eeb2f6448144c5822e0edc1d984c5131e240c4bd87e5042e0cbc1cd8191125614043ea90b2898b045c3e98983121a177408b83b1076e4a7c10b896107361a9449a84c5218e4a5a2eec11707620ed405580cf0186035431689351852192c4a284470eea17723e9c3b707661f9494f82170736246c3e9850103220cbc2e188f692370ec41db87cb2056131435289512166246a3f2c0ab019e030c06a8c1b0c5a30a43f28927127e308614b866305ea244e9e590368fcb0ec45b589130fca48a49184b6b87620ed45b54c1b87620ed44778b6b11f913fe169820f0402045c1d883b7076a13fc94f8b9901561f0c3d8884b126a1ed44c144ff8402212c08b898f09fe2582169c20f022e16141698b9301ae40ec0f793b502ca248460d890d131e258410084fe9837053c4258880924308741bb8bbf04562f740d389210c592f6696d8bbf96d203ec0154881876e240c41e88f685a7083c5df884b11020b4c5df8bd9174222844774ba182ea2e825ecc17510c62e8610d93b5174122065ec888108ca170c4394bd9977e2f6480d88a112552f665df901b08ca16542e187f712361cb40124bbf822e22345df890d04022f644c784ff08ca25825ecc11705a624d45eac2ff20f52efe08b8465276a25842e1898f02ea086c5d0d2b706f2032c2a8862d00560ddc2a987efa0de08aa3e3c3a30bea08aa27fc3b1076e0ed435287c6841f083c44983b707662e8435c84ff0e4e1fbc08b859511712e96076847a9743045c45c83b1076e0ecc5d088b30b8622941cc836b174a064446987d30f96131c262814f0d3a49e25d2c307022e22e41ab83a11747212c44d4ba1822e22e462588a5173f0d8442b4b7596d20e842c1822b205e06cc2b483d110ca11225b4c0ff25a1212e1db83b5040246521a0c3b7076613fc393884a841f13b4107834107620edc1da919510ae2dd462c8c6b038e13645f9498586c6215a497c3b1076a123c2ca892f08851ed632584468683083c1d983b70a021c9c3f78594841f0d0408b88e9041e263a224c34f2269083e08b8449041e2432224c1170b0611241d087b5111a07bc0bf816d064a08ac81792d10c7624862b48864864b03fc19247b5822e312c4b083a106c6112480d8935076e0ecc1da8ba50f1241b43e88501032208ac0768d6112ed112608b8c4b12c2160c4c187b5089222323dac117189625849af893506c612e682490b28893120c08b83b1076a32e438e89350f161e943d984488683045c4c28ba111d224345d18341124222321a0c117177e260c25c855d0ac60d041efc5c312c10d0625a83df07620edc1cc942121c61ed43e484c7029e0d0410b83810712030c9878b688f6b13b45cf44b9822e0ec41db83b517c224d432584b912c20e64615821d029e02ac26387b5088d2efe08b8921111a4ff41cc8b8b12c1248625a84ed022e0ec41db8b75013a24844b087c902b6131a5d1c4ed096a045c1d885571de12e865d084b509da2dd25d0c3b7076a46525cfc92116eb045c2ab8c6a92cf0e841b591ca92430edc1da87c291b31c443ce485f876e0ecc1da80f11241178e386846f044d12561d883b50883110485944498156110a1e7c465189622ca192c0fb069e07ba04cc5890131045e08b927d022e125424c8325079e15f495984490bc62dd442f84b5173d217e2248499079e15f4959832516ea4a14481444996b60f3e24c83250892259c46c885f11fa162c0f583cf12f507ae2a781ea90bf0c94224885f11b12dd65ec885f84020edc1da87c3175a1d445d74495822e112445684950afa0c9444981ff076e0ed408e889b0f861df43a8875f04224af4113432588920edc19288ad03de4ff40a78399114a491c294854f107a) (q (ReplayFast.packedGroup 6 0x2654296897681bb001408b819d041e22e406e810b1219083e08b80050302263c06e890d04020edc1da820f12c249b4941420f822e0014474819d0a52164c04e888c82170ed41db82010efa1d7c80981cf174d037608b800511d20374085821922a6085c2ae898307360e6449a896116d61d2405b888d064e325c4a2410b822e001447480dd0302263c0ce814f042a0ddc1c1821d0aba1584085896102e605ac0be88b9041e14bc1148995015210ea10ac14f022e00140c0898f11d203740858961073205cc0b5817d043a22e42ae902f07622efc44640dd822e001406e88b9000a045c47483b1111a035c190420f857208b206ec117000a23a406e8215207625840a781810216263a06ec117000a06044c788e9033a14a410789830b0a0374065901718560de41bb89610216056c45c862d26120eca107c005022e23a40558181131e0674294820f0abe15745b5893501aa036c064888d076222e4316832d045a0e040a685dc8763045c0028181131e02746338960841f001408b88e907620ed480b8c2b0736258449a86a50c962d8c94b4181822e001447485830302083c446821903de0c862628982841f045c00288e90302083c486819d0a520c8445c821b06f20ddc1cd92b70aa224d465c898307674ed406582a90c5a1fba190c005022e06741d9832113290ece08b8005041e24340ce8529130d084e0d682a8841f0804002811711d20ecc1e788b904264adc107888c879f001408b83b704020ecc4c18b790e5a23a4625871d12c10ece0c08005022e23a41d981ef11190ece5a88117000a121c4bb42138402045c4c1848310bd083e0558117000a23a41d883b7076a035c06a85011305060608b8005030224344748175117212d45d64181822e0014474820f042606040ba817f02da0ae49688b750552204c4468983197224d215cc11707660ed407685f505722512169c21302fe0b4c3c385e900e62412107c117000a0674294820f121a0f3c4c38994879f045c00288e902ea22e40ce83218a6a25da18dc58d087608ca107c117000a23a40ba88b9041e260c0c0896106c60674294871d0bc21e244ca9027216a2514650872f044e22340c880ed092e44dc9aa813300da0d3a107c117000a23a42c1820f0c961e9449a420f822e0014474818112c205d445c80eba4ce1c72002c00501d6121446a40eb800a0c8447185970fd641b410780ed108a0c6c00283b7076a48c43e188c9040203ac45f43218b2e1fac83683df0cba083c0768845000a0c6c0ce83b309da0c8410088bf24621c2c46486b909ea06a4828826504c641c46184321911e1fb218dc0051126067429e88d48553032c06e802a82170ec41db86a52506431c2654005833a0ec400282a90a560c6c1e785bf0eea25ec2d58c4b20fa05d40858951124e31645f982ff17ae35541908c448eeb0aa41e785310eea41f495b80ab16d6247a3bac2a90a6214ac4b645ab92f623f443e84c784364adc1bc8377019e030c26343cf8a6614c4454431b855214cc29585310eea16ac1e7877712da22a480d83b118b22f5c622817517e621dc48f894906360c8417f926a8eef042c43b4775855216fc29888f88b7f0edc1da8201244e16fa2d5c8a906e707bc06b8585276a059449042a986e60aa444388b70b5626243ba8b9312fd0dce08582a906e626242d5c53712e10dce45b83b118b2312c83e895b125a2f5c1248c44855314f44b8410b876e0ed43e187eb1769001615483b7076a001410d907d256e355c1bb80ab0d3a4b5c381883710821f0c3dc82011836035c5da8862800b0aa40ce8529000a16ac0d592d725b20cbc1bb83a306e61ddc039810b014208742af91070d721c2c424884f20561ee49418bb510e51dde1db83b3076a148c35c870b1092317c3be45dd814207cc8378041005516ae29b85290b5640ec2ae855f11f20edc1da82010efa21243af8bce8b5716ac10088f88b570edc1da87c3106e4a0c4a4459382e646dc94f83d1035e022c0f9449586da07ea197c32f25b205c40b28bbe800b0014154400b890a165a002c1c309da002c00292dd12062cac24a882f227a067a272c663269512561db83b504021df44a542a9833a14a4154853d0a72125496e8bad120512561db83b5092a08043e1877d0fd621243af8910892b129c2c184950f121e2c422902b0e161c0c35c869d09ca05fc47c84a70b1a4ef41698c1508751256625871d12910b4e2c684a70b06080c116902f17ba10ec1c3914a8553067415488ad0b260b4c44e864b09290b4e0ce82d310b64d7c45985371151164e154848111590aa6169885b20364ff444e8399114a0aa496e889a85530edc1da82010f861e2441b83a907561c0c382831705521e12169c529076e0ed424485970fd61f0c6438c650cfa51a20cec19d05a6164c2d588df0bba4b745d145dd876e0ed48ca854d18d5170e1cd9248865f06ac96b92d9065e0e041bb80ff202e4fd41e845ab8bba25fc2d5895b0b8626245e3864b125a0e6c10d8985116d1dd683e92b701562dac49645ab8b2a1fb481587030d3a16ac62589888b570e642d5814f10ae0d7c93c45dd87620ecc2ee88b70eea221c2ca87f10f5e4fb44b84775a7fa0e644c2895a8bbb212c483846512b6170c5d089888b570ec41db85ab0b29164e169819d0b25131608b80ab01aa13142ee4593822e) (ReplayFast.packedGroup 6 0xe6c40f803f0f8e17d4316931f205d00fe0d08165007d02b60568301023902b63f280ac853305e40fa40ad823a2084056907b15bd02b6410882f0fbe04744c982cb013a0eac59d87890f1621143a9902b0e1a4a0c330865f169e115c55381ff180e084480a8703015a0c6401382990f01115e83e821b256e2c241bc8cb90aa22d349da845690b706a43c993b510971f1c2b3816522c920be4109277164d20860f6811c903f0e6c9e94039807244ba38fc71f0f9d203e3a99022901b03c40798abe8fe30c0483d47ef860247223f2c7111dbd1f8e2f686a78d4e20843e247e18dfe427a3efc3ad023a1f7638883011dbd1f5634687d38d7e1f8c3e247438afe1d0a3e8c64d0073203c3e84003800600e2013c003004d00be001802e82bb000c0ae400d80060032391c0030e45002600180088fa3000c3ee47cf80061f823e4c003224d1f1600187de8e2b000c38a471f80061c7a3ddc29d0c751d8e1d182050cb20e5c14d8c27237632d44c580df0a2e353461f45018c621bca255c1cd1d41038632c80e12071120e8f190a91005110e1cd85c8875b04743b187bb14be027459d87c5075a4e4c55343ad813a2cec1b1844316120bfc1d68789108a4d2c385865f0cc2000c04e8b3b06c60bfc1d6878b2056264c07587030c921a842804443813a2cec1b18c67169e0e8c1cd829b059e2eec5a68483084e03ac9a5871d0c8219743c5904d187e1ecc81580ab0192006c25584430e060f0434e88fa8f8b1eec593811d14be1f142438b468f8b027459d836305f603cc3958083168d1f06528853714b51eee08e84890eee047230bc6610e12185c23a47b585fe42c23c2c4890eef0c04858477588f21f049184763823a1d8c52f8adf013a2cec1b185d326961cbc38e8b270cba06443c4878f073e409c422876d044e1c2c07686b920a20974180808105220924584829b27351d9e897881f0d4d1d8e08e8811144a0c041b38965181e42c476f8ecf0cba190423e86ed0d051d2617f81ec8bc70c048f540ef81de0bec69e45df86ce336a2eec3a3185e08bc0d085f48b9315fc8fc9017009202822e3c711242d17161cc91f90afe30ac0be80a18742217405088168b830e8c0d4836d173a09941ab84398a7e012a18fc663090248b2118c481031f109c85a80f90cc61d8a08ec18f13960c7c5028439137615fc08e89d90736406480b80db01920e84000411d8b8226a40c789cb063e28142c583cf13ca30bc1188105023917060c789cb063e281421c89bb0b5715fc46c411d831e272c18f8a05087226ec2bf873913de1c743c5902b216604744fe4439831e272c18f8a050b161c442d589a90aaa12c45d58f1b140210e49ca8efd13de0dbca1345ab8b5627640c789cb040a4e4c4f785c10bde27922e0c5ab13b24e4c4f785bf872e48c4331884926960d7c90245ab863e281430589fd0afa063c4e584930b5626a42aa90de8b570c7c502860b13fa063c4e5858b0b5628042dcc54f175516ae1b38cc488af1f1c065862c879f48c417a901e863f000c18f8885079e276422b89e5059e27f409d84810fd61fb485388452056197c330870b0e061c1434685ed0a03449c6b244578ab6115a1e7c2fd079e42c2262cbc7047e429218fc50113b226ec26289e5063e0f3c2cb431f8fda1fdc3a9902b0e5a416c80a870307520e5c18f89ee8ab712045f8450193760f3c85885970fda06763a9902b0339132ea188594898b198c1e790a688af406c4fe43dfa166419409d43cf890a27da1dbd2ef076b419c09d42b985ea345a0c7c18f007627920c7c18f05720bf44ec43b38d3a1be215cc18f057227bc14d839f07634e6c196c7890f4d0c8614d839f20824bdc65a898b04ca14fa15cc2b9040617ba15cc9bb05fa276414d82b913de4e44386865d0642416c9b5837707524e6c3c443218ebe089c076839f05d90ae61cb905b10921d7c3c582298e16404c1d486b903220d7c8e042158ea220dc0cec9910e09063e0c7819d042a083c3888a04842b083c50283ab0f122114386865d204e089c3c5902b042a0e6c607864126fe1a0210ac9d9216627f423784931e29083e1d58789108a1c34813822708de42c20cec18f13de22144dd83ab0f12409c4229013044e1c2c38680610c26000c1d5878b0ea635546078211202a18e404d815d004d063e1d58789023f0e7c18385de81bb21142f1400786ee451a002c7510fd620dc108924f0b2d000e06e8005076e0ed497187ed0b2e07fc3c18841033a1d6c3c585c90b8e000c2e085b90b8a0ea480a82110756047c3818705249e063c18f8991000d067600281ff076e0ed42ad41818dea18dc25f8240822f195437a863726f20902085c6c50d82090206ec117000a07fc1db83b50f06213c38680dd0cc6251206ec11701ba24341da83b7000a07fc3e187890ea2042c4c18211075202ac1b08961013a223408184970269037608b800503fe0ed41db8783109e1c2c35c855b0ece1f0c3c483a901ba404c1af8945032247041b089608217045c00281ff076e0ed43e187510f1220dc38187052166190449a810b121a0ea406e8211202a2514055831f23762582085c117000a0ed41db81ff0f861d4422b888d106e42cc49a8783109e1c3432e88dd0ff2251206ec00503fe0edc1da87c30f06156c3c4884f0ece2eca002c117000a06740c0898f01ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2efc21d822c82fb16341a0817d099a10ec5df83828e0f1c1c918417d873205f410b4383a05e0e0c4478bdc847f08fc9a548e18dae1bbc291411b8536046a45cc03b1361203e3f6850da056203a13bc8e1037a51148f4424d808a010c286824c84e709dc7cc8f7504e637ca13bc277051222e2143c2871e991ade35b86f4901f494440748fda1222f1416048fb851a09cc7c44439851a09fc7b4411b84c610e408d839488730c3c13284388123129c47d86cb01210a7614e80a891f7011c02184e28d9701a4036924c8d1744cc31f44ad895a1a2a01ec1b700791a2e36584be84df1a2c7a38f6d04de3eda47bc8f70a4123e69be82c491ef474428e48f183963652049c29b2646024c02292f8846f1d7c813875320561fac11b48ef840e4222471c0e32601017e343805f0cd1232651e8537147122e61388dda91370b1430182be911b098c0df91388c0b00ac0cf80a88be7149c36a851e8b6f106c2078df6895f05ec25744df82f60e5c257c6b318690b4e42485f3109d027e6319067175d017623e875c805b017404f8c27053633dc28b802d0cb21d8c44691ba805b017404f8c2719ee145c1cb82d30bde0c1c1b593470412506c01640cd860e1b241cf836b0066472c19e8cdf2171017602e852905a61e1404f839725ba16543f587ed204e033419bc30706d62ec2066c9b1216a26b202ec94f066e027c1cb92dd021a12bc25385810d661fec8c4879502de033418386c906d606fc19d852300ba44e2257c78525ba13b49f788ee866f253c04f8337095e1b24359836b0ded0cde364809f095e1acc2538cf7072e025c26f8717060e0dac28e833b0aba0cda26fc6050c6e18d43768671048216dc14f83370ac2221a257d2dd05a61e142c893ef0b2a1fb43a9810d0936393478691f509be14445d784ae8c0b426ca02826c858f0f5c30282c6910f19dc31a88b890e31ad444d4077894e147403b911090d3221c5da4735a0ca23c204fc2d30f0a027c26f80bf272612144a789a28a2312144e244df890a26d205fc48513d1027e1698785013e165c3f5902720261fdc39687ed0ea61e9c0c889b3202a0ea40a7851106be071c0fa89a0813f0b4c3c288c9013e23242cb87ed0ea64054917814f0a2202fc4cd836d09bd14462a2854d05c902fe4c382e50356251c89b409f83fe270c2cb87ed0ea6084480a814f0156165c3f6902b13d21c0c382869d0bda1904288809f094e15143fd84e721220b0a04fc03710e227a415289ed09761a7c8ca84270852027c05f88690e6a198438a45118b1a14a429b853d13da26840d591130a2251a2464d2dd13591b162ae9382821715149de85450d8a042a449d36b0fd922460d5858d17c921a638690a50a6e26e49c889ec81bf037c4af4867959e14e450f4827904e219c1fc886890cf3c0c2098db4904f3bb477984071b65033644980cd00550b9617289b9134e055c4f64813873600ac0cf8171043d1c8633e8f488d7f0b14161804f115d13860df81b7005512be01d89e285a723dc433901b07360b4c2578583177622dc2d9901710260e6c2d98bbb116e15142c184a709c21afc36481bf0a46232488a913906be0ea49a587890cba409c82882270e4214f48fa46bf938a14f44cd44e18b2a2e1442b87ed0d720d7c81587030d3a13848b986f8895f13b44a793ef0b2a2e1485287eb0fda1fdc309902b0e5a0eac5e3870311c6235c42b86390bda1a341af86bf2776209c43587c885a70b4c2c688f710ce0e6c47c86c923d21e4c97481bd226e22449f7855f00e62f1c0cf8641095e0b0c027821e91f30e6c2948b85178e215c35c864106be47a40de928d06b201c41c4830d033e0b1247bc20310ce35b447484ed0bde23bc0c693ee91df16543fb872d0fda40ac8528b850e0642bc38283a90d1a17b49ff8dcd258a0d9c030800891d30dac5c848e393924a0c4e148dd890227ea46ac4811349234e2378596919f0d844d048c98a4622fc039819f0f4922de45b8c0c917f157c8df48b98c7e090245bd25d1aad22ce183835c9127224c01548ad9afe2dba199c6f306661bea194c035065122a695f860f12663f9a257c55f095e2dfa452c4ad0a41227647f8b548d6f173435b410b894e1954085889b87a651ca449c8af20a5223e2b080a8910b0c341a941af895a1a6a019c1b1006506960d781a4833f03240cf48679022219a440c8450e16409c80987030e0a1a3443ec5ed0011219e43392dd20360e6c43e8c4b0a8a220444788851589223e247876f0fda40ac443946927861c1243ed01b110221f4101888f15aa2b1463185ef110d223e3b78887091e429c3b787ed205619741cd829b0e0a1904826888d873e092a443c7f70e5a4ffc1d5487d8e3a0d8c3c888570f7214e443e488191022882442cbbd0e3921f63b78ad490cf4b74433901b10fa2b14440c48f0eed21f61cd821b20360c048588d55091e21de3528ad490e7122c85541a5834a00aa433d30d02e646dc94f80c9005606bc431c54d18050b4e1cd85830a8a1e94169901690bf01cc015485d83f207d40218ec6868b0d143f0851705d1062e00d800f0315172e13285ca8e97098c828419f81b600aa006c19f0e96003234cc699029612ca417c36b238120863af90270f121f969b583a8807317b401c47df976a15463f6938f0fed115e33082cb8cbe00e201fc3a30536) (ReplayFast.packedGroup 6 0xe9651783cf147507ae15d8499074a1c445a981eb1452182c50541eb874a12643888b530b1607ac4888a31145a28249ca83c31e2a28ac77e8141284e1e2c96143a5874a29c451443a5922200ec50c42bb940a29641d882050576012c2f78a1714960d849a58c330cba1fe44d542bb946a0bf415d8a4b013a26ac4bf93e9142d0aee17e836104922f341d28a170f1625fc3b882bb13550ec6502839f144e2c5c14d897b0762292a58bca59146a29c632582fd181d281652c8a41140a244451a8a7114961eec572c69d05f23552538c911146a29c43ba89aa94e329c450b8a9da72248c2538d35f183e2972502ca27007629024fed18d0e1525369a5890d10910cae195935c92473fc480384111c151f8e841834328051c7e5e083e489ab50e42d18c4087cf14b498843e58c4a4454175413d827a02dc05a8a08827b266405e899c805f04f4017415b87ca2a340ad8a9c87cb055c0ac8b3087070f941f3871e86531f8c4bb83bd124625344fe853318321fb43fb902b0e5a2e1435c8977215e1c0c42b869d06be0e6410183a1060e13543dd927919be0cec0dc863b06520e0c1509409193a0bfc57249fd815a05ac6258b01169214e4666494d924625dc1de837115ae0dac6258b490a72165403f87eb27762c7a491c371077a25dc599836313fa215a3f1c977077a1f8c1b88a9e8fc7281460c87ed0ea648bc5d78533170a1aec35e902b214a253491e90a5178e2804381863912461f8a4a6c94d178e1c0c31c87e2940b4e4c599809f16921acc3028ad70f762c044fe8a01a15e16545e387ed0ea626424fec53d167d27de354821e87070e6466f802117060f445df821d0aba0e0a2f4cb6916ea03ec2f48449069e0de406783d10c76496a025c3a10736081402547bb872e08141d0836b060e49e466f833b1c8635fc19484d10f7527be4888ab293cb42cc53840bb817611d24ecc427232d262e213877c911f0a844d444a182060c9c5b48c290aba15a40d988650e7105ae06a839b261a1e9410b8b690ac605ac4578c7681770f9c1f284a10175005e1b380168fc31c6c3e24395872a0ea23ddc7bb09a90e563c887b902750dc629988de86470dc4191411b8d26223a025c29b00961f8432b853f0a2e4bc2025c29b07420e6c101904d0582262c064811b072a0b9c083804a92570e84817892b0455272e240870692ff040c1938c29125715745b48b7503660f443fa812f0086086227bc4f70f8523468408004910332d428b47d58a66141a392c6bb06ab1af435340758df60d5c1aa863500e908563c4821507550ef63ea88d1077a00b44d28a2f05fe24ac85843bd91a21f54440897f145e0ef452a89cb1422265452287250a6e29324e5c7e912510ef63ea88d11102129c2a292e914420ef42cb8485149925fe44087d511a222d4508897f14aa4e54522897b8bde0e4c4bd497f91020a6c1cf87d511a2129c2a292e914424e6c97b878904c60ea43cc83610bde2912468c8d10faa25fc1b383a910ae1e4429c87b9176a27ea468c7d512fe22044688995094e151497489cb06c627ac4088ac493970ea49a587890f22409c3dc8597091211bc11389c692ff2204468897f132b1b241cf820307320dac39e830719ee20bc44690cd048206dc30c9339269a00ac19d82a1065125fe3ea888116ee25fc1b1871d26961e243c890270f7226544698226932b165429e8acc92ff2ddc56283bd0b2a14f459448d191a21f544bf89b7005a29dc5ea92dd14d125fe46887d50c0a4b7401689c7259a2aba302c9430b2a215c3028dcc91a322045bb88810faa234453483bd0b2a14f454a48d191a2165429e89431599225e51789a52596284228dc51b0a1e1bca3ead2dd12ee26542768481112e2df485385970c261fb481587030faa1c120b6c17f02da25fa4ddc6370aed26a61cf90d2932b04ec44083bd8fd60ef43fb48b584060e6c14d80d50bde22d444d8217009e09624c9c17f02db05b44c7c0fd020200aa4c4c3c124c5261e1e19262930700d408d493ba696190465b4633873e080c1cd829b01aa18cc3f0889b127525fe1cf82eb25c2098c1a7491b873e160c8138845273633041bd82a104c60d3c48d821e92db0d7c4b6497b86d603024bbc8d1027525c609d90810fd525b62ca8961a7761faa020c135026e010407443458536208c1be889b006a0d124afc53703d1256e29e89b492a3445428791389297122c24789d2929320b44e349478cc612148534945893a1f0a49fca1b0a7a2ae249ac6b922f1232688a94328d6b195c65442518d6a060c1284853919214f429c8b168c0b071c4294335915e1812194c335065124ce2bf9294925f14bc5c5492d805a02b2031c06700c51cf61cf873c924f0e8c61f40c1872e0302440c927110212145268b15125a00ec566492d962a48c4428872d0e3a23a4594423f86c608fc075492b89122692493c48111034b742768bf1124e22023eac6430c8e1f52493c8d10b2d220650d90a70eba165c3f587ed204e40ac8098061110124861b1934a923f1c0c34680bb84221c1405d80b10c86191c38f43c7872e24341d443c5878e0f1438f491b807a0f42044c0d105864244044491185ea3232486c35f0a19241e17c8c38920b28a49778a0a92070bd41d548ff8d1a1a9a447c77b0f9d10ee1a681348683010c097417d8b1a0d040be80cf0186)) (q (ReplayFast.packedGroup 6 0x1fb43a98211015640ac2c080ff24a222fa35ec90f0a6614e4591430986121af451f43098a6614f458c416f861205bc0a587fa921f28f42958a3e8e630f4c9924623890a514a30dc3a1060e0da46e945bf83660c2221ec2f52655049e3988767024d0ece41c8c0f087a42c2093c731045a16fc0b581270652156c508412781b20e5c91d86b507120a7c093865d0cd21c34852934b0c46186c424852906be40ac1d98702903b03641cb923b0d6a0e2414f81270cba2534386412781b2125c32c845f048620748cd86350da61b7c09382408b7f16fc39848338a62283a0bbc54d02ed1cc611688330e620e0681d929f019e030c1c0473190661cc41e7890f0ab629da487d2310ab60b4c61d8afe8e6308b41e787310cc6429c2428a748e6348c4331884926961d4c815835f202a08443828703029e02ac320869d18360cfa0bbc73102ee243a60dc49726a5243e39881ab011a07ca419c22d10660e649fe890e906720cc1e78a090cc6429429e8a74921f0ca41e7855b145d20ce1e788330cc6429c2428a2c9067198c232d0a526961c340ea946085971fb4458422d859608b4232883315c224b44ee84df8602137a419c22d05961194403c74913b911962328767872e0dbc10283a1060e201c6bf8e4309a111963b389cf06de422c42488452056085485989b108ca27823b3c36f03da0bfc40386b916fa1244571422d921e24b41168767125a0be44194bf38d864de2419d0af0a6227a23b3c2fb054a137e85890af091e14ac3b3422d905a243c165836f125a08b42958833170908b6165836f045a0e5c49684df137214343f688b113e91d9e1d58d55181e1e244228766845b05cc94f8c2b01b603242ae862d045a4d8c0f847678bda51e438686bb0ecd243e416927705ea198c85384cb890a274a1d6c6b326790b2e1658591099628dc4cf88e9075a243c3f687f720561cb438183ab0d3a1eec9f5490f8b2a1af62988a38899720b44d084cb0fda1fdc815872d0e060eac34e87bb17e5132e47484ca8597164460d82cb13ba23a41b883ac8597306c1948435059624e44878c190a661fb48578bc7170a429481582ff0d7a1aec31c80390e05243e496874915c10b2e19484350b2223a41d68c190a661fb481587050e061a742f687bb215e0bfc5c290a5121e1af435d82ca9837306c61883cf13a21f544964c318b2223a43ea83ac9837164464e87910f72306496e83ac97e70bec8d34959892e036432c895904852fc687d834180920d025d9d3b503de4ff40b2837926422eca074c137025e125c0744be59aa2451a5e7c49701ae04d25e6c57705d12f1610a92eb271251625dec49727cd233e4678f430c62467c8fd8f4888c743fc2314bb99d724a6c5dc4bbb83464e325d9c02b01fa4d5242ac3a110a92e8e2db8ba2975b0de48bb45b7975a16dc4914bad8812105420b8dfa975739ec73481cd1b292e9e7059415080638025d1cdf91c112e4602883da8f57092455a47a3956a0924565465b80221e8a177c5ff05de196a1a9c7ab06a506160078184971706b40d1834c8e634b648db8bbe870318b42af855d045e08b41c080ff177e1cc40a64b7fa35e07c244cc8490ebe22625bac36d1ba5079e1b081e696d70f948414b6381fa4b825aac30d02d2496a5a9c497163d2d46550847f15352cae24b893a963f0fa445f493b87422da4115893b0269266e87f919f025d1f761b687dc927706cc1f448cf9f2a47f47a142a7854e1e0216dc2db1099118e5eb929b08c522fe22f846107aa10bc015400d82aa0032448d13106b9216644892d8863b0c741d4481b8742374a266c29b11b50cd606a8bbf099a069c19a47ef82e208623eec1b10fb91f8e0d587dd8a9a07e23e4c553256e05d427f81f48f370d843a046478a9a22fa11ec08b0055059e0b38177005508ee11d823d0f0113e63258b7288f713e423d45bd8afe016a23bc29705ea4b4a1d8c64b216631c441f434583fe487424f85bc85771e6c80a41eb857607ac3f1834507621f744d243b1868a486440d8a20868b0ec449d871105360e7c4bd834508ee233c3f78361141911de213871107524d2c3c4878b0cba197c330884520da40ac176870b0e0a1c0c04b80ed0d1a1904323868508fa11dc3e48c33141e0c048d147c990b2268c3e483e31ac90d161cf829b0736012c4cd8a1d06c20c049a58f990cba092c1a24945840225145e9493b87621c4414d839f27361e241d583a9012e21d61448dc08763126490c881b076225ec50e43b18e220d841d8481b89321c4449d839f103642041af88370e0a1904342865d0a2e457c0c88b9c9037420443a4321872e0c823f1c2bb103628ec3f18bef13491f8e51d84990e22491c2a48a4d0cc6295c1f18f2d1e1618943f1493b8c6e195c344481b857607ac40d893b162e286c4cf83012392110c5054b1785f249da49dc03b127529660868c8092771fc44cf481b85761c4424c881b1e2a11fc51c481b8e220be476f43b192764baa0f5c2bb03d6206c1d88711145e269417f8ede940b0dec1508cc290370ec4538899d06022674388907b23922864504857f24462fe48428a2d103602b23b8d3d129050ec61d892b914ae1c44526871f10350ec653883b08e3f1c7c1f543b189321c4478a847f14590e961e8821c83d707ac1d283b1145232e44cf43b192221dd44ce41eb83d6) (q (ReplayFast.packedGroup 6 0x71c47848978a5614c452748818746081414d8c27072e22043fc46a9860e0e649a786a8827b039c44b813d1c45235624488d48d531aa49a242d99f7e0b647e5487390e62852236ce67200611b480449638542414a4a4c6a9042d24fe4c08da88a0f017401d8506927314c451687d585ea240c4b18d5a8a0f01743ea812701fe141c486c531143d239e7b7802e8fab049c3ea805c8f2b1e5419488738c1628ca433c137026a022c1f442f78a8a393216ec2f705b9203e8e68240900f023411e47878f0e07e22c9c6850d0e143631a835a824f017407f8593015a049c118880706de203c53689110a1a2aca407cb9913dd201e4bb8a24824f03fc02e81270b2602b456b897d0f2a070c1b78807153e203c580850d872e143440ec78b28a9203e48182150f161fa48138753121a404a403c79517320ae458047958652295a2c9c12700ba03fc2ad803b077a0dbc2c98a69079e48c4557922b1091164e1de85931291049e02e803b024d1b2e01d805c824f017407f812705f242c42428ad0824f03fc02e81270d6615143ca816f0d9616046b69261100d1b2e1cb892d0cb248ec06c88af092e40e43658138900f240c9188a6117fe2122304c5370fd2299a1e3c8670a6e14f451141a5956214dc556412781fe01740d283c7092e49840938903246229841698ab0878f00b49fd9276834b0af40d243b5892e049a0d2cd410b0a0e6401693fb07561e243c888450f720ed48db836f0a9a05cc10f80cb055206940fb806d241a4c621dac595176a508a165c08d0055017607f84af156e24e41e381c3076a182402e8a7f05962c340029027108a404c1138807005e1d4c3f688e6900f0804a3d849f13161fb2165c4af0c122564165460981fe12bc55b881113b90ed607f84af156e0b2c49c83c7038624b402e8a7f12b22c3400290272026089c30483b5005d182607f84af156e0b2c496805d14fe25645868201161614dc439848b0fda51b43a98427202a12ec3be405d859603fc2578ab7078e0354465812f027203b402e42cb895e2b8407f8ab712720f1c0e1880714fe08548139013044e18245888cd1005e1d4c1658b0a900f12bc3048b1119a22c3c40784af078e2e4c403480f87be2c32304c18d078d12be1e3836f127e0e5c257880f0c122e640c683070f3e2a14591881d0a1a25aa304c80f072e0c1c3cf8608901f203c5cc8ae9103a14ac29b8b19831a2c62574c201031a0424543480f86de24b4295947b060e207485787ed20561c0c34e8c0b060226c2257c0ff078e24fc1cb880f095e2af2407c36f10d22e64531880f0a6e2ae2434c8691381203e1cb880f0b2924fe1e382cd127e0f1c1b78b1f031a2ba45738b23060e2dd45428215204e21148a390130e160ddc27a833721852dd6183839902e64a7c27fc4ff16fd2ba61008b7502122ba25bac3c70386334451b853716312c7e1e3893f04022dd458f80ad021314ac0844b7595ce1d244f14b1f963e1e144e74b1f89da070c51b85370e92277a51bc595258a37345e38b85214a1fb403086492056002434f8702929b11c43e1493f81fe0f1c554893f059a2af249fc0ff078e06346688abe8213127c96281092149164e2a68592921b00bc113481d872e165442b890d0fd900be030802f2029182640889e2801b08440579015006e00321e3c3c7146e182429e8b0a8c130f1c46f8a36878f03fc1e38a1b127e282c304881d077a28ec51f800511a7409c4228968903b286c408899f103a28a410a9027108a0c1c1b582270e1a451c1bb83370fda234a49fc0ff078e182462588528c13286c1008595258a37343f587ed00c2211481587050e0617b438590a50d1a095c00443c781fe18241e3860511be243e29e8a80878f1824531893f0b2a42bc5e387ed0fee1d4c39683c713222aa2304cc4b10a60ca480d8329189616543f6902b07323504183836b0e0a1c0c85786410d3a0cec9f888ed0c120f72482c93f11bd1f6e23892b08fa30e845ba47bda65a520a27bc3e31ff50f86400919f1e910c2603892d0817f122405f40398b2a1fb481590a503fe2f1c38185eb007108b635987ba82ef17b43e840ff81fe2c5c1848b0d02ee08b41f08a7f065e0cd45888ae1162e03fc11688050a5617a458743e181fe2c5c1f08b1103fe03fc58b8309161a05dc00288450e164b6c240842701da13dc3de43e181fe2c5c1848b0d02ee06ac96c80ed0902109c5be87bd0d720f8498c430981fe2c5c116817706e629fc4ac8ae1042a211438586b9074206a41b68b6917760d645de8bd9170202348804177962e03fc1168a37065205dc53f901b15c207bc06b849725ba2c442998bc7098a1f6c6644177962e03fc51b832902ee0c2446f4177813e2c3c2c08bff0fda05dc585481f87d232b219ac5c317c2207c0b28561066922fe2428a428d7b1fb40bbc53d0b29049e06c8659286e090a07fc127045a03fc30d8177117e0ca45058a3b18961af40b58805145122fe0bb83291476082c45f86bd0b2a1fb43a9923d120922fe359860b0f7628a20bbc177077903fe30d822d057a049c07f8a0b057a23a41b88a8681ff049c11688e9092e03fc35e85950fda1d4c80a88bf02b242bc5e3881d132228a245fd0af178e20744c88ae681ff0c242ca87ed0ea640ac10880ab0b7e03fc2df858107421c143209039163e06e411940ff8b2a) (ReplayFast.packedGroup 6 0x14ac40c42d38aee18fa11bc67516c5049e063886702020fa4945802a80730b4c11b8313011e00e409380ff095e1494166852b087914962ca87f70e5a240a21ec531159d0b4e11b83130072049c07f84af011e0b4c1668ab085a72254a3d4237862600e401d84ae800f001c19b4229920616d421e415f906e2104813875902bd060e10a802f17d5057e809802fa04e0804113823b005d00e604782cd0072023c0a6c1730732080c183839f12c630d204dc36916e900361008595258a42946e687eb0fda01843a985eb0fb6003201cc14d0306026c5588a6105a61c343858613034a2984169870d0b2a2f1c3f686390ea640ac80a82110e0612ec34f92e3086e00e204dc183011e026c53c836f12c214942ca409b83060c4c04781c30006026c57c853100662c1204dc2d3046e1fa41144003840216549628dcd0fda1d4c81585eb202a084401787030e0a057c04d85ed0976000c3be880b0852109c32645738fda1d4c81582110ae61c120c1cccd029a1ab40c1859c8b270f7c53441838d5a14a40c1814d011e182c30489c915aa125c10a884506de1c3432e8acf0a622b6c67b85930fa61214a3447d38cee1b7c3e946098c1224a2356c08f0d5a1f8454b853100662a8a3f0c08f0d5a14ac29b803315311f4e31b863512fa145c4074795806602b2356c08f06de1aa69dd8214844b089491b88e70e1517d6385901319821ae446445258a6e29d20c1c811030500ce3648032830714940c1814d259a1676535853714cd14960a681a5030705340c188a114c1060e9678595170a429445e8bc70fda18e4309902b00721a3438141818412223a0a6c08f060e06a4014836926421e4c96d8567020a059c0fa81f1029a1f1c02288c282df0bf46aa408f811e0c4c4bd8506811f05bc0c18c4b0d520604298808f065214941b583070626141c1cf9147106e3f243824525944228643058a06875b0ef452b83df1465060e189850702de0ef4047832903021ab41cf830706d6451c3f588370b2e1c147f08fc883030c4c283816f011e0ca42ca87eb0fda2114815859d1b9a17d4385416f82de0eb40c086b3011e0c4c28387950a521f041cf830706d61cf48a387eb0b2e11f40c183d30a4a1b0c9bb47c1921a28923cac3130a0e06041d6852919ee129c43885258a2e0c1c1b5873d0a4a0d6c398c577239906061d6816f0302225c3e046ad944614ac51241818626141c4ca83ad0a520c4c2838cf706d61cf40c086c9019a0d6c37b86f906f618dc338880e875b023c0b786ad0759095e10085950fd6409c8528b85044e095c80943ad999a28620b7c3130a0e237c29985390a7a05bc6258995168505be46f853d0a7214cc29483130a0e0eb43028a970d6605bc54c858119ee20441b5873d136a22341ad8b52875b023c299853d078e2b441d6814f14ce0d9c41247098bda2e1485286130d1a18e43e946ad8b2a1fac81383130a0e2e1480985f583222a7a2dfc39f04c622ca2d1c61320561c0c346902b0e0a1c0c2f587810bda18e43f0459f8a8a426a2ceca2121662862217c87314ad031e15080fd085e031c05444d587d2117a254cf8f1bbe0a3c7d4445b8b0a304439c4251860e26a401a833a83031cf435886ab0c3215dc1ad85172399023e1898507011e04f610285ee811f0dac047818106520c4c28386b30b22094408190e111aa327c24d813c84a30c4c28384a918520c1c1898507269e023c2df873d030212a462583290d660e8c128802b05422d8c173866506a2045c3388675213614a4885859502661fb40558753042228444028a0884a309444bb82e705da0d4422d44a983020ca41de8313015a2c2c46a846d85fa42c222dc6ad0a2d06061b5818083071604a3994750952116a0c0c3130a0e023c35983a3060e1cf42df81830bea40bc2b387c7074618ec150842f25c20b9c3328351097e06041ad85250cea1cc20c1c58107aa060c23684e9095312a41ad44a1a87213542d1859f0b3911b61ea81832676076209ec3290279023e189850707461e5404783bf10ea0ef408182e721e21974194888109421aa452a846d0e120dac45d8a9f8d7220ba236c5910ce619c42ab889708d92956194947b14aa284c3058a308e131fac4228708917721d4189850707461e5404783bf0cce0ef454f810305ce0d4445d86f88f2b0c4c283808f12fe0dac3ca48798dae21e23cac08f0626141c440879506f60e244bb8cf318511e56189850702062ba2354c329077a1e5450a408f90ea0ca446a836b161a2c3c18985070746023c08386a926452c3e1b58875077a02b4194859111aa2dec2ab88971fba3ec41448e08961b1a74a3585969617137c4ce46a992ee0c4c28383a307120dec14d82a10d5233cc1154ae98626141c1d186b10d56145c17682a30c312b8683f9148953f1ac435585770a2e0efa43ac3130a0e21d44f7c1031655249e200900090eb0dac49380971dd621d476f49278626141c3b1830706d627bc31b86d30ce219dc33e86df105e25f40d991cd124e149499d84bf14ff157c93249ef91d20dac05680970b22155c7c9898b8a66225a4c0c0632415258e866861888730a1c21c931a850f3f141438de691f74c5447d93bf1f890c6e08183a3264e06ec0da831b07d2258a4bec38906f617e24bbc38906f6337a4b5d1b1067d17e62fc8cec811f023c9e7929891e3)))) (q (q (ReplayFast.packedGroup 6 0x24a43c887b90b2e121456144f78a62201216ac00d0a8e03b411390270f1200e416a87a714e50b5611390270f1224a2030c8490ebe1fb448c400d80e2018416a800d09ee204401c89d109960a1a27bc9bf0912060ea0c90b0801b0b5427b8061007200340e187e3096a02fc2cb90670305003601c87e31022070c4f6863f001913de16a92cd00e20b540308039138607fca0c8d7b1aaa0d8425bc31917890b56038806105aa26bc4088a6085ab018442e80710e9226b2153c64b106e234c5e342578a62095a112c75d21620b54853406180c213dc038822500e2164c25b8231054d12de1db800b00e200e425b85248b2721d440c8aaf0ab62aa2112c22504b61a7c24585970eba42c485387ed05aa1f1a1dbc03b1629096e01d8a82844b164c530406189ee096c25a86ad00c208943f1885900162bda112c201038600e41db8aef15da245c245884b084e0894002815f0eba429c29887c3204e1c0c38280f70d2621f480943b78072212c1db84b7965214c44a78b3280c313dc35681c3096e216c3f587ed101e409c422902b0fae404c113870d0e161c0c382886500c21a8c350800890b721c42ca46ad80e200e42a386ad10322abc42cc5510275206613084850c162b32130c5970fda1fdc3968753042240540ff82608a4b017401c92c50a4a220a34fca81057229d227bc85b10b213dc01d82a7854e2c64005805c854f017434f8ae3054e4e4410a870b204e4eda34fc69f00b913de42d825b092e154c27b8a75079e2a0227bc4f7129e206227bc53109da13dca3384c48d3f14c434f88b090eb00e455583cf00b9216e42c885b092e03745c4485b84b6216424b855310b621c6432894f10ba29ea432c53114ea217617e820e90b7216c01c85950fee1cb44a78a7b03c62a4242dc4ed0e3e00e42ca87f70e5a13dc53a81e3151513de24284f690b3125c03880390a8e2e243a9878b0fda165c42c8485129e2b4242cc8b10f4e2b0a2a3c0710a8e299c41ac531129e29b20fbc36d035a07da005c5510015132639784f513f911a656185311591096e264846904b620d442c87e700762b9a42cc0dd26c920d601c883515e1212e4b68856906b070c01c80030a6e2bb212dc4690fc6096a06ec7510ea6409c3f680dc8fcf0db41b0831c8fc708542a8902701bb03742cb42a7840242bc42b85950fd61fb43a9901504220c54153425b88d2096c15c805c84b7096c10a47d780722e7c53947c7a056279239ac84526ad12de01c8a8d02761fb481587c688d300e42348a7314f21f9c8138845044e29e448480390fae29ca234c4b70b2e11a42428a9688d311a439a87a90ebd1cd62348227096e165c2378b670fcd12de407846980722a3c25b902708d112de01c87eb0b2a14dc54544698402089c39a85950b2e11bc234870d109240ac3be84b70e051cd63fb859d8e5a24a2264c4c90b3a01c439a8ab10c162b5239ad39500e200e4356caab0c162b122cec4c900e229a401c87350275132626486ad0fc601c42ce939515620bf48588485159d1676038859c8fc701c401c8ac70a6e2b0a356c4970d5a01c401c8aab14ca16543f687532056084405581330e0a467c4c893f68f8f00e454690b314e51e0e85a805c899314a45cf84c88d5f409c06e46ad8a8e165434fc89310ad151e0388ccd14c1132629480710992165403f88570a8e1faa32ac249177118263fb872d0f4d151e00f805c899300e46668aaa88bb0db49ef839f177600aa193c55302ea160c88284e30d5e50d2143c5510b2d09868588835075101c60388553050e06a496d836d10b905a63e3816903e905e60bc83d504c10a1e038855303d9032e2a380ca83db1f341b68608834f195437e40cb894e2162038c1a7019601c424487b50d3d069e0658071034e275c61089e2819706ac0f64071834e01c414386ad0196122429581e901fd0a1e03881a7099202b4295889f019506ae3c981a906da0c9c2ae8171278a0862065c0cb090212144f940cb8a5607a401c89d1100a27aa038c1a703da00e42c2885b00e24b6496b93a506ee0874154806700e64b5c1bb81ab0fc64c6447086db27e24f74143407183da069c056849f0a56216c07f81e900e2053c41e407188fa216c9da85850072454c80b80cb06ee18b4652822b260e4f5c038806720de328c0f843278f2606a442541a783da069c3c98b6907420db42ae8dd306f20c341d241a7864e30a4081855d0ad2069c0d083d110ca1fbc01541ed929e11740f680ac8d3f20b457341ed8f0a1a7c0ff81ed08ba00e44eb89ed03c60d8417e87890f22215c9a590b1108a119c38584ef0f051a7e0f6845d14f226e401287910f722ed44dc41ed83da11749ca878500722744500863f8a6e27a20f6c63f08ba1a7ca1681ec8d3f26bc1e789b08c7f132422e863f08ba1a7c3c289ae8d3f00e422e869f0b2a203e3fb872d03c51a7e53989b30d3e1ed2304c3a10c11117643887cd101e03fc4398ae708ba0edc58e48738cc60d849a5445d86da125c22e87d1861a1f4222ec7930ad215740d48b6917b20fa4046911708b921c640787cd150a0f3c53c480f8f9a203c9ca80fe901f1f3440792dd10332a1c1e78a7a901f1f343f4c0ff0fc31f5ca3d47db863e2a123e9c7cd01fd1ab696e80ac8d3f12244d9463f8a5602b2304c1a903f2374c046830d17b116d61868bbe887b) (ReplayFast.packedGroup 6 0x13dc50f4287800606940f4855b144107a611e8507047a17a40f4423d847a000c0d28a071442000c0478859143908f6001808f034a0c5c11e8a0d148a0a1c3058a2a850f1fe432e8481214d08f61db8003077a0694217823d072a07fc1438481145e119c10a93910aa21c2c3e184ef0b2908f60d28a09047a11b21dbc0030ff219741ca40bb894602ea1cac1a5273a08f485343178006069409d8003034a0c5c2cb823d153a0b1a18bc7eb108a48c43fb872d0fda1f9450541e98006069409d83bd03d228fc60f8a5a83d3000c0d2813b062e07a4076892a83d3000c0d281e9147611dc51741e9800606941ca848103d10e56001898a83d307a495a8a30862f000c19183bd0b8603545f0839b0aba000c0c58591074208bc87481b3009e010c35f81390cae194433d867909a2262c2ab91f7201e0b641408f64858f120451d423d8902284209dc32301fe2872017c1f503f2022c1dc4003801a0c5c30d8317058e08f4006897b129e0e541db813b00061654242939506c213245a1400383860f7c09d87ed0ea640543f59027202640ac2a887030006130401743958276165c3fb872d07520d7c3f68753202a053c3f59027202606441ef81c303ea14a4001c55100050c5e11e82c7062e0ed40064317862e04ec2cb87eb204e15443c142c7847a0e5423e82c7001a160406c865912b242742b7882a858f08f41ca813b18760b1c1b083b78902121459442c787520b1c3c543958aa604ec2cb87eb0fda1fdc81387530e5a404c80a8bfb07510c5e2428481076d0c560ff831519761d4441b9368862b0c5418b8d44847b003411e861b047a04ec00687cd096e165c3f68753205640541ca905b0e060e5c2a88ac5158e12ec39b439582760b1e3a99015029e40ac006855327461c0c8488c92847b0b1c58b823c858f00344ac82c6863f251c56142c78276253c1ca84b7063e0b1a1cac13b06da07b496d81a90a5216543f68753202a053c0f8808d0b6a206a18fc4b7050d0b1e02e84690e0d09ce390827284b711c407b80f50f861c8c27d8693094904ee006813b066a2e6406a839b042e41f49fe88cb027211f409780ed0eba13340a7825b1572156c566425b84b62b1418f805c84b716dc4af831f15a9090e1b480c084630be4943417b98760b1a09dc395001a015c0bd824304b608c409d860900b9090e5318a6914ce20d44e5417b8fa60e540bd8873150105ee1ca800d0fa6015c0bd81e325b607b407685530fb505ee4398a8280af19641218559076a036424b91b9213a015c0bd855328910e56006861b0c7e1a7c1b083948d3f2a54242836111d6165a31fc00d0c361f3431f869f12e2299234fc97b001918fe4bd8a8c8c371964121855901b246ea2dbcabd087a1f7455f4599873e4ab2195c3890655122624488dc830718dc0c145259726149222dcc4b08b5164e29485b68ab325645de45078f9a25fa04dcb99013512be3e6861a891f017458943df854a0032194c1c3011d0c8e1898506847b0c4c25741a583860ca20c1c671110d03364ca80cc82231e1c0fd400d847a060c0068111034a0c8c4a585968647060c11e800d0c1200e440889d0834b20444ea400d929e003411e8183034a0c8c1ef8afb0916257c2888b0487bf003411e8183034a0c8c28883df091614c442b835f0b2e1fac3f0822527762b9a1efc7e115f10c8e01c8af315da00e410085310a22276457841a5807208f4088800d15de2c043f0851115fd060e11e811100e22abc0d289bf091e060a0d2c00d00e208f41918ab300e200e45558111155e00345568525034a122c0f48ab0864701c401c8aab0fc2144455842b586460ad211ec3df0479132e3d987cb0ab108f611e8111001a1494088823d007201c400684cb0b261f9c0c6459380722cc401c84ed038628dc29b8b288997132c292c175181a44d402688b689972b142c98ad4854f1f844e4423d847a01c40888113015a2f5401287910f721dbc2cc8acc847b132c056823d054e044412b89f28997132c288800c8997044401c84cb0a4a0f7c5998b490b271a940b7452587be1492153c2a72165149601c810916621f9c58e87d500fd132e03881110072132c2cb852502762b5a292c52528f6122c5674525958a1f8456a451186da1f22265c7ed205642cc3818877158904460888bb5099504463f59027099604440388ca10fee1cb4a0c83aa899704442888071137e149426585968a4b1fac3fb872d07520eac1af88d72776273a288c11105aa144417e83ab0f12409c4228969215d042610081088a2304443a4823c85ab253c056423d80e200e44e18511101e165a0f1c48512bd044600693fd06f607bc0b293b501ae2e4c2c2807103c608f4076898f0eba11f409c808b24e2044211ed0530056022c09741e3801a4ff41bb8379172601c401c81e315562ac494188410f7216eca3d8ab283c701c40068b9327fa0dec0f78165276a035c24b81e301da263c9f9823d10861cb41d3847706c2017211ec477157a4a0c02e41e3a0a608f4098419d8a22165a006c2d5001a078c07682270ebe409c3c4875d033a1f9401c848515d906760768227204e1e241d5819d0ebd12de24284811599078e16a807103c612dc3c887b90b2e121455644b780e200e43d38aaa83c714940f1878b0ea6405481581ff26d612dc381454783462d52292c0710072)) (q (ReplayFast.packedGroup 6 0x1544385865d0b2e1ae4329847d0d0a037c8cd86350c6e1b7c47c937b04820ddc161831112a505a609f87df173e04fc08c853110b227ca09fcb9f023214c43c2803f136901de1b6807682132114813822720261c34385823b04b503fe001803f000a281c03f8b771429023e08285c080ef06a414c8168807f001401f81a5065201dc07f81090a7a0b3c143808f10ba2bb2084c03f034a03fc06b80770b0a0ca4002807f092e0a1c2ca90a50fd61fb432e902b178e131438186410e12118481c868511e6255c21286eb128903fe03b803f0652069400282cf01fe14f44f480bf0f6a2bb207fc89f000a00fc0d282cf00ee0ca466689d0811f14f45614077807e0694002836301fe01dc14380c90e3a1e243c58791108a40ac3dc870b0d72215c3818c190a521a7405693bd094e06ec1a787fa80ef03fc047803f06c6069408480d700fe125c38e934b0f121974422870b0d72215c97585290a7a190484e90390d062b4489980772119042601f871d0f221ee45da803f0e3a1e443dc808f033903fe002803f034a03fc143871d0f221ee45da81c327de261207fc08f007e0d8c0e183c710ad03260829354811f24f401f406186ca02041248dc71b9e1bbc6e5403f8f0a001401f800300c207a404780d7092e0b3c14383b9143a04fc50f406190ba03fc01f81e9000a0b3c03080031466032451640ff80c200fc0f48003011e001416780ff1456291c51b8537148503fe01f800303d20014167885d1462078c51640c9890a165c48d87ea80c301fc01fc03f00c224b44ce89a3090a11b2030c03f076e13b41b0943110ad00fe1018005001a00fc03080c90bde270a064c42f02320014101800d00c217bc08489ec80c30014006803f085e046415387e7000901762c18175064e154c064839f0a8e204c99181f6800b0184002805d01fe083c1b1871d0f161d4c917890f10ad083e02e8785043e17a403081c3000a214c107421f80ba03fc0308363000a215c29e89de841f018402e898501fd01860028061023228fc96e805c82330034001892c80c3018403f8785000a017407f89b10aa222c44ef406180fe0014030842f0f0a267a030c07f000a04640308a3c82330014006901b087a0184244877680c31fa402e403d807a0aa2002c00500ba083c07f4005905a018402e80ff0232001410f8225153a0f3c504422580ba03fc1898958843f2a744cc411980ba03fc0018a9d128e26d2038c1a9221900160f489a5133200141d981ff062a32ec4128319198d0186416805d01fe018400181e9203617a491883cf10921ea4518406180c20ef44a389a280c3017407f80610fc201c4217855b134901c62ad89fa80c324b403883cf1339017602e811900c2000c4828a1a82330174030800306460c7c08c820f8cc6248208cc061000601744a38a1e80bb018401d8119127a017208cc003064607a4107895905fa28a2030c11900c221a208cc82d00c2251c4e240619022018408c803b00ba26c44cf80dd245d0186408800d125a0464112803b00ba26c4030936b0aa60db408dc4c91dc90466112803b08ce204408c84b5040221ac4cf89cf043e277c29e8bc7258a37345c290a50c8a19240c9861308e2046c8ca4467844a00ec08c892d1022087e616899e82332044006839b0aa6160c0ba821f125a0db42a3819f03ee01ac4ef81190a622e5a112c811044a00ec02e89e3272a26c2112c811044a0ef401d805d13c621fc4cf4225805a02b4112843d80ba1f844f14225887a27ec112848b13e910f601680ad28f614ac3f588d7215d05763a990150bd605720cac19501ee088a192c325139110be83e800c877b406c00643b9801a2862016c3bd005a00321dbc08f13410eb61f18f4484f7375c27a8da51d4a09ec751439586da134437d432d8c9e179498e8116864f160c9ed432581e62af218bc24913ad095e1f592350bb21ada11ed0ff24060862039d08523ee01cc115413f890a195209dc42725621ec44c34131864e4ada03fc3710006023c03f81e9027604c41438a1d04ae290a098c003026104ee001808f00fe07a4506813b027e287430d82c7042a28aa09fc00300fe023c0f48a0d027607fc30d8a2b042a2114385870d0cba0efc14a82fd0f020eac6bd813f0b461e2a09dc00300fe04c6365813a80ff04c418b807f09da08f4163832c847b07a4167800314320bf43e090ae80ff08f40018325072a24e403f43958006095c51c423d8006286c11e83258006023c4ac81e8862f04c418b83250aa24e442ca8969274e1322192c00304ae283a18bc4ed0006281c2a887c10b2908f61e78a18826307a424b823d02620a1e0818bce847b07a44f7823d050e000c18b8261079e000c2428a38862f0f3c50542878006282454e8a28847b000c04781e9092e036432c80df026a40e45b28bbf036608ba098c1e927fa0dec1bb81ef029e406c06b8003087a08f4829822b0262010c31d423d81da0c945188477147907a611e800303d20ef40d2828714ae0b1c3f585950a622932143c003034a08f414383ad00060ef40d28317116a285218bc8d103d10b1e46993bb06be215a143c1e909020804143423d800606940f4823d03d200ec00181e9034a0ef451f8201058e0a1e2cb8b7d084e1fac3e1902709f6404a11ec03b147507a600181e9034a0a1c50d83bd144a288411e88b51432) (q (ReplayFast.packedGroup 6 0xb202ec05d0aaa263402e855500fe15fc04988d90e2224cc2d8856708fa04c424180dd013e3c6c77e88d30f1200945778af107862bb206ec9eb13a2270c4f480dd13d9027e5558cb9158901fe049805d0e2224cc2b385550b62124c09884830afe13b41b6807f047a03bc04f81190c0e3c6a08ccb3d19722be207fc2ff1aa903be077831706c23d5a077c6a501de14b41f1900281df05bc4e940dd8c96080409d409380ba1554016839b068e0e7c1b681ad012607e205fc58b0bb901de36184be80bb000c016805d13e2000c0d587f115950176001836d005a06ac276805d059e01dc05f94190f560d843a083a715ba1e242a99209108a3d4438584f10d723d3c9ef9084817f0c041b0823480ef000c016805d059e276c1b082fd0e820e9c50187890aa6211403b870a80bb00b40d580dd00ba1fc405f405d800606ac02e87f115ba0d843528cc680bb0a6c1cd805c81bb000c01681ab13fe273410080dd13b6192c8598b73106e20fc81388450f6e1c2c21387c32562127427d8a030446160c0ba855308de262427140dd800600b40d589cd0402109c83e93c7140502fe0018ab519722b6203fc3eb0c3e095a016c07f255200b405f89dd0afe1fc446c8ab6817f01fc2bf88d901ba02fc03f92a9005a174c96a8aaa81bb0db405f807f0aaa15fc954802d07360d1c80c901b20fa405c0d680ab029e07e403583590d72174c5628ac715860f0c296848d0e16132c42440bf80fe4aa401689c301f211dc4e8807f0aaa4aa4016839b203641f44f589ed10de27a41e1852d0e223fda03fc003005a01fc24789e7013b000c04e407f805a03743c9807f0aba1ae481d80be81bb00b406e839902e62b9461a40dd800627c42e98aca817f000c4f880f30cc61c3c42687790e520b7423c93c115e9023e418822f00bf0ddc65e402d805a16ac001808f13ce00b402f8aeb19722c845d0807f164a1ae405f405f80be00b2047c02d25b603b402f808f174201fc35c8003017e11dc583407f8f2615741b692db03520e8403f408f805a017c3c9855d06da4b6c0d483a1011e0bec65e837916da0d5c12e86b905bd02fe82a928280bf1e4c2ae92db274a0db40d4901b0f4a067c184806700e207e436386d50db2126c02f408f805a000c96d80ed246211dc42489db205641f401c407f80e20d5c184837921ca087201cd283140500b601c802d0aaa1c4449985b10ace124c098848300fe2af455c83e7157501fe01c802d0e2224cc2b385550b62124c098807f09060bec0868e551e363bf46aa84bd064901fe49985670262120c2aa89c9138a0f9c4e3402d800601fc2a9817500722b044e6907d156a43dc56c836d0a8e00b495b407f8072000c56e8c1f158100e603f8553011e000c01c87f113cd00e603f85530072023e38889330b62159c24981308073174c001855302ea41f495b89db01560ec44ff836d007101fe03f808f0e222962047c00300fe023c592809f8d4a4182047c0ef00ff080403f85550076278c24f9283106e1f0c38884270b62124c4f0407f8006280c60f89e680ef1ae495b821b02ea151c15481ad03e601ac5d640398a8e00b610981f4801b154c03b400b86ee08ba002c3210726090a001c003000a25ec01c4003801a00140478b77005a000c04f800d000a07a4047861b092e01fc0058af3166e119410a865d108a0efc385838905461ae49bb803f0c6a1a0c1b38ca6807f0d6c12086370d05000e0068005011e01fc001800b007d023e006807f005a07a4001800b011e02fc04f8605158e16045ff86bd158502fe016800d03d2002c0018497143a037410880ab026a03b445f875c811f2b243028a48807f2ddc524402d801a0014005803f00fe2a440168b7714c900b6005803f000a00340f4861b10ba29ca006c785011e00b4006800b076e27440d2809f13da160407f80ad17fe02fca2940ff8a6615cc60c408f80160a9449684df125a00340058371076d00b6005803f136600b453987b509222a2a016c03f001626cc15284df1259003608c83df0016137c08c800b001a1fac45889e8801b002c08c8005001a0a6c422870b0e1a1ae432e839f06da0b1c2cc82ed27be023c4e1400b973e00b407f813f272607a42948581000a000c00584a717d221243af87ed0b2e17d42428b77143d002e03f80030016294209fc02d000a03fc9ca8003173e05a40ce922f01ba04fa0cec02d03d203fc9ca8003076a293c518848504c105a603f80032802296a09fcb77078d03fe01681e9173e00fc00280ff0a7a125c1b1823f01d64d2c320865d0c3615643428a7502171bb40f340ff973e00b40f480030a5200fc002807f142a03fc38192830d3a284c2c084a7141e4ca4a398bfd090a01442cb831b0fd6281c8138845198224d438540ff906e21043dc85970d5e03fa016c10b0fbe042c5cf813f005a4e540b480ad2726269c2c08bff0c46268a0b4c4ed2861042e016813f173e14a401f8169033a02b401181e30a7214f454b8581094e2ed440887ed0216299a0f1c0230a5200fc50785370922284c2cb88110b02129c3f68a07021740ac102858d0e06425434e842d17fa042a0cec03f0a6620ca0b4cb9f027e00fc4ad8998805b04fc5cf81a5005a02b42988169033a22f4526419d827e2e7c016943082d3069401f8a0e827f04fc0b48005001a0a6c32c939d2722) (ReplayFast.packedGroup 6 0x1192276c3610619138e26f83ff1c1d137e26584d5082a0ff470244d58832105c49344cb974e505420d84051ff9016638b80590a4d12de25b88a90c1e2e52264cba90921131674d81c51cf912f66cc8d9d081636820e9cbab097a07140e98e98897b36e40e48da2896f22a425b840d07ea381225bcdfb08023faa24ec56122e106761d48cc70f161a74815819d0df910de9c8870b0c2607fc6aa83ab181e1a8c3c586390e2a1d4c5f4880b0422127432684370ef912ae18c939308d10f261e494771bc50f261e48411080a3e6a252d3af094a3e9c20d8fa8894b10142038fb6894748ac3c542a98ed2162c2bf886102e22efc5ee400786d60c1c3c480070f15065e9c9815f89462824154815f14c2162c38881968947057c53090f50551065e90b81c304420c4c0cb8a7884430aa438882a902be29842c5921714e643d447484a282bf0aa40af8a0924fa1fc44d7419783124e5a0afc1c305521c441548a0902be29ec90a8a79032e26bc11080f10a9226bc5048a75010614ec6dc87711c99057e53a853502be3c6a0cbc2a9093216c40cb815f14f5065e95c82a882bf0aa40cb8b8f0ec21c9c2a78a7902be29d2251c2a90b1629ec53c8a090e222d6c53a8a770786128c1b583a1060e509c1179293176d128e4978a72856b1d5c3aa87730efe0ad20ebc3bb1b46074473441d5894624fc0eb81d51b25128e6d38eaf03a639aa248cbf516ba071460e4339871a00d419c448d863602749ca831e891710bc07c847689130c1c94f817317320e6427f448586b61352241c5fb0c021a220aec15d0425060e2bb81828007000c9cc448180062d420f5c00303d511ee001881488f3000c9e644778006289a236c003126111a60018a3488cf000c44544658006279a21ec00315d510d60018ac0885f000c520442d800625021f3c00313fd0f7e0018b4e878f000c5a243bf8006280a1dec00316950ee60018adc876f000c52e43b380062c921d8c00316110eb60018b4686e3000c56f436580062a9a1a3c00316990ca6001890a864f000c5694323800629ba190c00315b10c7e0018aca8637000c4e6431980062bd218bc00316690c5600189f0861b000c525430980062ce216fc00316750b760018a5e85ab000c50b42cb8006294a163c00313b50ade0018ab48563000c58142af80062c1a154c00314f90a9e0018a9a8533000c550428d80062a4a143c0031549098600189bc84b7000c4d5425780062c8211ac003151108960018b268447000c4ba421f80062d0210dc00313f1084e0018b2e841f000c58d41f980062bf20fbc00f00360adc3d241e99b8212ac78d41e381c6211a0d6c5170aee0bb20d5c58b102e305400041a58dfe1c04120419da8fe066e9b6870282eb0ddc8d2415f893e14b46004155822601fa058ccaf055e0ac4717409f8cba41d2013c027005e02c40af927d02aa05d494188410eb2486c055809f092e04e409a808d0f9a1f445df409fa4fa027a0bac003169621cc24b81751649055693e815482bf000c93e8b3512b22bd496d87cd01da11dc24740b1a4fa009c01780b102be4e540018b4f15ba2d2c4ac81a1160d057e0018aa1154a4a0c41b836d108a48c4544861b0ab2046a013d27d005e10d4013809f840a2da496d879307420db40d487cd03da206c07d856b06f20e24186802b178202340f890a9009e239415f809f104e1b645c0807082ab000c43987cd1511009e00193cd02aa066c0af9391272a1c345a786630fce009a0afc00315be057c56e419b80062a9c0af8aa482ab000c9e6895d15262cec5658b39084e127c958877d0ea220dc424875f0f7e4054108924f0e16089c30b815501ee247a0afc427278d05760018a9b272a2d1208dc00303ce29f2058c00315262cec59a8acb12b20572017c55303da000c93e802f0162057c0cd811b15b2015c2ac836d03ce2ad208dc5530235066e0018b4d06c2015c2ac945925d63154584411b86da046a0afc00316762cd4565805702bb068457a40b180062a4c5538aa112b215644398a7d15360674544402780064e44385870d0c2607fc560894106c2197ca2c83a9198e1cbc058878b004e066c0ae402fa4fa154c0d281ed005d022617c8ece805f000c0448acb00062b7c2a3836d0aa62b4c23f83e306c2057c4398ac1073e1c7c7ed8f8f0cea19f45b18fd9005e0a340d682cb1bd5057e0018adf15a60f8c7c88fd705f21c7c56040898a8e0db42a981c30006022408d803b06c20c74593411b86c2046a044c003086a12d459d815f165e05a43828703216611fc1f1848f0c821a7457a839f0e3e02244cb829b1dfe263c3cb41a58aa607b4001927d14de000c93e8a93154e0db421a816915120e7c1b08003154e2a6c38f8b5107c63f5c7c78fdb0cea19f417e8fd914fa0a3483a812b1bd506860ff8215204e211480982270e161c3427d894c833f2eec09341698402109c9188849109a213c3be87290eca05a20cec71f05fa09241d6417598520684093416f85fa3b520b4d2390cc603e423d414da1021e2202fc02d015a4b6402f92d6827f000c57a9283160d04ee0018af50e822c1a098c45523c503be5d1859301de248c2068ff481df1064a1f40938126000c66740dd80061e8a04fc00315fa079c59740938006276c17a89e680ff00b416a4039800600e44f8405d98da0902016c05d029a))))) (q (q (q (ReplayFast.packedGroup 6 0x16c10d809d02ba4e4438586bb020e1a741b08cc6820f032c23d93910e1a197438586b90aa607e41b6821b04461bdc8c786f90cee18d431b8241060231b42b0843681970a9c01180cb06de041c193848900b6084c1d682bb03f2090c01d820e857706841934213929e0a9a083c2a7095e032e15382bb0426032c1d68027098e0dcc19a83c7043e07e424f86a50c96041c63a82ef18fd032e19780cb02b90aee10982a7064e0d841b682d90576009a16cc2a71d9e0be417e820f099a07e215dc2a70a9a0ea43c4878b0ea640ac94183c70a4a129c02d86c517a50a9e15392dd05750a9e15d82a705b20ea49a587890cba2114918820f02061fe40fc871f05fa3e3c2398e5c85b30d9c16542bb85960c9c0b082cb06ce0c9c01d820f0d920ea439787890322409c422882f09f615142fa42a785960dac109939300b617a496e83c7125e0eb2017c0cb098e00ba105c9d3041627a204cc1910d720264056420b8046082c1af80c084170ea43c580232082080c876805a82c30d9c1d48979075a058402d9393000e2cb20b0c36702c225e405641618afe082c92a827f062608f42f0816104921c44760427f86ce082c4bc80ad02c22cb425c82bd167d098619b875e83eb0fac2ec85d703e907f625e81fd1d16106474641fd8826103474841f5a10a006400d876a83a7074c0f541f1877623c40eb41e98de21a1a0dec5690b59066e1d783f0827b07f430a40df8c6a1b1c33382650c5d005e65090270f12005a05fc5091cc9016e02d8a67054e43d4507836713fa1ae4153805b14ce43d450780bf037a026429b89671515016e02d89b50602016c1d58789204e07a205fc05b136a066c05f8a670ba62a041cf829b2736178a05fc0bf152a016c4da87751502066c38f82a715321c4406f84b10a9e283c09e8a8b06c627f435c830105b1037e15380bf152a016c4da87751502066c09e8a8b0a6e43d450740bf854e162c0cd805b136a19642498bef15021d8c54580df017e283c2dc85368337016c4da815f05fe0eac3c49027054e32e454a857d0e22066c507879d03d2299a0cdc2a700b626d454c815f19722a5417f83ab0f12409c5c78b5b14cd016e02d8a9903e2283c153819b0e2214dc545836b06ce3baa0cdc2a70af612642a790df14ce0d9c4bc405b854e152436492dd14ce16240f88a0f09321c442d4805b0a6e157c5458bd306d620dc0cd41f1a4fa0a9a0f4cca11369076e92a807e82c32a6492a8afa82b30f6c65583d88213082c15d4107884e49b494b40e181c210bc189810704ae04241d9815908ca01fc11a853318650566288815282130c4c08441078626041c1d98109a506210c39685330751041e18980e1085e042411a8435020e0ea49b5875f194211940a9c94f004d04265c9807e820f16043c4878b204e1d4c8158ca108ca2e4c11a9383004d038621a8201085a0d8c9c985e1046a089463383a90d920ecc3c4878b0e5a151481388452056328423290130322064c888870d0cc2197c01c825701ae038201ccb790e061a3c01c40e18d5e0c4c24b80e10caa10f2057d231086900e63bd86a30f9d00a60848261005202bc96e811d25b61d9c18a81a906da0e84083829b001a2b841df803906c2058424f8837107a2114414870a820f042405780290ece0c5405cc87308c902be014810904c2096c9c983150f761a743598d4502b20efa014c2c70052042412d826107424b74083836b042a211438586b92132047410a88450e161aec386846706ce43c4a2c92eb104a197c77180b9015e19240a88382820f00a412d826127260c52014c2c7021209840a983a306da4b5c08e800d0f264b6c1df855d0ad2041c0828029062a0d141f3846303cd00a60d4836d00524c4c0b381f503e235a4461415384c204240ff8465058e024c14b815306060dd440e415386da06a41d0829716da0d5c12e86b90cc60b6c387410983b6098418d81e908ca042400282c703421e52084c1ff062a4e5413f9459075220943c4803702a6042213fc361062907a601d831a83b70c6c130825b27260c5400383cc8007000c146836703b6057c17e8ece83b70d9c62b8ecf05f2030411a40038646070c0ed831306ce000c73a818903d2151413f90fb227244dc18e871684ff010c0278db11d6a09fc76741e983d20c8a001c323000607a62f083648007000c0a781db06ce151487e81910e5d076e0ed80030bc20d942a2836709be3c6c0e4872e83b70d9c0f4836503b614d415341e9862607a426fc36707521e2481386c92696404c113865d032203b447080f9046a445482841e986ce0ea43c490270d92070c7418189202615140c8852303d201b48a044d582ea0b9a0cbc19706310fbe31d8885005505ce0b981b110c50f961f283ee8997132c26f84d509c6380a2c8d07f2105071674b81c51cf116360d2897286a330a41a88cb28ae70c6485983168623094c87f8045027102c60588e30835f06bc18881c08adf15bc2b98f4b05163d9a2b9c28504fa3f022b7cf971fc60a047aa455b873e495a2a8c2e322c514f618c828d0c160c5a15ac39f1121083615a820c8a670d8424741fd854a14cc0fe80b3152914e65c685db00a240b229bcc67152d14ce05b81fc8a6345542d6452b8c6a18dc0d244ff85960d8c10944fb8426319c1e340b7816a02dc0af44f7a8b208d2277c30105f2) (ReplayFast.packedGroup 6 0x29ac3058ab082332f6c732411786d63992084c005113a424421c41078d621aac0d64087810e0012081d45905a9039e1b384ec819b132c00240cb89060f72020c10325b6010204fc8270009010690c809f110201040818507165607ac0658bdb062603341b38ecf1dc20bf41589459087e4baa066c2990442192c17e836724d1032e0818b2b03d601045bb8367189239148788ee308e64d2a04fd2190f9a040c59581eb06ce141c1d180cb2696027c29e40cb8f9a48640818b2b03d630a40d981b90a0e01045bb83a327260d944978287019641d414d843b0cca199c33a8351022d032e4cd811a80830e8c081902f0aba159c5bb8c2924321f34283836b16560d245f881eb0f4232cc5f6829b0542266c02081970c760b5c33980cb025a316a065c005025e013430684a08173093c6658061896e0012025c4a1000900f604e802880730f0c0024029807200a41838399040600f434e8703106e21149188465073e258a01ec03d058e012c01c836b060e00a41cc93370676091c030846501260a5c05c827501562d841f340b984520b1a030c03906d600a41cc8307067600d412d8c4b077e0604066839f1706047461b81b904c614bc24f81910636140c444403d807200a410185ef00960dac277803c809700e4014817300c100f661e825a807300e41df8315005201fc633825a807300f418a802900fe096c1b18467096a012c18d901b040217841d483e70f121e2c3969027108a40ac38590132696064c309865f0071012e014803d062a012c05c40c9814e217a01ec02901920efc2c182c7062a01fc12d8363007a04744bc831b074208f41248005012e01cc1f180871b91032618a802900fe096c01e892f023900f6014807f04b60c5401e8c67077d00f606582c7062a00a403f825b06c6129c01e8191075212e43c483e7204e404c18d81bb036a0324015834f07aa1514839403d80520b1c18a807f04b60d8c1d484b90f120f9c422870b0d724e2c18a802900fe096c1b183a90f12211438586b92696197481380cb0636089c076874b26aa11241a7803c81970b1c2328315005201fc12d8363192d03061cc89f680c300a4016811c80b7128c1d5402591ee1bea002c025019600144e9805b0e161674428402580b64e14060805b000a2ab480e802480b7039c08380610196042402d807f02320014556813d033a1dc417f8a1f01021c446f3419d80c2032c03f8a1f012e02043888d90827b039c08c8107000a2ab40128789108a1c340308cb9159a124c17f80cb0212016c03f8a1f08de025c0408de08233041c5ea81070196042402d807f000a005c5164109820e039c0028c070fe22ab2083c0e70d720014065806113a6271415c820113be041c02d82150342409c42280ad044e404c386858901da11c40c8865d20a21f0c88a93e2820f032c03089c5000a274c53889f3020e27a495489a31a8201849548c4b08b6304413f84e10b7d041e065806100fe268c633809913e9039e00280cb00c203044e983cf13be039c2bf8bf9185e041439c89e900fe268c1b184b916b627ca060c00501822fbc571810701cf001406580610e222d6c073813d1c59041e00280610b16032c2bf807f145a2fe461781050e722bb463385c715f1030603080250f161d4c960805b205632e42c585c501824a0c2e3800500c22d6c08c40c180c22d6c59440058182016c80d80610182016c1cd8107000a042418085c920f62b0a084c0610182016c0ed80cb012e07ac002836701021c441b58df2818304241cb802301960dac19b878b07560304a0b4109820e001403083010fe247241d58ac316521e2c2c590f50ea616e40844107820e01840b0c55506da1c441b0819c820f041c0b0805b03d200140fc820b17de2ae2105c10702c2016c0f48c6703f22b3c38e878b20560e6c03082cf053623f4381869d0e2248820fcc71d0f12409c650800483d300140f58a1f059e174c51c4161820e01849c981e903d6287c2498160820f01842c5844300b64e4c08381e9a7264e5452741078b7207aa002c0cb00c200140f489a32726319c38e805b13ea1e244228099138a1d0c08340998e3a1e2442283630bc21c2c04c872e83d30014065806100fe016c9ca89f50af623644e2803b0fce277a083d23113bd001603080cb13d2041c954805b072e43d41838369138a2ec400294172231041e06589e9054a268c08388e9138a082c01d89de820f032c4f4839700c2041c4e281e90b92016a0f4c205072e032c0119041066e277c3c58906820f032c0568061171e098408340cb81964ae4030416180c21c442bd85a90a9e159c5f488490ebe1e2c386870b20260ea432e86b906be1bdc342869d065a35140e381ea819701849238061019605840f481eb16b6287a0f4c06109320d9c030871126963bac32e81e882c301842a7871102c2032c0f583b5145a057617e8ede820f09fc02d40cba4fa0186065847b020e01fc165871d0f1221140309231041d0186065847b04360274083807f05961c743c4884502ba13ec22380ad0e161e3c3b684ff0096025c0fc8301010232e41248293043e0a44318920904ba370c11c80610dde13c413d91f71b910576065847b0436041c03f82cb0e3a1e248138ca1064d041e083805b0196301c10d410780b6032c23d810727260b2a083c107129e0eb2083c0cb08f6)) (q (ReplayFast.packedGroup 6 0xcc02082352462213439488492056198c017815f25060a1c223836500e2036432c8497213a24ec0c98425174901c61b28299084e064c2408474806700a4134802917de08d41cf802f02be0a6c04e828d06020eac96e83610f1e065c4fe934b0e7e1ae432e905f20ea098c076810504720b540408ed308d6048a017c02f051a00f4017828d01fe0da41838071073e4c8417e816f0066031c09391b7034609145dd836507aa43c436a83fa806700bc14680ff00e20a64859883f0f6e00cc240840882df00bc14680ff00e211f424b8299216620fc3db8033081101c6017828d01fe12bc038832281ff03fc02083cf046903fe017828d06d6000a038c2b9046900be038802f05aa1c743c4884501fe0104918823481ff01c401782d506c612e414c84970e3a1e2419186af02dd00be1b0831300e20ea425c87890f160a64813902b092e4a0c143802f0a8e0c8c11380ed10cd01c6014840b00520bfc96e836507561e343a7807105aa0d8c1d0802901fe0644195808303b903fe11580ed01060754395407180520bfc1d5878b20564a0c14392dd06ca51e435c8cb9053206a41b680710aa603fc34e81790df21bdc878867d22da0b641a540ff81fe00a2205cbd506450bce12482f3119d102621380bd06ca064c38f82fd1da5101e97792110179101601482ff056e005c2344403858e3eaa200c13d05190ffe7d18faf0596379a1feceff1dde0b1c78741778c26197c3818705258205da1fdc1931f5d0fe66f182cb1f3d0eb618a82bb1bb909be1d6826f058e0d147d3405d8a7e0172185c30b0d5617e21fbc3451b650fd6411837720e90b5e16b829b09a90f1e6da82bb1b6500b601680ac8147028c1e343ef9e1e0d4477743e79c920c6c72740c98af6129c92680c90af10f8e6d184fd1b690f560b38c028793064c70143c7889a10ca196c3c7065a088c6ee43c79bc20dd47ce42d985b2378418a8fa485b30b641968dde8787125c0f543b9801e0f7217dc04104ad0aae37285f88523153c937424b9b060a146c241ef8afe00b492280ac823703ac4e48155023505461dc871101d6272408d815514460c040408de701d6272408d8155012d046e07589c90602054453540eb82362ac41dc925501d629aa08dc1ef02362b5415e8a6b05fa05420f7c3b90e222b1c08d8ad5077215f424c927d14464e4c53580d70a8207ba08dc2a5023642cc41b884524622af41dc84990e2216f456d871f03260d047ff40eb82a20ee41488ac72726288c93e89c905f603ac55e4151877205444e48c0723920eac6078ab115aa1e243c58641092621143a98211015648c422f8abd237646a49d1415187720f0c558824b03fe24049c983ab1aaa303c10a878b0bda19144228753202a08440a882ab0f021c2c38686950e3619843e243c3878649dc55e43c38772092c9c98839181e4354563424ba4fa288a075cac701d629ac9c98a2302c20ee2075cac7073e0a6c1dc925500fe0e6c511836301d61904826824b0cba4d2a148c3970522272418083ab181e1e243c58641108a1d4c10892310156413455e4291852225ec55e42918522288c1dfd261120d0a4693e83b8848f1894a2841d9a4620eca0a7c4af029e0b542ef8234829f0e8425783ab0f1a1d3c3c7876d0f161d4c359836b181e40541088641029e02ac19f824717b6139c0ec852903d6021c1b3829125f60772001c00305a902f605e864b08890e56328839487770eec7818f1705763bca1ddc3bb06060d1477643bb9e020b1c77841bd8ac206f21d6cfa11f520aec7db426f9f3e0c0c7cd4269875a409c2f141e584de335c0f282231ef23e841348f5a875b32841914005883e00121c1c41d00090de6210800486eb10440024351882600121a2c40f000902160428004868311fc002433b881a001219cc40b00090cb620b8004865714d400243278a5a001218dc40700090c5620280048607100c00242ef8802001216dc3ff00090b661fe800485970fec00242c787f2001215dc3f700090ad61fa80048553106c00242a7883200120f2c4150009065e83f8196822f0c1c08b419b83ca066a149c3a107dd06ae0bf81aa83ef0e6c0fb4289853628120e4c1c9281109fe1cc894882cb0594154427b86f20caa13ad2db1255098628a869884bb0dfc19c425b8bf64312127c20117c908e62e08070834b0e7c4c14185834a2dba00dc01b030908a600283c921421292111c409000908868a7813c843f0c8c24683b884370c7c23b93930645084e0df810104c60ad2107c0e1091d082e17e82f9087907f629d800483f31b0445241f3869613cc2788eaa83d33a9c1a584f51f59075e2c485308107020c00241d5890e00120e9c5130a32113a0e4c2ff285d071e0e481c703ad072e02781cb068107360f981d28393075447a81c9039a365a0e5c0d11046196a088c111027103be0778004838f071c0e781cb1b3d06ee00281fd0ffa31820cec15f056e067416682af036a0ec40dd843d073e0c1c1b69147000e0c743a887ad106e0eac144828b202a1c0c26084c3000a0f8c21141bb85f2001c1d541b5806606320cec36d0632009c1b0831d0319065e878914905cd064e1f18004827b0c0404e81130756355460791c90f161e3c34e8641062e1d4c81587af175e084480a83090156053c2c0938303b2001405683c10106121c29a8c168237) (q (ReplayFast.packedGroup 6 0xf4014805f17de095a02fc003054a0c042a9858117de123c2168d5527221c343508436806f005c223855303da00b400182110ea61e2c81f8028801b003400b855303da111c0168003005200dc0598bef087900de1808838801b003400bc0170082044c000805f000601a49c98309006e123a034c0170082017c03483b7085e307c186405f8002000c034801700822da41b5808f0366017c0f5842f103e125c5958611177e1c14320898080bf0d9c02f40db84160eaa050c55707ba012a047c069002e0104047830700020e84102931323960d4c5ce90f10c564b1c0078d7104ba22b405086cf12d502862ab80cd038e0f0a047c3a104ed01a61d092d7011e0004034408f895e005a034c027002d00de918884920561c0c38285ed10a21cb43a981ff079e405410883ab006e12ec3be84290856109c32682c917c5017e1d48789108a07646629231085d005e01e8069002e00a402f830d00021002034c05f002e01a41db939300ff0004001406980be1a940148c67272a35540f5800305fe01a4234405f8052055400181ff060235541d591c90f121e2c422823b0ea640ac385870d0d1a05da00bc03d0052017c014815500fe0c7c00b830c80ff01fc0a88c6708ed01fe0148017076e07ac352901b080a355202fc7f1043d004e0fe832b07bd002e11283b3086a24dc12b40018002002c00982bd0079004e00580010026017c80d825480df13441ae406980520b3c5f7842e80c707cc0f4405f8002002c01483010026025c0428dae80270dcc0aa802880172d6c000c0010026076c2c5857f00be05944019017019e030c316800a8027000403f8155002604140144013800205540148041098e0e041978c4f00263b6c03182b1055e0c6421e83b1093e08c43968b7880c7192c18b825706c20db41794013a53608e47594001800201a401e801316d204140f5806f04ea03ec031827e80df021c6d740698b8a00060f580690602044c000806f073605ac82c406f83d601a418081130002440c82c4069800201a406a80e504a901a6037800103d600a42c5857f00d2028406d804d0092023c0a287110b5a0fb4378809e828b3b3c6d781d11ce5028601480a1000101be0d5806e820b0104105406f800201bc06a80410416039606780a080df00a4221802900d215fc00090ff01ca4fc40478dab185e0e8c14493b31b66164404f8db5056a36dc33982e9069209f46d8400183d600040ea90190b1615fc034808f047a2f740378299028a4fc40828449035636046d582ad13ae319c4e841ab810e07aa0a2c1d52032000404780691b5e200c8fc8377028a06ac768837505963b5c1f68ed285330754000806903d60c0482c41d5800200a4180849b03aa3b52000c00100260952000c58b0afe47e44018bdd06ee03ec000804324e9023e2bf858b011d0a5e6f48fcd06363f4a146cddd1bbe0b1c6f241ab8fb2134c0d54069851a01a4178930110050a362c58831045e019c1bb930a84ab010410585e925ba0a34759855904aa467c2e683eb0aae08a2146c20b04d20a1e1b08249027509a618685df091d096e2c185b3074908e6020820b04720c643cd82ae84730104124848f0cc60a5c489416ba616018c968407f80fe004e1cd935f0b862f8406a83350aba05ac0c593ad07424b7442a80130086014435f81390cf2155c039804a805f00bc0014235862a0c0c15d8daf1db245d4768422b88063f020eecfa31f5e0aec7df41bf878e0dd418a8eec836f0fe47d3416f8b4a309200ccb9109ba17340b78019210506c66d983391b75067619d8ef282fb48d48b491f720a105e66e08efd05963c2a0b9c713073a23ba0b7c5cf07a610ca0b4c3ef1b6d057e6dc83031b6905366dd83f71b7104f677e8f15056a3c2a038d2b900e103be077920f03c9034e1968f9f1f620cec6f14071807a01c40d886c90c8d01c60698071073e445405fc6c9111101c6069871706d644e48e8830706d61b24069871711120ddc05f91390a1e06dc038813d0b0e125c1da80ef266246ba069c07101a6125c2c3814d0cfa0dac35993aa829b01c406984970b0e04f61b586c90b3d034e03883070aba157c0a6815f06d61b242cf85f30a3a04f42c381bf0112004406980510e7604e20afc14d0d120dac364859f212602220a6c0710aba157c67b86c90c6a14742938545037e06dc2c3848507d2096c09c40bf9cca02fc2c09090827b167c2ae855f0a3a149c04486e1217250aa044c3fd01123bcc15a8f0281130ce416d8eec80e30dac03885830b0a509c2bf817303d626541b3808901ff0ecc12b834100723f3a075c227015d01c62c2817303d60d9c03840258aba157c01240718afe160c038858502fa05cc0f5899501fe3b940fe80eb00760eca07fc95101fe3baa093c2cb1be503fe2c18585284e19f47718ee1058e3b9a038c57f0079015e0ff83ab1aaa015c3c4878b0bda08ec3a98baf00e20ac41d886430e4a51e2038c3ab0f161d4c5d781ff0f1208ec6aa85ed0c16191414b83470f0251e4348835480af095c9f4843c80670bf40ce402f82ae04f2001c0ff00e20c8c019802f02be000c4bd823500ae0a640b481b506c9000e038812706be000a07fc28d01fe0b541b1812780e20c8c017815f00760ea40a6823481ff054c01940718066010411a802f02be48c4424902b00e20a3494487ba80e3) (ReplayFast.packedGroup 6 0x125c00080410016007c4a7836d0e3e001402c805705fa3e647c7867d058e3e5202cc4532122478c058405788fa126424b80010082002c00f894f06da1c7c00282fd1f19001615882af056e0ec401c8201084e0c9c0c992b10f5a20dc0028383027e01f4318828f284e0a5a00fc49703d6002c24c80410002007c15782b718ce0c641b5803786ce0c7200fc499092e010400581eb08fa007c33a803702a20c8401c8056806f0e7c1b382fd07521cbc4bc8d230f121e2c0c880ed20560bac17690b3222a0a541a388e1049d007e24c84970082002c01b847d03d6007c3208681009f19744b2401f83d6007c1de83210e0a319c41b811f062d007e027803902a242cc41b801f0971015e325804f884e110201bc49703d612640058001010e0d9c01b91fd009e0bf41578c670631013e33e86790002126409d8de71f8e3acc09682b31c6900de0058497214219f4339839f060e0dac9a3908d006e004e31a8673000204ac8f982ed020e3412005c39f00ae016402b800b07ca0e7c5f980df035a173c009854700e208dc403401380ae0e7c24c80130006000424b81eb06ce013c33a83a905da4e4c3c5837b066e14f2027c0031dd60dac0ae84aa8017013c034800b0cea199c33280718aa60db40d340698ce6002a031cbf31375002e027839f16c6015c17582630015013e02b8013073e000424b812f28b62dac02780e9009a027c02cc67305d60bb4132838906f60e3c5f986370b19013e02b849700260004097945b16d60e7c5b18673009d015e02c82e100d2015c09584970cfa018a034c0fd020204ac005405981fa0404095839f092e164402c867d0016018e0f580871b81016607e81010256125c005804f809e07aa02bc12b04bd004e2c180130252264c10c401380260e7c2ad82e705da199402c8057094e04bc06780c309c20d3c46040598b0604b495b821902fe025202bc0410932163c2c1820304b604bc1bf80a3225a0f42009c5830406010424b849906f60e4415082a30866015c0968129019e405c12d816d04c619cc009817d0b1e133c26e804a80af0dec9ec401384261384895807a80170db439940018002015c005400180160004009812b025a25bc9cf83f48027125c0f58001222a004c027c09f212200ba009c49900260e5c0738377092e07ac0058001222a19e4339907502520b0c84881bf010e010e6d886f11b71004e24b800b0536000488a88fd013e19e4826937f204203140d2400b8002002c0358b810ffe04ac88a8013124a25bc02783051d6d004e24b8001001651c42e6806b17021ffc095911506da02341ed804f1dc63b4c1458f028017125c000800b0cfa2e040079173222a05e2005c4970026424400581eb005f021c6d58dbb050236ba005c0130932125c0008053001605ec0c68026802700bc000400ba22a080c06a839b26be2f8410b812f0abe15742b181cb25fe1d1405288db1136016405040018002002c034800b0002018c24c849708fa01e403f848e801701cc096800b011602341b680430cf6004a021c397058a05d47a988ae80271ad41cb8017057e0b14328801309a247141ac4017853e13448b140138cf20e52005c4990002000c24b81eb06ce49041d4400180e604b409580630932125c1cd80170002232c9af8be1008613ac0f580950abe157403681f700e2004c2ab800a80e301c45f0400b9a3e1ad41be851f00160b4433786750ce6142c0ba83330d8e061203fc00d062e063c18f407980064e4c0f5407380f209ca034c8a3004d018e031812b025a0b5a031c25f0cf219cc82f82eb025205d202fc109222a23ea02bc4cd12f6054a029c4990019013e02782c719123bda027cf1f08e6393a01bcfdb024e3f52017d115013d006e01c864b055d005e0968216801b005c223801b005e013c00680930bd2000c0ff8037076211b421e82b1084e198c9188849109a1d4c81581410efa1ca405d403785ea182c12b400d809e003401781eb0036005c2238037005217a4001914f00ae303a027c00d005e07ac020802900020c041108002805f006c006804f008200a401e80010602039c00184ab0166040c200802f04920832027c00d0036013c014803d01260eac3c5807f0ea64b04255404f802e17a400d8003001a082c06d814f0f1615643a9902b1d664d9c134401b801a005c1168037005201042f4805f03d6006c320800327260664247401b801a005c01b802900be07ac2f48003008208b4223801b08fa4e4c24782df062e198c0c9842724661c3200dc00d002e00dc014805f03d617a40018041045a111c00d800f01a20b0c029804f008a06ec0ab848f05f209a200dc0370052010400b822d003606e40d9863b115e0d345df80a9058604cc21885fd0d0619a42e68258803700dc01483a1003603ec06282330ad20a7200dc03700520e8400b805f0bd20104116800d088e018c00d8bad06b20d741c4827b028e23e4160868923521bbc273401ba1e2006c34187ff0c4e19a42e7806b07b6018200dd465170245cc119801b0ace15745b884e880c700dc014804110f2018c5b4919080c72da4149405f845a256201bc00d0226005c22380ad074201cc0c98097010a36d2006c017088e0e840d4855303da00a40568301001a00dc14d819700c61ae4014830128f100de00680170aa607b4223802d000600a401b80b5005a)))) (q (q (ReplayFast.packedGroup 6 0x182010c01b0052000434286df0d05007600d8029003a0994010803b00aa19040068705106e00e45f9853f059a4a6c9dd82b703ce0c7a02ac39f000217940cf403980760074132839f003600a402a803912f614fc013830f0b7500e602a80030c82008401d8705106e015c00e826304ca00349dd811b056e4a7417e831f036a41c41b894110072064c7cd4055803600a4320802100761c1441b8845003a098c000809b007e4a6ca08839f003600a4386870b0cba1ae45b18bbb08ba201c1e8817100a9015e010800d27760c8201dc0210c8200ec3824053861e06bc5ce403b801a20dc421872d07524eec1b3847680430d7c653401d803600a4010801d0cda18f4335803b00a6084c97680570a8a008400e866700a6006c014866b0cda18f401d821325da015c37484ad06b60004a08808880af0dac00d8029000244dc0669381236a011c0f24053803600a4010801d0cda18f4335803b0cce0db41cf8001001a1c7c029855717e60904241808880a71bcc06685ff03360904187806e8077006c01480010dba1344241860303c90076010801b0052000400e86db0dae1a1a00ec01d003600a41758101073e0ba41c4802106da00041ae805300761a1c37786e3095a15dc30080ee80770e7c37384ad0075014e00d802905d604041748389001a45240e0814b00a61b9c34d803a80a7006c0148001001a1a1c377819b0199007600d802905d604041cf82e907220e2482f80210d8e037c46285cb1782006c01480010c6a1a1c377836d0c8200740e980ee8043008436386670b3100861cf8053004200ee31b866b179900861cf805300760082029c6c3274100ee28b86031001008600d8029073e000434382e920be16641c4837b0d9a4ccc1f04013801a0c7c6338150800f0034003801308ee0efc21a4013800e004c9a59281001a0d9c2454013800e002432e80130042466c34186410416303a010c00d003600a4010803b041d0086625839906d635041da942506161434476401383d6004c32e8201001a198432f8427007610b41078c4b06d60ecc01086830c821c1441b883f204e211435787c30f6e089c80981950e16498c349814301ea0f12010d0a106ce03fa009c03b04ad001e0048013000e0e7c1d4878927361e2c815801b00520c741bd88a704c618cc01080d7122a45040994021803600a418e836b05460e7c9a5865d16c6229c131826503d615cc4bc8c6700420d1c00a83bc8043319c25c823f00c60aba003c01b005218cc1cf820306be039c1cc83070e7a001c4d48181020e008499989770bf200ac3418c23186d004e004800d08ee013c00d80290c66003415b839f05d62d8c131836705fa004c06b858502662f0c06080dd1d650026006801b0052000c004805308ee04d4055836728b1014e4a7801b0012000c014802706d2003400d80290046014c09980ab04221d443ad8845108602bc3868703073e1c7c121865d0d3a02e468282ec80a700341b8819300460da485b8053086a090c15b82fd042a397c39a8fa480a700341e782f900b60ada004c003003600a45c487510ea61e2c0ef801b00520034004813501561d448139013044e42d4422848b171e13dc0e786af0e1a08941af8f0d0cba25445e840098ea2409c11380f7202642d43ad8843001a11e411d88450386014c385870d0e061c14070868d0cc2197c23885ed00124ac4353405386da4eec3a84041a3e25074873403f81aa232c09c403d8c6e18d428685170e6200fa00fc2fd1879006e04e800d0602006c83d831e8037006c0aa8003001a0c0400f83291aaa47249c88c07181e1c3435186a108ad007e00d815500062084650401b80360c040408113255d006e00d800d08ed006e089803d18a21e24005c0e70751001e380839107260dfc1b5861904a1001600289b70016271c00d89eb06d6001c1d5801f245625ec44c89e0803f00144db800b138e006c4f5800707560dac4ea86a90391001600d89eb0016271c183836b003e409c8a38227073e001200fc01b13d600a495481eb0f120f3200dc029003605840f5401b8016271c0148c67013227ea005d2dd015a002c4f580290b16006c0f5892f0b8e27ea00dd0f50051002e014800b21ea07aa005c029001617144db400b86ce4e4c43d92eb198a331c2f6934b13fa18e430988fe800b03e44f04001800a126424b80010016003423e801a801700140058499092e11f4029801f04ae109c859883f0f6e02f40018c4b041d007e48882f500a6126424b8d170641006e15882b7031e10f2009c2fd074e1e2c81590b30642336c17d400b800a126424b800108fa003400580130c9642cc41b883f108a1edc0ec803924c5004e21e803b056d002e12b82b105720c82002c47d0932125c00080410016007c4a7836d0e3e00141cf80570026006c17e80590cea19ec5b1805f1f4209bc14786d5051a023422e405f8c4242448f1856f1d660a0c159824a80b33e8c310805e803719f485082fd1f45004e02b847d0932125c00080410016007c4a7836d0e3e00141cf83c105fa0d8402c86790cfa3f1c1ff801b00260c5a02cc47d0932125c00080410016007c4a7836d0e3e001417e80591f5e0b1c7e24059803e253c38f83c108fa126424b80010082002c1b6800505fa09bc1cf86750cf61b545b1822b1776006c4038347032612a202bc47d0932) (ReplayFast.packedGroup 6 0x3203ec4c903d501e603c814c80f70ebc0e640799e2e0dd4779407782be0aa418d8f0080eb010c01c809080e7043c0fd40719c8e39341a28e4e80df090428b82d280d7002c019400382de000a034c2910005019e064800280cb06f4001406383ae000a030c1590005017e29c800280b7127400140598b7a000a02bc5f100050156282800280a7488c001404fa42a000a024d2170005011687a80028087162400140418b36000a01fc543000500f62a580028077152400140398af6000a01bc58b000500d62498002806716c400140298b5e000a013c5ad0005008e2d3800280431684001401f8afa000a00ec5550005006e30f911506860baa00bc54f00050056001856b0ac600342d68575072615c40b7400d801a005400d8017000615542a781890a92124c29584990c4242dc1728c13180a0b1c60440178006006c00a800d0aaa153c0c480350722044c24981eb11c60afc5fb801702b5006e001801b0aaa124c0f5808316bd006e0018015001a15542a7818909320b945fb4017816e2e6a00ac003001a00d41c688cd0932000c2aa854f1ae2000c89d8549092614ac8ee8016801b000c2b1821d001a312c098852b0932005200bd085013d005600192a9012e31745af835118e5004e0098002801b000c2a780030ac6405c2d3800103de062c2a490850006158c10e8131202e01242d3800103de43a40c5913b001a027a009c49303d500361c3838d0db21bc41ab400b8e22000a003c1b7000e0eb47cd4009837e36e478082cb1de1001e0db83ad06ea377a001c01b005200040058015000e000c004813901a203640f5800d28ca45cc0438daf1b5a36cc6db82710446010a006c00704be006c0148001000e04e4004800b0e2e466403084590d050026003801b0052000409b400380260074005830706de00541cb801b0052000401f8003001a2ec400488490ebe03b4075401380160632003c0150016006c0148001000e004c0c68016803b005400d80290002005a009c00b000e00340738012802f00fc0134007803a005400d802906d609340058307072e0004006800709121e7c045858f076a161c00f80170ffe2e0434186410e0a20dc8138845015e089c0768008803f022c3cc8307072e2e2c0f081a304ba0cf44038135014e1a5a00bc01506d60c1c6bf8017003600a4045839706b21b1c361853f058a03140b383d50da20cf2003c01b0052000404a8067000d007600a836b049a002c0c6809507e201ac89c4015802a007400d80290002002c105801f0042008c1b5871700ca00cc035818d001a025432d8006806712a416d82ef1bc9008e000863528ca51c409b402186d60c1c89c8801017e0ddc8c982ab023213ac069401f831a0dac00f913900423d2402283f0803b0054005836b0416006c0148001003a007c01080411e9100865ed836b060e47cc06982ab0db20ddc444401f97b61c5c00f80612362003c5c0401f84ce47c200ec01500160dac105801b00520004759801d050a0a0c0108717003e37940328fa928e2189c2358fc2803f002c010801b0052000400f9465026d0086005820b1d6600741358283002a0dac4008dd1003f002c00a836b060e003431a905728e2007c01086e50d9e01d40118377022d008e005820b03b9008619f8be710d9007e1b586d30dbe135a00ec01500160dac1058ece802b002c105801b005200040068015031a009c28883111d66083c06e828705720c6200ac0e700160034009c4e5041d002e00d80290026003400a801f0cba008430d801d08ee0b74234870d03422144001872d057a002a00ec021003600a4000801d073e0db401180330d121b540cf403386da0e7c000803d0dca01dc5ce874714fd008e010801b005200041b68bb30c36007c332839f004614ac31b8671007a134437b830f0d562e749ef8551073a1d1c9f04023802a006c0148001003e008438f836d1766031c30d839f019a022c403802303460914171817304f1008600d8029002607ac1b6801f0cba0054006871f004200cc0c9803706820c84158870d05fa06844248f8f000640ac1b0809b0ae500de00d802900023bfa019c34709f20ec2010c97b116a009a00fc01b0052000400e839f0d0a1a0c5b186d30dd61bb431b8635003e2eec4038021022206b2010c01b00520074000868300421a1436986ed0b32098c1cf801f177600dc5b1880708ba0054a3386eb17e601dc114855f00660f443f74033803600a400f800d004e25ec0194037800200f41f48a7f00ed007e00d80290002007434186850da61bb42cc826300420e7c009800d03d6014c01e4015803600a4000801d0d92084c00a865d003e253c073934a803f1b24009800d036a0dac8e0895508ed004e00d80290002070c00f8013073e02fc01b9199000d00de00f801b0052000400e86c904260056341908d0c6a18dc00d802900020074364868500421bac25691330305004e01b801b0052007c000801d0d92084c846863506ce070c0068007075203b407e8789204e089c10d80132696151403180150cba1a2a01bc01b0052000400e804f0d05007e01c836b12f6003401b801f056d00e60e18367003600a400683a900721e2445a9081043500e600d8029000200741d48789204e00e40068007269603b432e82270d0a1a0c15b810b063d00e60008bd704a6467c8fe800f210a)) (q (ReplayFast.packedGroup 5 0xb408e832b00063932016ce49005a36241f3831505ee4282016c621007e01d2015c02b0002043401a800d1c36392472388e305963622015c001021a00ac010c029004100ae01a8001000a391c21f80810cf23942014c00d00990086006803503d6020c000810d1b11007e5ab8b59006a00648419085211a362c2eb8d8f01460d1402a8d8c802717645c381f8801b000c0068001129e02b4006801f006a004c8ba88c70929004e01483010042253c0068001005a00d40f1801f28ce19cc33c8005008a412c0094029929e003400f9467006a3b4c11a8ed68043253c00f94670011007e4a7800b003e0db437d86fd246a01cc025401f86da002c00680350dfa007c023925c803f253c85b83ba803b03cc55d401383263244710843f1e09003e0018032801b01ac001c03b0026000c01486f10dde0034007806d0079003601486f1001a004e001801e801f05a404281b0801b0224001c03b003a005c0208021001a000c85b8035210a003c0fa82090406081c03e8d710055000e00080290de200740098051013e058c00140138002007404b805b00521b7401880010de200ec00e80ad07c6004c0e2831b0989016e000801700521bc4028809f0a120d241364051803a025a014c051007600a491a90f106b101461f68029807600a4000802300fe02b2026c001012d00a601480890dd604f2014c0510076007400b801f000600a4026803503d618840f8404d801a008402083af07ba0f642e8844b024100a600f800d0042010401180510076005c1d0822f011a01842258090803f005c005805b00be1b9436c94252142013400f802908c2159c25f850c80bf002c0458093008e017a049c00b002e032a028c205002e00ec00e8093075e50941ec803500a1024e00e81630ada0e142b2838b002e17dc1ab86d90daa18ac04983cb005212440094093801e098c1ee926f07b2173c33480350cfd01de03b8dba811f03c41924069901a0472028c03b00a2091c04788090016017a028c01d0016005c047867f00d2424c02840918af21a5c13086f4811f0fb4044408582d20a9c0ce405f811e021402f82ef1c25023e8058fff0636383202fc2db010901461d78037005100f641d868680070034010804123ba014426c84550896114400185d100be052401e84b2811b17ec00b803507ad0186010804107b20f5c00885d10b9e1754219800280bf01440a487f5030d00665ef804300320184008800f210622ac2e683d709b6017a045c03b0115006600c90a88117005c84283eb0b9a0ee2042d005054e381a040ce49058e393a03cc14d00f20d441548ef080ff064c7854003800615e4013800d86fe) (q (ReplayFast.packedGroup 4 0x5c0034011800a47448e787f2800f003404b93b1000e01749f84009806a000c00681eb000202b4a33832b012e0f22002c003002200a400280190ce6006c0044019800601e200bc043000619cc00d86370c6a4ec40374011801a00d4848802903d600bc01a800d0cfa42844639173002e013c03d4005800a00049ff801f006a0014008801d001a07ac041847d0006002c1d580191aaa1e243c78125181e1a7442287af087e1c3438584730d7214041bc401f8022003401a81eb010611f409180198e7e1e3c1d54011800200144e08035001a0efc0f54005800200d4002800d03d6004411390270f121d7c815923707521ae41af87030d3a000c00586f68023000c00580591e360cac03440058002004400288b90002003401a81eb1286025c0438db900463702002c011000226b40068035000a109c4e081eb08fa101c4df93932462270c91e884880230004006803503d6004400c8083000636e44718e25022a3b5a00cc32b03fa01a4047800b009d0046000810d001a00d40f58021003e020c5e58bc91b12006448e90b700da1d3400880711156015200fc0210002043401a800d17962f2400c8e470056386c07188e3211a007c1a88e4e80572f2401a8bcb0032391c0008005087e394433c800300e10086010802b00020434006803503d6) (ReplayFast.packedGroup 3 0x5800f001a00d40f580870002000c002800b00ad00060018035000e002400090b717be01e2000c00d006a000400480ad000e000c0028037002200e40058026802307ac1958013079100260038003000a00dc01a800b0092002400880138c420eea008c003000e01dc004c00b000a00dc0248053001a000488a80130022002428d868107e64f240128331012e09b2004c009000a00dc1028035001a00043f985e70e3218a43de932d00ce14840c381cc8023001401b91ef289a455a004c37f0029001e0018005006e00d433e802700ca00e485080090022018c30e8679000219cc00280370c6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34234 : (runProg 6 (evenMask 217) (s34234,get4 s34234 0) p34234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h39 h46 h62 h63 h64 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34234 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,Z7776,(R u1 Z6 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4883,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1825,Z6190,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z6848,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u20 Z158 20),Z4023,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1002 20),(R Z5105 u100 100),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u39 Z2032 39),(R (R Z6340 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z332,Z4225,Z332,Z332⟩,⟨(R u32 (R u20 Z1218 20) 32),Z5475,(R u32 (R u20 Z1218 20) 32),(R u32 (R u20 Z1218 20) 32)⟩,⟨(R Z2211 u47 47),Z6504,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7454 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z504,Z4602,Z504,Z504⟩,⟨(R u93 Z1489 93),Z6010,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3589,(R Z7611 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,Z4928,Z724,Z724⟩,⟨Z1841,Z6238,Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4068,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5160,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2095 45),Z6382,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 Z2953 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z372,(R Z4332 u100 100),Z372,Z372⟩,⟨Z1327,Z5554,Z1327,Z1327⟩,⟨Z2238,Z6548,Z2238,Z2238⟩,⟨Z3326,(R (R Z7476 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z539,Z4738,Z539,Z539⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6050,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2472,Z6758,Z2472,Z2472⟩,⟨Z3641,(R Z7646 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4974,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1945 u46 46),Z6284,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2734,(R (R Z7068 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z273,Z4124,Z273,Z273⟩,⟨(R Z1143 u88 88),Z5230,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,Z6424,Z2152,Z2152⟩,⟨(R u124 Z3028 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4401,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1358,(R Z5756 u100 100),Z1358,Z1358⟩,⟨(R Z2267 u60 60),Z6586,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3397,(R Z7500 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z560,Z4770,Z560,Z560⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2497 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3684,(R Z7673 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3982,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z962 u27 27),Z5058,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1974,(R (R Z6314 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z7111 u88 88),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z293,Z4166,Z293,Z293⟩,⟨Z1186,Z5418,Z1186,Z1186⟩,⟨Z2183,(R Z6464 u88 88),Z2183,Z2183⟩,⟨(R u124 Z3090 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z478,Z4451,Z478,Z478⟩,⟨(R u32 (R u20 Z1424 20) 32),Z5974,(R u32 (R u20 Z1424 20) 32),(R u32 (R u20 Z1424 20) 32)⟩,⟨(R u109 Z2315 109),Z6630,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,Z7546,Z3463,Z3463⟩⟩,⟨⟨Z593,Z4817,Z593,Z593⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R Z6821 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3737,Z7712,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R Z7802 u64 64),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4906,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1829,Z6200,Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z6856,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z163,Z4028,Z163,Z163⟩,⟨(R u20 Z1006 20),Z5110,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u39 Z2039 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7248,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4232,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1286 93),Z5494,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,Z6518,Z2220,Z2220⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z508,Z4651,Z508,Z508⟩,⟨(R u93 Z1493 93),Z6020,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3614,(R Z7622 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z767,Z4952,Z767,Z767⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6248 u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2615 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,(R Z4083 u100 100),Z244,Z244⟩,⟨Z1099,Z5208,Z1099,Z1099⟩,⟨(R u109 Z2115 109),Z6394,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),(R Z7336 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z383,Z4336,Z383,Z383⟩,⟨Z1341,(R Z5608 u100 100),Z1341,Z1341⟩,⟨Z2242,Z6556,Z2242,Z2242⟩,⟨Z3335,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u91 Z544 91),Z4745,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),Z6058,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨Z2482,Z6772,Z2482,Z2482⟩,⟨Z3649,(R Z7654 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z894 20),Z4985,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1950 u46 46),(R (R Z6296 u16 16) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2752 62),(R (R Z7073 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z281,Z4135,Z281,Z281⟩,⟨(R Z1147 u88 88),Z5241,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2159 u46 46),Z6432,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7417 u16 16) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4431 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1394 91),Z5796,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u124 Z2274 124),(R Z6597 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3424,(R Z7506 u88 88),Z3424,Z3424⟩⟩,⟨⟨Z569,Z4777,Z569,Z569⟩,⟨Z1733,(R (R Z6110 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u49 Z2504 49),Z6797,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3707,(R (R Z7684 u64 64) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),Z5064,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u39 Z1981 39),(R (R Z6320 u16 16) u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7173 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z298,Z4171,Z298,Z298⟩,⟨(R Z1196 u88 88),Z5425,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2187,(R Z6474 u88 88),Z2187,Z2187⟩,⟨(R u124 Z3094 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z489,(R Z4556 u100 100),Z489,Z489⟩,⟨(R u91 Z1442 91),(R Z5982 u88 88),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2319 109),(R Z6650 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3495,(R Z7556 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z601,(R Z4828 u100 100),Z601,Z601⟩,⟨Z1789,Z6148,Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6829,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3756,Z7734,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4912,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1833,Z6210,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z6868 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4050,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u20 Z1010 20),Z5121,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z2048,(R Z6356 u88 88),Z2048,Z2048⟩,⟨(R u49 Z2902 49),Z7266,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4314,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),Z5515,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,Z6533,Z2229,Z2229⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7464 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R u93 Z1497 93),(R Z6028 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z6747 u64 64),Z2435,Z2435⟩,⟨Z3618,(R Z7635 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),Z4959,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 Z1917 109),Z6257,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,(R Z6971 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z256,Z4094,Z256,Z256⟩,⟨Z1111,Z5215,Z1111,Z1111⟩,⟨(R u109 Z2128 109),Z6406,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2987 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4349,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1348,Z5618,Z1348,Z1348⟩,⟨Z2247,Z6570,Z2247,Z2247⟩,⟨Z3352,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z548 91),Z4754,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6074,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2486 u80 80),(R (R Z6782 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3671,(R Z7660 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,(R Z5015 u100 100),Z929,Z929⟩,⟨Z1961,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1961,Z1961⟩,⟨(R u120 Z2764 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z285,Z4140,Z285,Z285⟩,⟨Z1154,(R Z5271 u100 100),Z1154,Z1154⟩,⟨Z2170,Z6440,Z2170,Z2170⟩,⟨(R u124 Z3081 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z460,Z4435,Z460,Z460⟩,⟨(R u91 Z1406 91),Z5918,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2281,Z6606,Z2281,Z2281⟩,⟨Z3451,Z7515,Z3451,Z3451⟩⟩,⟨⟨Z579,Z4800,Z579,Z579⟩,⟨Z1737,Z6120,Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R Z6806 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3716,Z7690,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z994 20),Z5088,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u39 Z1993 39),(R (R Z6326 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2871 120),(R (R Z7189 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u39 Z309 39),Z4196,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1200,Z5436,Z1200,Z1200⟩,⟨Z2197,(R Z6484 u88 88),Z2197,Z2197⟩,⟨(R u124 Z3098 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z496,(R Z4567 u100 100),Z496,Z496⟩,⟨(R u29 Z1477 29),Z5990,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6658,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3528,(R (R Z7577 u64 64) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R Z612 u80 80),Z4833,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1815 u100 100),Z6164,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2530 49),Z6836,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3761,Z7742,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4922,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1837,Z6222,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z6882 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4054,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1065,(R Z5151 u100 100),Z1065,Z1065⟩,⟨(R u120 Z2076 120),Z6366,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2933 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,Z4318,Z359,Z359⟩,⟨Z1317,(R Z5545 u100 100),Z1317,Z1317⟩,⟨Z2233,Z6540,Z2233,Z2233⟩,⟨Z3320,(R (R Z7472 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z525,Z4733,Z525,Z525⟩,⟨(R u93 Z1532 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6754,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3633,(R (R Z7642 u64 64) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4969 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1936,Z6270,Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R Z7000 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z264,Z4103,Z264,Z264⟩,⟨(R Z1119 u30 30),(R Z5225 u100 100),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2145,Z6414,Z2145,Z2145⟩,⟨Z2999,(R (R Z7403 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4369,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1354,Z5633,Z1354,Z1354⟩,⟨Z2255,Z6578,Z2255,Z2255⟩,⟨Z3375,Z7494,Z3375,Z3375⟩⟩,⟨⟨(R u91 Z555 91),Z4761,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6084,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3677,(R Z7668 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3973,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z933 u84 84),Z5024,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1969,(R (R Z6309 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2776 120),Z7100,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z289,Z4155,Z289,Z289⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨Z2177,(R Z6456 u88 88),Z2177,Z2177⟩,⟨(R u124 Z3086 124),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z472,Z4446,Z472,Z472⟩,⟨(R u91 Z1410 91),Z5960,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2306 45),Z6616,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3456,Z7524,Z3456,Z3456⟩⟩,⟨⟨(R Z586 u16 16),Z4807,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1760 u100 100),Z6128,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3729,Z7699,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z998 20),Z5095,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6332 u16 16) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2878 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4215 u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u32 (R u20 Z1206 20) 32),(R Z5466 u100 100),(R u32 (R u20 Z1206 20) 32),(R u32 (R u20 Z1206 20) 32)⟩,⟨Z2204,Z6496,Z2204,Z2204⟩,⟨(R u124 Z3102 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z500,(R Z4572 u100 100),Z500,Z500⟩,⟨(R u93 Z1485 93),Z5998,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),(R Z6672 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3540,Z7591,Z3540,Z3540⟩⟩,⟨⟨(R Z616 u80 80),(R Z4863 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1821,Z6180,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6841,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3765,(R Z7758 u64 64),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R Z7781 u64 64),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4884,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1826,Z6192,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z6849,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z159,Z4024,Z159,Z159⟩,⟨(R u20 Z1003 20),Z5106,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u39 Z2034 39),(R (R Z6342 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1254,Z5476,Z1254,Z1254⟩,⟨(R Z2212 u47 47),Z6508,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z505,Z4603,Z505,Z505⟩,⟨(R u93 Z1490 93),Z6012,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z6720,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3591,Z7612,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4930,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1842,Z6242,Z1842,Z1842⟩,⟨(R u113 Z2612 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5172,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2096 45),Z6384,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u62 Z2964 62),Z7307,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4333,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1328 u30 30),Z5566,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2239,Z6550,Z2239,Z2239⟩,⟨Z3327,(R (R Z7477 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z541 91),(R Z4741 u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1593 93),Z6052,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,(R (R Z6764 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3642,(R (R Z7651 u64 64) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1946 u46 46),Z6288,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 Z2742 62),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z275,Z4130,Z275,Z275⟩,⟨(R Z1144 u88 88),(R Z5237 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,Z6426,Z2156,Z2156⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4402,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1359,(R Z5768 u100 100),Z1359,Z1359⟩,⟨Z2269,Z6588,Z2269,Z2269⟩,⟨Z3413,(R Z7501 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z565,Z4771,Z565,Z565⟩,⟨Z1723,Z6102,Z1723,Z1723⟩,⟨(R u49 Z2499 49),Z6793,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3703,(R Z7674 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z979 91),Z5059,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1975,(R (R Z6316 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7117 u64 64) u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z295,Z4167,Z295,Z295⟩,⟨Z1187,(R Z5421 u100 100),Z1187,Z1187⟩,⟨Z2184,(R Z6468 u88 88),Z2184,Z2184⟩,⟨(R u124 Z3091 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z483,Z4452,Z483,Z483⟩,⟨(R u32 Z1425 32),Z5976,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2316 109),Z6632,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,Z7548,Z3464,Z3464⟩⟩,⟨⟨Z595,Z4819,Z595,Z595⟩,⟨(R u39 Z1770 39),Z6140,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2519 113),(R Z6822 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3738,Z7718,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3810,(R Z7807 u64 64),(R u1 Z16 1)⟩,⟨Z671,Z4907,Z671,Z671⟩,⟨Z1830,Z6202,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6857,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z172,Z4029,Z172,Z172⟩,⟨(R u20 Z1007 20),(R Z5117 u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2041,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2041,Z2041⟩,⟨Z2893,Z7249,Z2893,Z2893⟩⟩,⟨⟨(R Z349 u103 103),Z4233,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1287 93),(R Z5511 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2222,Z6520,Z2222,Z2222⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z509,Z4652,Z509,Z509⟩,⟨(R u93 Z1494 93),Z6024,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6738,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3615,(R Z7629 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3855,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),Z4953,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6250,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2616 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,(R Z4084 u100 100),Z247,Z247⟩,⟨Z1105,Z5209,Z1105,Z1105⟩,⟨(R u109 Z2116 109),(R Z6398 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),(R Z7341 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z386,Z4343,Z386,Z386⟩,⟨Z1342,(R Z5610 u100 100),Z1342,Z1342⟩,⟨Z2243,Z6560,Z2243,Z2243⟩,⟨Z3337,(R (R Z7484 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z545,Z4746,Z545,Z545⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),Z6062,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2483 u80 80),(R (R Z6779 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3651,(R Z7655 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,Z4986,Z908,Z908⟩,⟨Z1951,(R (R Z6298 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u62 Z2754 62),(R (R Z7074 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z282,Z4136,Z282,Z282⟩,⟨Z1148,Z5242,Z1148,Z1148⟩,⟨(R Z2161 u46 46),Z6434,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u91 Z3041 91),(R (R Z7421 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4432 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1395 91),Z5797,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2275,(R Z6600 u64 64),Z2275,Z2275⟩,⟨Z3427,(R Z7507 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z573,Z4778,Z573,Z573⟩,⟨Z1734,(R (R Z6112 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z6799,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3708,(R (R Z7687 u64 64) u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z991 20),Z5066,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u39 Z1983 39),(R (R Z6321 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2867 120),Z7177,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z299,Z4172,Z299,Z299⟩,⟨(R Z1197 u88 88),Z5426,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2188,(R Z6476 u88 88),Z2188,Z2188⟩,⟨(R u124 Z3095 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z491,(R Z4562 u100 100),Z491,Z491⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z5984 u88 88),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2320 109),(R Z6652 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3506,(R Z7567 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z605,Z4829,Z605,Z605⟩,⟨(R (R Z1812 u100 100) u103 103),Z6152,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),Z6830,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3758,Z7735,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z714,Z4914,Z714,Z714⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u49 Z2586 49),(R Z6873 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4051,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1015 20),Z5122,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u120 Z2070 120),Z6358,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2907 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z353,Z4315,Z353,Z353⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨Z2230,Z6534,Z2230,Z2230⟩,⟨Z3317,(R (R Z7466 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z513,Z4673,Z513,Z513⟩,⟨(R u93 Z1498 93),Z6030,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6748,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3619,(R Z7636 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,Z4960,Z776,Z776⟩,⟨(R Z1920 u103 103),Z6258,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6975 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z261,Z4095,Z261,Z261⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨Z2133,Z6408,Z2133,Z2133⟩,⟨(R u124 Z2988 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4350,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,Z5619,Z1349,Z1349⟩,⟨Z2249,Z6572,Z2249,Z2249⟩,⟨Z3359,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z550 91),Z4755,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6078,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),(R (R Z6783 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3672,(R Z7661 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3918,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z930 u84 84),(R Z5016 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1962,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1962,Z1962⟩,⟨Z2770,(R (R Z7080 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z286,(R Z4150 u100 100),Z286,Z286⟩,⟨Z1155,(R Z5272 u100 100),Z1155,Z1155⟩,⟨Z2171,(R Z6450 u88 88),Z2171,Z2171⟩,⟨(R u124 Z3083 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z465,Z4436,Z465,Z465⟩,⟨(R u91 Z1407 91),Z5954,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u124 Z2284 124),Z6608,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3452,Z7516,Z3452,Z3452⟩⟩,⟨⟨Z580,(R Z4803 u100 100),Z580,Z580⟩,⟨Z1755,(R Z6122 u88 88),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6807,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3718,Z7691,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3999,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z995 20),Z5089,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u39 Z1996 39),(R (R Z6328 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2872 120),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4201,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u20 Z1202 20),Z5437,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2198,(R (R Z6490 u64 64) u88 88),Z2198,Z2198⟩,⟨(R u124 Z3099 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z497,(R Z4568 u100 100),Z497,Z497⟩,⟨(R u29 Z1480 29),Z5992,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2324 109),Z6660,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3531,Z7582,Z3531,Z3531⟩⟩,⟨⟨(R Z613 u80 80),(R Z4859 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z6173 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6838 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3762,(R Z7747 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4923,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1838,Z6224,Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4055,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z5152 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6368,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2942,(R (R Z7301 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z363,Z4319,Z363,Z363⟩,⟨Z1321,(R Z5546 u100 100),Z1321,Z1321⟩,⟨Z2235,Z6542,Z2235,Z2235⟩,⟨Z3323,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z530,Z4734,Z530,Z530⟩,⟨(R u93 Z1534 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2466,Z6755,Z2466,Z2466⟩,⟨Z3635,(R Z7643 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4970,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1937,Z6272,Z1937,Z1937⟩,⟨(R u49 Z2688 49),Z7016,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z265,Z4104,Z265,Z265⟩,⟨(R Z1121 u30 30),Z5226,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2146,Z6416,Z2146,Z2146⟩,⟨(R u63 Z3011 63),(R (R Z7405 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z406,(R Z4384 u100 100),Z406,Z406⟩,⟨Z1355,Z5638,Z1355,Z1355⟩,⟨Z2257,Z6580,Z2257,Z2257⟩,⟨Z3378,Z7495,Z3378,Z3378⟩⟩,⟨⟨Z556,Z4762,Z556,Z556⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6086,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3679,(R Z7669 u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3975,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,Z5036,Z934,Z934⟩,⟨Z1971,(R (R Z6310 u16 16) u80 80),Z1971,Z1971⟩,⟨(R Z2785 u126 126),(R Z7106 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z290,Z4162,Z290,Z290⟩,⟨(R Z1170 u31 31),Z5292,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2179,(R Z6458 u88 88),Z2179,Z2179⟩,⟨(R u124 Z3087 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z475,Z4447,Z475,Z475⟩,⟨(R u91 Z1411 91),Z5964,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6622,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3458,Z7525,Z3458,Z3458⟩⟩,⟨⟨(R Z588 u16 16),Z4808,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1761 u100 100),Z6130,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2513 113),(R Z6817 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3730,(R Z7704 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,⟨(R u20 Z999 20),Z5096,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z6334 u16 16) u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 Z2880 120),(R (R Z7195 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z328,(R Z4216 u100 100),Z328,Z328⟩,⟨(R u32 Z1209 32),(R Z5467 u100 100),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2205,Z6498,Z2205,Z2205⟩,⟨(R u124 Z3103 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z501,Z4595,Z501,Z501⟩,⟨(R u93 Z1486 93),Z6004,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z6674,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3553,(R Z7596 u64 64),Z3553,Z3553⟩⟩,⟨⟨(R Z617 u80 80),Z4869,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1822,Z6182,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3767,Z7769,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3793,(R Z7786 u64 64),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4889,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1827,Z6196,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u20 Z160 20),Z4025,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1004 20),Z5108,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u39 Z2035 39),(R (R Z6344 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7202,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z340,Z4228,Z340,Z340⟩,⟨(R Z1278 u27 27),Z5488,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2217,Z6510,Z2217,Z2217⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z506,Z4604,Z506,Z506⟩,⟨(R u93 Z1491 93),Z6014,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z6725,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3595,Z7614,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3850,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4931,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4071,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z5173,Z1095,Z1095⟩,⟨Z2107,Z6386,Z2107,Z2107⟩,⟨(R u62 Z2965 62),Z7314,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z379 u16 16),Z4334,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1335,Z5567,Z1335,Z1335⟩,⟨Z2240,Z6552,Z2240,Z2240⟩,⟨Z3331,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z542,Z4742,Z542,Z542⟩,⟨(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R Z6054 u88 88),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32)⟩,⟨Z2475,Z6765,Z2475,Z2475⟩,⟨Z3644,(R Z7652 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4982,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1948 u46 46),(R (R Z6293 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2743 62),(R (R Z7071 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z276,Z4132,Z276,Z276⟩,⟨(R Z1145 u88 88),Z5238,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2157 u46 46),Z6428,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3033 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4403,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),(R Z5769 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u124 Z2271 124),Z6590,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3417,(R Z7503 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z567,(R Z4774 u100 100),Z567,Z567⟩,⟨Z1729,Z6106,Z1729,Z1729⟩,⟨(R u49 Z2500 49),(R Z6794 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3704,(R (R Z7677 u64 64) u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z980 91),Z5060,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1976,(R (R Z6317 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 Z2817 120),Z7154,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z296,Z4168,Z296,Z296⟩,⟨Z1193,Z5422,Z1193,Z1193⟩,⟨Z2185,(R Z6470 u88 88),Z2185,Z2185⟩,⟨(R u124 Z3092 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z486,(R Z4553 u100 100),Z486,Z486⟩,⟨(R u20 Z1427 20),Z5978,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2317 109),Z6638,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R Z7551 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z599,Z4820,Z599,Z599⟩,⟨(R u39 Z1782 39),Z6144,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2521 113),(R Z6823 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3739,(R Z7722 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3811,Z7818,(R u1 Z18 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4908,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1831,Z6206,Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R Z6862 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z178,Z4031,Z178,Z178⟩,⟨(R u20 Z1008 20),Z5118,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2043,Z6350,Z2043,Z2043⟩,⟨(R u49 Z2895 49),Z7251,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4235,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5512,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2223,Z6524,Z2223,Z2223⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z7461 u16 16) u80 80),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z510,Z4654,Z510,Z510⟩,⟨(R u93 Z1495 93),(R Z6025 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6741,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3616,(R Z7633 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3856,Z35,Z35⟩,⟨(R Z772 u80 80),(R Z4956 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u109 Z1905 109),Z6252,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z249,Z4087,Z249,Z249⟩,⟨Z1107,(R Z5212 u100 100),Z1107,Z1107⟩,⟨(R u109 Z2121 109),(R Z6402 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2982,Z7344,Z2982,Z2982⟩⟩,⟨⟨Z392,Z4347,Z392,Z392⟩,⟨Z1344,(R Z5611 u100 100),Z1344,Z1344⟩,⟨Z2244,Z6564,Z2244,Z2244⟩,⟨Z3339,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z546 91),Z4751,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z6066,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2484 u80 80),(R (R Z6780 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3652,(R Z7658 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z5012 u100 100),Z926,Z926⟩,⟨Z1954,(R (R Z6300 u16 16) u80 80),Z1954,Z1954⟩,⟨(R Z2757 u56 56),(R (R Z7075 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z283,Z4138,Z283,Z283⟩,⟨Z1149,(R Z5268 u100 100),Z1149,Z1149⟩,⟨Z2164,Z6436,Z2164,Z2164⟩,⟨(R u124 Z3079 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z455,Z4433,Z455,Z455⟩,⟨(R u91 Z1400 91),Z5802,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u124 Z2278 124),Z6602,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3430,(R (R Z7511 u64 64) u88 88),Z3430,Z3430⟩⟩,⟨⟨Z574,Z4779,Z574,Z574⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6800,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3710,Z7688,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z992 20),Z5067,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u39 Z1984 39),(R (R Z6322 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2868 120),Z7181,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z300,Z4194,Z300,Z300⟩,⟨(R Z1198 u88 88),(R Z5433 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,(R Z6478 u88 88),Z2189,Z2189⟩,⟨(R u124 Z3096 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z492,(R Z4563 u100 100),Z492,Z492⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5986,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2321 109),Z6654,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3512,(R Z7571 u88 88),Z3512,Z3512⟩⟩,⟨⟨Z606,Z4831,Z606,Z606⟩,⟨(R (R Z1813 u100 100) u103 103),Z6154,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),Z6832,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3759,(R Z7740 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z715,Z4915,Z715,Z715⟩,⟨Z1835,Z6218,Z1835,Z1835⟩,⟨(R u49 Z2587 49),(R Z6877 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4052,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1042,(R Z5148 u100 100),Z1042,Z1042⟩,⟨Z2071,Z6360,Z2071,Z2071⟩,⟨(R u49 Z2908 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z356,Z4316,Z356,Z356⟩,⟨Z1310,(R Z5542 u100 100),Z1310,Z1310⟩,⟨Z2231,Z6536,Z2231,Z2231⟩,⟨Z3318,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z517,Z4675,Z517,Z517⟩,⟨(R u93 Z1499 93),Z6032,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6749 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3620,(R Z7637 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z830,Z4961,Z830,Z830⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6981 u64 64) u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z262,Z4098,Z262,Z262⟩,⟨(R Z1116 u30 30),Z5217,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2136,Z6410,Z2136,Z2136⟩,⟨Z2992,(R (R Z7400 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4351,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1350,Z5620,Z1350,Z1350⟩,⟨Z2251,Z6574,Z2251,Z2251⟩,⟨Z3372,(R Z7489 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z551,(R Z4758 u100 100),Z551,Z551⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6080,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3674,(R (R Z7666 u64 64) u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z87,Z3923,Z87,Z87⟩,⟨(R Z931 u84 84),Z5022,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1963,(R (R Z6306 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u120 Z2772 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z287,(R Z4151 u100 100),Z287,Z287⟩,⟨Z1158,Z5278,Z1158,Z1158⟩,⟨Z2175,(R Z6452 u88 88),Z2175,Z2175⟩,⟨(R u124 Z3084 124),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z466,Z4442,Z466,Z466⟩,⟨(R u91 Z1408 91),Z5956,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u124 Z2287 124),Z6610,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3454,Z7517,Z3454,Z3454⟩⟩,⟨⟨Z581,Z4804,Z581,Z581⟩,⟨Z1756,(R Z6124 u88 88),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6808,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3719,(R Z7696 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z996 20),(R Z5092 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z6329 u16 16) u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2874 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4202,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u32 Z1203 32),Z5438,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2199,(R (R Z6492 u64 64) u88 88),Z2199,Z2199⟩,⟨(R u124 Z3100 124),(R (R Z7448 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z498,(R Z4569 u100 100),Z498,Z498⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),Z5994,(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩,⟨(R u109 Z2325 109),Z6664,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3533,(R Z7587 u64 64),Z3533,Z3533⟩⟩,⟨⟨(R Z614 u80 80),(R Z4861 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1819,(R (R Z6174 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6839,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3763,Z7748,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4924,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1839,(R (R Z6234 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u113 Z2603 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4063,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z5158,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨Z2946,(R (R Z7304 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z365,Z4320,Z365,Z365⟩,⟨Z1322,Z5552,Z1322,Z1322⟩,⟨Z2236,Z6544,Z2236,Z2236⟩,⟨Z3324,(R (R Z7474 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z533 u27 27),Z4736,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R (R Z1552 u96 96) u126 126),Z6046,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨Z2467,Z6756,Z2467,Z2467⟩,⟨Z3637,(R Z7644 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4972,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1940,Z6278,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z7017,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z4122,Z267,Z267⟩,⟨Z1140,Z5228,Z1140,Z1140⟩,⟨Z2150,Z6418,Z2150,Z2150⟩,⟨(R u63 Z3016 63),(R (R Z7406 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4386,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R Z5754 u100 100),Z1356,Z1356⟩,⟨Z2260,Z6582,Z2260,Z2260⟩,⟨Z3380,Z7497,Z3380,Z3380⟩⟩,⟨⟨(R u91 Z557 91),Z4763,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6088,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3680,(R Z7671 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z5037,Z936,Z936⟩,⟨Z1972,(R (R Z6312 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2787,(R Z7107 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z291,Z4163,Z291,Z291⟩,⟨(R Z1172 u31 31),Z5293,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2180,(R Z6460 u88 88),Z2180,Z2180⟩,⟨(R u124 Z3088 124),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z476,Z4449,Z476,Z476⟩,⟨(R u91 Z1412 91),(R (R Z5970 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2313 109),(R Z6626 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,(R Z7530 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z590 u16 16),Z4813,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1762 u100 100),Z6132,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2515 113),(R Z6819 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3733,Z7705,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,⟨(R u20 Z1000 20),Z5097,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2030,(R (R Z6336 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2883 120),(R (R Z7196 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z329,Z4219,Z329,Z329⟩,⟨(R u32 (R u20 Z1212 20) 32),(R Z5468 u100 100),(R u32 (R u20 Z1212 20) 32),(R u32 (R u20 Z1212 20) 32)⟩,⟨Z2209,Z6500,Z2209,Z2209⟩,⟨(R u124 Z3104 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z502,Z4597,Z502,Z502⟩,⟨(R u93 Z1487 93),Z6006,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6676,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3559,(R Z7604 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z618,Z4870,Z618,Z618⟩,⟨Z1823,Z6184,Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3769,Z7770,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3794,Z7797,(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4904,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1828,Z6198,Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R Z6855 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u20 Z161 20),Z4027,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1005 20),Z5109,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u39 Z2037 39),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7241,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z343,Z4231,Z343,Z343⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5489,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2219,Z6512,Z2219,Z2219⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z7458 u16 16) u80 80),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨Z507,Z4650,Z507,Z507⟩,⟨(R u93 Z1492 93),Z6016,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2381 u126 126),(R Z6730 u64 64),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3613,(R Z7617 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3852,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4932,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6246 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2614 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4082 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,Z5178,Z1098,Z1098⟩,⟨(R u109 Z2110 109),Z6392,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),(R Z7334 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z380,Z4335,Z380,Z380⟩,⟨Z1336,Z5572,Z1336,Z1336⟩,⟨Z2241,Z6554,Z2241,Z2241⟩,⟨Z3333,(R (R Z7481 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z543,Z4744,Z543,Z543⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z6056 u88 88),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2478,Z6768,Z2478,Z2478⟩,⟨Z3647,(R Z7653 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,Z4984,Z883,Z883⟩,⟨(R Z1949 u46 46),(R (R Z6294 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2751 62),(R (R Z7072 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z277,Z4134,Z277,Z277⟩,⟨Z1146,Z5240,Z1146,Z1146⟩,⟨(R Z2158 u46 46),Z6430,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7415 u16 16) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4430 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1391 91),(R Z5774 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2272,Z6592,Z2272,Z2272⟩,⟨Z3422,(R Z7505 u88 88),Z3422,Z3422⟩⟩,⟨⟨Z568,Z4775,Z568,Z568⟩,⟨Z1730,Z6108,Z1730,Z1730⟩,⟨(R u49 Z2502 49),Z6795,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3706,(R (R Z7681 u64 64) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),(R Z5063 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u39 Z1980 39),(R (R Z6318 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2820 120),(R Z7157 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z297,Z4170,Z297,Z297⟩,⟨(R Z1195 u88 88),Z5424,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2186,(R Z6472 u88 88),Z2186,Z2186⟩,⟨(R u124 Z3093 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z488,(R Z4555 u100 100),Z488,Z488⟩,⟨(R u32 (R u20 Z1430 20) 32),Z5980,(R u32 (R u20 Z1430 20) 32),(R u32 (R u20 Z1430 20) 32)⟩,⟨(R u109 Z2318 109),Z6644,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3467,Z7552,Z3467,Z3467⟩⟩,⟨⟨Z600,Z4821,Z600,Z600⟩,⟨(R u39 Z1783 39),Z6146,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2523 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3741,Z7733,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7822 u64 64),(R u65 Z19 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z4911 u100 100),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1832,Z6208,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6863,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4032,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1009 20),Z5120,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2045,(R Z6354 u88 88),Z2045,Z2045⟩,⟨(R u49 Z2901 49),Z7257,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4313,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5514,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2224,Z6528,Z2224,Z2224⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z7462 u16 16) u80 80),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨Z511,Z4655,Z511,Z511⟩,⟨(R u93 Z1496 93),(R Z6026 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6742,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3617,(R Z7634 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3857,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),Z4957,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u109 Z1906 109),Z6256,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6948,Z2626,Z2626⟩⟩,⟨⟨Z255,Z4088,Z255,Z255⟩,⟨Z1108,Z5213,Z1108,Z1108⟩,⟨(R u109 Z2122 109),(R Z6404 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2986 124),Z7346,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4348,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,(R Z5612 u100 100),Z1347,Z1347⟩,⟨Z2246,(R Z6565 u64 64),Z2246,Z2246⟩,⟨Z3351,(R (R Z7486 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z547,Z4753,Z547,Z547⟩,⟨Z1659,Z6070,Z1659,Z1659⟩,⟨(R Z2485 u80 80),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3656,(R (R Z7659 u64 64) u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,(R Z5014 u100 100),Z927,Z927⟩,⟨Z1956,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1956,Z1956⟩,⟨(R u120 Z2763 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z284,Z4139,Z284,Z284⟩,⟨Z1152,(R Z5270 u100 100),Z1152,Z1152⟩,⟨Z2166,Z6438,Z2166,Z2166⟩,⟨(R u124 Z3080 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z459,Z4434,Z459,Z459⟩,⟨(R u91 Z1403 91),Z5838,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u124 Z2280 124),Z6604,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3434,Z7513,Z3434,Z3434⟩⟩,⟨⟨Z575,Z4799,Z575,Z575⟩,⟨Z1736,Z6118,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z6805 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3712,Z7689,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3995,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z993 20),Z5068,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u39 Z1987 39),(R (R Z6324 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2869 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z308,Z4195,Z308,Z308⟩,⟨(R Z1199 u88 88),Z5434,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2192,(R Z6480 u88 88),Z2192,Z2192⟩,⟨(R u124 Z3097 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z495,(R Z4564 u100 100),Z495,Z495⟩,⟨(R u124 Z1455 124),Z5988,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6656,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3525,(R Z7572 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z611,Z4832,Z611,Z611⟩,⟨(R (R Z1814 u100 100) u103 103),Z6156,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6833,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3760,Z7741,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),Z4916,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1836,Z6220,Z1836,Z1836⟩,⟨(R u49 Z2589 49),(R Z6880 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4053,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u29 Z1044 29),(R Z5150 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u120 Z2072 120),Z6362,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2927 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,Z4317,Z357,Z357⟩,⟨Z1311,(R Z5544 u100 100),Z1311,Z1311⟩,⟨Z2232,Z6538,Z2232,Z2232⟩,⟨Z3319,(R (R Z7468 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z519,Z4676,Z519,Z519⟩,⟨(R u93 Z1531 93),Z6034,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6753,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3632,(R Z7638 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1934,Z6268,Z1934,Z1934⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6987,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z263,Z4099,Z263,Z263⟩,⟨(R Z1117 u30 30),Z5222,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2139,Z6412,Z2139,Z2139⟩,⟨(R Z2997 u126 126),(R (R Z7402 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4352,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1353,Z5632,Z1353,Z1353⟩,⟨Z2253,Z6576,Z2253,Z2253⟩,⟨Z3373,Z7490,Z3373,Z3373⟩⟩,⟨⟨(R u91 Z554 91),Z4759,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6082,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3675,(R Z7667 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,(R Z3934 u100 100),Z88,Z88⟩,⟨(R Z932 u84 84),Z5023,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1967,(R (R Z6308 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 Z2773 120),Z7088,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z288,(R Z4152 u100 100),Z288,Z288⟩,⟨Z1161,Z5279,Z1161,Z1161⟩,⟨Z2176,(R Z6454 u88 88),Z2176,Z2176⟩,⟨(R u124 Z3085 124),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z471,Z4445,Z471,Z471⟩,⟨(R u91 Z1409 91),Z5958,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R Z2290 u100 100),Z6614,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3455,(R Z7521 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z585,Z4806,Z585,Z585⟩,⟨(R Z1759 u100 100),Z6126,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2511 113),Z6811,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3726,Z7697,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4011 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z997 20),Z5093,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z6330 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 Z2877 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u39 Z318 39),Z4203,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1204,(R Z5464 u100 100),Z1204,Z1204⟩,⟨Z2203,Z6494,Z2203,Z2203⟩,⟨(R u124 Z3101 124),(R (R Z7449 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z499,(R Z4571 u100 100),Z499,Z499⟩,⟨(R u93 Z1484 93),Z5996,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6668,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3534,Z7590,Z3534,Z3534⟩⟩,⟨⟨Z615,(R Z4862 u100 100),Z615,Z615⟩,⟨Z1820,(R (R Z6176 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z6840,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3764,(R Z7753 u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z722,(R Z4927 u100 100),Z722,Z722⟩,⟨Z1840,(R (R Z6236 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4064,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1077 93),Z5159,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),Z6378,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2952 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z369,(R Z4331 u100 100),Z369,Z369⟩,⟨Z1323,Z5553,Z1323,Z1323⟩,⟨Z2237,Z6546,Z2237,Z2237⟩,⟨Z3325,(R (R Z7475 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z536 u27 27),Z4737,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6048,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2469,Z6757,Z2469,Z2469⟩,⟨Z3639,(R Z7645 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4973,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,Z6280,Z1943,Z1943⟩,⟨Z2731,(R Z7021 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z270,Z4123,Z270,Z270⟩,⟨(R Z1142 u88 88),Z5229,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,Z6420,Z2151,Z2151⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7409 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4387,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,(R Z5755 u100 100),Z1357,Z1357⟩,⟨(R Z2266 u60 60),Z6584,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3395,Z7498,Z3395,Z3395⟩⟩,⟨⟨(R u91 Z558 91),Z4769,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6090,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3682,(R (R Z7672 u64 64) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3979,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z946 20),Z5042,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1973,(R (R Z6313 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7109 u88 88),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z292,Z4164,Z292,Z292⟩,⟨(R Z1173 u31 31),Z5298,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2182,(R Z6462 u88 88),Z2182,Z2182⟩,⟨(R u124 Z3089 124),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z477,Z4450,Z477,Z477⟩,⟨Z1413,(R (R Z5972 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z6628 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,(R Z7538 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z591 u16 16),(R Z4816 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1763,Z6136,Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R Z6820 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3735,Z7706,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4016,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z1001 20),Z5102,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u39 Z2031 39),(R (R Z6337 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2887 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z331,Z4220,Z331,Z331⟩,⟨(R u32 Z1215 32),Z5474,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2210 u47 47),Z6502,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z503,Z4599,Z503,Z503⟩,⟨(R u93 Z1488 93),Z6008,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6690,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3566,Z7605,Z3566,Z3566⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4871,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1824,(R Z6188 u88 88),Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R Z6847 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3771,(R Z7775 u64 64),Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34234 ok34234)
