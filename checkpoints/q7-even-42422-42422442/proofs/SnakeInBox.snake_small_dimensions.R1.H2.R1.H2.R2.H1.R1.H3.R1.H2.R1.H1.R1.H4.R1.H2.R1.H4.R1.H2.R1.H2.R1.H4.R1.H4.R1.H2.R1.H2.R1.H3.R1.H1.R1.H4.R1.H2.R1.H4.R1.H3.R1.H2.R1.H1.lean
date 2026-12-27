import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s36823 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 1044917583901753366) (lf 57349)) (node (lf 57727649128487) (lf 819740902544556060) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012103) (lf 7527172402059630149686) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 1107976778201088038) (lf 1908841) (lf 1908841))) (node (node (lf 13490266249) (lf 89620667678748) (lf 936839987327270950) (lf 13490266249)) (node (lf 61026049777679) (lf 819747496393097256) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 8265105225299742343240) (lf 15101206733) (lf 15101206733)) (node (lf 1657384043480219696) (lf 1130533264412213352) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1220629) (lf 1008905279020490804) (lf 8707836089169320017990) (lf 1220629)) (node (lf 135802505322663) (lf 7896026213243641315372) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 1107970729612066824) (lf 5973385289) (lf 5973385289)) (node (lf 1711436586065756268) (lf 7674737322161552801800) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 157234323701774) (lf 123151745400899) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564735) (lf 918829986730311726) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 1062934734143586324) (lf 15101305049) (lf 15101305049)) (node (lf 3309863) (lf 1153030365788028942) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3162487) (lf 8781623039076013375510) (lf 1335443)) (node (lf 128104447402121) (lf 7896125283639350624284) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 100064014483510) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 134150821412912) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 1134999476013858856) (lf 1153035864956862502) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 7896107275837910876200) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531272257522515988) (lf 9298167931624653324364) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 139104664576181) (lf 1130537662861443182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954848892909928580) (lf 100066497904694) (lf 9076770976141740277840) (lf 954848892909928580)) (node (lf 532521) (lf 9298059827641410191404) (lf 532521) (lf 532521)) (node (lf 1558312547588390986) (lf 972862741059141644) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 141304224555201) (lf 7674512144379207122956) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1400995) (lf 123153758814275) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 1008901982499110958) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 1130517865746268182) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 6125057704176870785044) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 1153012775078117412) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 6641602578033813061672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832771277) (lf 9298059838636526469184) (lf 14832771277) (lf 14832771277)) (node (lf 139104127393965) (lf 1098987171132375110) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 1008900880973979692) (lf 1044943972181000240) (lf 112710479093893)) (node (lf 12282388627) (lf 9298113868637915480104) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1008923972731666518) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386258998) (lf 8707529810309797806088) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117657878806662) (lf 1008911880586788928) (lf 1153051261475323992) (lf 117657878806662)) (node (lf 1564843) (lf 9298122878036193493036) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 747682759824424974) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 1153040261258608652) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855906) (lf 6420241642551826022428) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125358017413252) (lf 9298023803242437673012) (lf 125358017413252) (lf 125358017413252)) (node (lf 7852564517) (lf 137999715532836) (lf 7852564517) (lf 7852564517)) (node (lf 3457357) (lf 8781541973183208931348) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208302727) (lf 864780749122306076) (lf 8707800041680603316260) (lf 11208302727)) (node (lf 130304812884109) (lf 7895990182247599030312) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 954868682575216704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040902830) (lf 1107999867945271376) (lf 16040902830) (lf 16040902830))) (node (node (lf 14026924169) (lf 1135002771931029550) (lf 1062977062656868400) (lf 14026924169)) (node (lf 1098981675319574692) (lf 783720901618548780) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122609976533143) (lf 85221278351368) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577798361) (lf 7305658325498614562824) (lf 16577798361) (lf 16577798361))) (node (node (lf 1286299) (lf 1135017068199903304) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 9297978763947629002798) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 140754333843470) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 9076536752677232869390) (lf 3522845) (lf 3522845))) (node (node (lf 100617059360903) (lf 783712102304301084) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457260597382) (lf 1135006070466002996) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986864231) (lf 140754334023716) (lf 7986864231) (lf 7986864231)) (node (lf 3359067) (lf 6125057705276382412822) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 7674737329858134196246) (lf 548871)) (node (lf 3288670245) (lf 7822284264148849655836) (lf 3288670245) (lf 3288670245)) (node (lf 114912455614601) (lf 8265042165009354391606) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 138001997414448) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 810740302842593320) (lf 1098969576328527910) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 819747499614322728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 1008916276150272072) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1130537662458789992) (lf 16577896691) (lf 16577896691))) (node (node (lf 3557007381) (lf 98964502765620) (lf 9076843028238220197958) (lf 3557007381)) (node (lf 1107989974220161190) (lf 7379562415175108132908) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441764553) (lf 698136016963354636) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304224719085) (lf 7969930263337716285448) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1288081174635397134) (lf 963886874261880899) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8523358271) (lf 954858784151945262) (lf 8523358271) (lf 8523358271)) (node (lf 17248821465) (lf 1130538756333289492) (lf 17248821465) (lf 17248821465)) (node (lf 3457325) (lf 8560262105793049591822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3309943) (lf 1153049058022850582) (lf 1409359877)) (node (lf 1044928033423917192) (lf 963856087936253980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 954863185017077814) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 17181138992) (lf 8389501029) (lf 8389501029))) (node (node (lf 11610988683) (lf 819749701120606252) (lf 9076770953051996094502) (lf 11610988683)) (node (lf 35737416605737) (lf 918826688195428392) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443416787) (lf 1135023662652096590) (lf 16443416787) (lf 16443416787)) (node (lf 16443547829) (lf 1130538762775740532) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087519248516) (lf 900825483422752832) (lf 1153049061915164752) (lf 954862087519248516)) (node (lf 1007677) (lf 7896125292435443646508) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 1062934733606715404) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 7305649320498383061004) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 6420223628153316507676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 7527091336166825705524) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1130531059885998102) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 8560027921910960783380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1044925280483147812) (lf 1006706695)) (node (lf 59926672416805) (lf 7527046293573482151976) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 7896125303430559924288) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930401964) (lf 140750777180230) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3154239499) (lf 94566456254508) (lf 140750776483888) (lf 3154239499)) (node (lf 3557187621) (lf 9298167911833444024360) (lf 3557187621) (lf 3557187621)) (node (lf 65426780905495) (lf 130852286586990) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880247) (lf 7305586267904576503816) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 105564056043584) (lf 8781713156148537688168) (lf 963870385950048390)) (node (lf 1466523) (lf 1135001672554086444) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 891797947900542990) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 6051207674188580175886) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 7822320306140008218676) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 972867689868099620) (lf 15638241445) (lf 15638241445)) (node (lf 3539279) (lf 8781587009179482718228) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 900805692213452828) (lf 1153035864822644772) (lf 13355835527)) (node (lf 1062952877763674252) (lf 6715425583125804515368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 7449976881) (lf 1044953871208480856) (lf 7449976881) (lf 7449976881))) (node (node (lf 1712269) (lf 864790095440904244) (lf 1099008059235991600) (lf 1712269)) (node (lf 1098981675319459988) (lf 7527082324569524437036) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8191327264458147414166) (lf 936833943771676680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248887001) (lf 8707610875103090622472) (lf 17248887001) (lf 17248887001))) (node (node (lf 33537050976269) (lf 112155421147203) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107741) (lf 7822284274044454305838) (lf 8389107741) (lf 8389107741)) (node (lf 1040479) (lf 1130493676355878932) (lf 1040479) (lf 1040479)) (node (lf 3473695) (lf 7969741115451901263886) (lf 3473695) (lf 3473695))) (node (node (lf 6715398561535624495238) (lf 783712105525526556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 8265105214304626065460) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 1130512369261789222) (lf 7986798631) (lf 7986798631)) (node (lf 3490139) (lf 7969732112650693017622) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 7969930271034297679894) (lf 1138821)) (node (lf 7046766629) (lf 864776898818342940) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 7822338321638029361206) (lf 14564335817) (lf 14564335817)) (node (lf 1049465172316979368) (lf 118755510911024) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 900812289282998307) (lf 8560181054193896308774) (lf 13624270987)) (node (lf 131404458746023) (lf 7822284270745919422504) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916691) (lf 1008918473160114252) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 1130534364192292972) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 954863187500105782) (lf 9003083073541012045894) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 7896071249239915102252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 1130485979237498892) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 8560262102494514708488) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843393) (lf 116556688949315) (lf 1843393) (lf 1843393)) (node (lf 516143) (lf 95665967972398) (lf 516143) (lf 516143)) (node (lf 942181) (lf 1130493676490096662) (lf 942181) (lf 942181)) (node (lf 3195187) (lf 9076861011850404134926) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 1153052356557783062) (lf 2483200005)) (node (lf 1400875) (lf 7896161312436369653788) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9298167919530025418806) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 972886381565771846) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112711552835723) (lf 900814488306475052) (lf 8781713119864653971494) (lf 112711552835723)) (node (lf 1466419) (lf 918826691416653864) (lf 1466419) (lf 1466419)) (node (lf 14564368533) (lf 1135030259721961550) (lf 14564368533) (lf 14564368533)) (node (lf 139104664330421) (lf 7674485120582419595272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 712727) (lf 105564055650368) (lf 9076870055333542608976) (lf 712727)) (node (lf 417835) (lf 963864884029276204) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1130537656284774412) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 1153011673955860492) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 7379454319987958022172) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758963845) (lf 9297978767246163886132) (lf 13758963845) (lf 13758963845)) (node (lf 1925283) (lf 1130534358420930582) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 8781397857995132813332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 756690503801831452) (lf 1107975676205858852) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 8264916056523206393896) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523139655) (lf 954868679756595264) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735119) (lf 1044949473161969744) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593105863866925062) (lf 900815587817930787) (lf 1071971067906097200) (lf 9961593105863866925062)) (node (lf 7852171285) (lf 6715398563727063498796) (lf 7852171285) (lf 7852171285)) (node (lf 119311441748167) (lf 698139315229851656) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 1153003977105915912) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 188425) (lf 109956397858883) (lf 9076870070726705397868) (lf 188425)) (node (lf 2056347) (lf 8264952088618760306734) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 972862741193359374) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 8781325797102559870990) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120682653817520134) (lf 7895981168451274506268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 900818889976905780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 1130531060825522212) (lf 2007269) (lf 2007269)) (node (lf 3391829) (lf 1153040261795479572) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7305658333200028598407) (lf 954852741669879836) (lf 8781695104366632828964) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 7822230227550390878248) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223439) (lf 9298077857433082495048) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 1130533263338471512) (lf 7315726417) (lf 7315726417))) (node (node (lf 1543675923) (lf 918833290969448500) (lf 140753461166128) (lf 1543675923)) (node (lf 7986405415) (lf 8264952087519248678956) (lf 7986405415) (lf 7986405415)) (node (lf 9076798001593970114710) (lf 1044920334828765192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036632) (lf 891787497708060680) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 156134677913612) (lf 1135019267223158860) (lf 156134677913612) (lf 156134677913612)) (node (lf 16980123837) (lf 864786794422992942) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457315920) (lf 891797948303196180) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 972855590743572494) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707295297670) (lf 8264952078723155656732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1135006070600597556) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1130522264866586662) (lf 15638257863) (lf 15638257863)) (node (lf 3408225) (lf 747680004737122326) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 9076734915458884042774) (lf 1204359)) (node (lf 57727649128457) (lf 8265042150715703230492) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564270217) (lf 954863182198456374) (lf 14564270217) (lf 14564270217)) (node (lf 15906726059) (lf 129752774836272) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888517) (lf 92369916117032) (lf 7969930279830390702118) (lf 24740957888517)) (node (lf 1071952929991475342) (lf 864783495888109608) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089988771796639890) (lf 8265096220299510841420) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16980549875) (lf 1108015258960576620) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626117) (lf 1008906383028650038) (lf 8560262142076933308496) (lf 99516339626117)) (node (lf 532535) (lf 7527172396562072010796) (lf 532535) (lf 532535)) (node (lf 1008925627905638600) (lf 85221546786828) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14093884496544365527102) (lf 1153049057083326472) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 117656200593475) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 8265105211006091182126) (lf 12953575599) (lf 12953575599)) (node (lf 843811) (lf 137998776008726) (lf 843811) (lf 843811)) (node (lf 3211577) (lf 7674521155976508391444) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1122437) (lf 3441021) (lf 7969741127546529169444) (lf 1122437)) (node (lf 15772000427) (lf 963856090620674076) (lf 15772000427) (lf 15772000427)) (node (lf 14027432139) (lf 900825483825446976) (lf 14027432139) (lf 14027432139)) (node (lf 130307900154029) (lf 1062958374113345606) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11611119757) (lf 963864884028997667) (lf 9076870032243798425638) (lf 11611119757)) (node (lf 92487031301390908245950482) (lf 1134999473396236328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 963886876946251860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975260759) (lf 666607514862911496) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838921751) (lf 954868679756505152) (lf 9076843038133824847960) (lf 5838921751)) (node (lf 1548459) (lf 8265096202707324796972) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 140754333827084) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 1153030365653811212) (lf 3482023) (lf 3482023))) (node (node (lf 99517413499013) (lf 7895963154052764991516) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295867525) (lf 864790089736650804) (lf 14295867525) (lf 14295867525)) (node (lf 7852597349) (lf 140754333909014) (lf 7852597349) (lf 7852597349)) (node (lf 3293511) (lf 1098959680723877908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 810737553593761820) (lf 8560181053094384680996) (lf 4764917767)) (node (lf 130303739125925) (lf 6715398561528040243240) (lf 130303739125925) (lf 130303739125925)) (node (lf 43435743043599) (lf 105561572622400) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040935654) (lf 1071971070926241872) (lf 16040935654) (lf 16040935654))) (node (node (lf 9597722761) (lf 963865988708352046) (lf 1062968266563715120) (lf 9597722761)) (node (lf 103915996881045) (lf 7822203208151649861676) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 738675560167014408) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896681) (lf 7969732104954111623176) (lf 16577896681) (lf 16577896681))) (node (node (lf 5972860937) (lf 963880277192015939) (lf 1153055660998295662) (lf 5972860937)) (node (lf 4362575917) (lf 819750794927980590) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 1071941932995690510) (lf 6510338127) (lf 6510338127)) (node (lf 3391773) (lf 7674584203072756809742) (lf 3391773) (lf 3391773))) (node (node (lf 127005338443943) (lf 6641611578635998052380) (lf 127005338443943) (lf 127005338443943)) (node (lf 118210990497927) (lf 918833288486420532) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1130534359360454692) (lf 7449944167) (lf 7449944167)) (node (lf 3408215) (lf 1153051256911921172) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11342520455) (lf 1008895937198424092) (lf 9076861023945032040484) (lf 11342520455)) (node (lf 61026184060943) (lf 810740300359565352) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223433) (lf 1135017065582280776) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 1130538760896692312) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14161191059) (lf 963869287243235380) (lf 9002947965552190685254) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 7379517379178834346028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 1071941932593037320) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 1071931485487235080) (lf 2072827) (lf 2072827))) (node (node (lf 12684861581) (lf 117653516173347) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 7896107279136445759534) (lf 12684992669) (lf 12684992669)) (node (lf 193520556769360) (lf 972862741596012564) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162407) (lf 140747018207246) (lf 3162407) (lf 3162407))) (node (node (lf 22542605918217) (lf 819740899323330588) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 7896071254737473241142) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1130533259983028262) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 9076545764274534137878) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 1071939182068629526) (lf 90117)) (node (lf 2751782921) (lf 7379562406379015110684) (lf 2751782921) (lf 2751782921)) (node (lf 13490512009) (lf 900819986267308086) (lf 13490512009) (lf 13490512009)) (node (lf 7047028777) (lf 1130538757541249062) (lf 7047028777) (lf 7047028777))) (node (node (lf 900812293645844612) (lf 85770363232284) (lf 972868784883105830) (lf 900812293645844612)) (node (lf 91277957943850287122169894) (lf 7896026211044618059816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206729) (lf 9298122893429356281928) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 1071984265065775208) (lf 1990771) (lf 1990771))) (node (node (lf 1946329107) (lf 1135006073083625524) (lf 8781623065464292442182) (lf 1946329107)) (node (lf 135802505322647) (lf 8264961094718503436332) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 1130538755527983112) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347516) (lf 7969885227341442498568) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 157236471185422) (lf 138549404860494) (lf 157236471185422) (lf 157236471185422)) (node (lf 4362592311) (lf 7896125293534955274286) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 1071941933398343700) (lf 17248821469) (lf 17248821469)) (node (lf 3326247) (lf 7969930266636251168782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 729663413244969092) (lf 3211639) (lf 1153040261929697302) (lf 729663413244969092)) (node (lf 128104447385737) (lf 9298077833243826683932) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 7896161326730020814902) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 138005084799024) (lf 8389501035) (lf 8389501035))) (node (node (lf 9887797112474035109892) (lf 92369916510248) (lf 8560262118987189125158) (lf 9887797112474035109892)) (node (lf 3288719405) (lf 8265042157312772997160) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623764) (lf 1008918475173527628) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549861) (lf 1108016360619688046) (lf 16980549861) (lf 16980549861))) (node (node (lf 954862087519248530) (lf 100064014393398) (lf 1153040265822011472) (lf 954862087519248530)) (node (lf 1405158271735988264) (lf 900814491930394668) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1827037) (lf 1130522263121756172) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 6051207673089068548108) (lf 17248821441) (lf 17248821441))) (node (node (lf 1466531) (lf 138549404876924) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 1135002772065714222) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 972862741730230294) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 738671705970737172) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3383707) (lf 891802890870849572) (lf 1220741)) (node (lf 1417261) (lf 6715389554328785485864) (lf 1417261) (lf 1417261)) (node (lf 15906513101) (lf 900825487046672448) (lf 15906513101) (lf 15906513101)) (node (lf 1135037413930598604) (lf 1130537660177088582) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552966797) (lf 1135001675037114412) (lf 1062958370958917680) (lf 112711552966797)) (node (lf 16308953267) (lf 8265105207707556298792) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 1135024762298269782) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 1153002877594271752) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117659959222418) (lf 1008911876090257472) (lf 9076870059731589120088) (lf 117659959222418)) (node (lf 1564827) (lf 963864886713696300) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1130494775464869902) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 9076861010750892507148) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 6641602571436743295004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125358554284164) (lf 864790092957876276) (lf 125358554284164) (lf 125358554284164)) (node (lf 15906709733) (lf 891802896575283236) (lf 15906709733) (lf 15906709733)) (node (lf 3490125) (lf 1153030366190682132) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355786375) (lf 864776894858919964) (lf 8781587017975575740452) (lf 13355786375)) (node (lf 846771849111306380) (lf 8264925063722461151272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364581849158054887438) (lf 8265105220901695832128) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131407344877742) (lf 1130538760359821392) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1712271) (lf 95668451393582) (lf 1071984262045827120) (lf 1712271)) (node (lf 1098981675319574676) (lf 6715425585324827770924) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804653068439) (lf 137997836484616) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248985321) (lf 7674593206973476683784) (lf 17248985321) (lf 17248985321))) (node (node (lf 1269907) (lf 1135017065582231619) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 819750798149206062) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 698140415546802196) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 1153011674090078222) (lf 3359007) (lf 3359007))) (node (node (lf 127005875364007) (lf 7822203199355556839452) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789254) (lf 98964502855732) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927751) (lf 91269867372582) (lf 7449927751) (lf 7449927751)) (node (lf 3391835) (lf 738672805482364950) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 7969885235038023893014) (lf 548875)) (node (lf 26940786647049) (lf 7896071240443822080028) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906183) (lf 9298059833138968330294) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 114359611818032) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 819747494782369827) (lf 1107976775717486630) (lf 11476770955)) (node (lf 96218744414351) (lf 7379562412976084877352) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 1135017065716875336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1108013062084804712) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704491029) (lf 864791194952532022) (lf 1153049061244076102) (lf 5704491029)) (node (lf 1107989974220161174) (lf 7527136367765052981292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 698139315498287116) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345131228) (lf 8560226073697495678984) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1581213) (lf 1008922875703066708) (lf 1581213) (lf 1581213)) (node (lf 4228309039) (lf 963865983540903982) (lf 4228309039) (lf 4228309039)) (node (lf 17248821457) (lf 140747891441684) (lf 17248821457) (lf 17248821457)) (node (lf 3408175) (lf 8781623034677966864398) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483101701) (lf 3342711) (lf 8781713111068560949270) (lf 2483101701)) (node (lf 1044928033423917192) (lf 1008892084881047580) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 8265105215404137693238) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 17181925424) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758472331) (lf 864785697394393132) (lf 1153040263003439142) (lf 13758472331)) (node (lf 3288703017) (lf 7896125290236420390952) (lf 3288703017) (lf 3288703017)) (node (lf 14295916693) (lf 116556688949326) (lf 14295916693) (lf 14295916693)) (node (lf 16443416757) (lf 140754334679156) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 918839888039215168) (lf 8781713142954398154832) (lf 1237015)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1130533258238197772) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 7674584201973245181964) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044227608610) (lf 6641584557038233780252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 819754093462863924) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1062934734277804054) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 8707601874500905631764) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1062939679261065252) (lf 1543577607)) (node (lf 59926672416781) (lf 774711500119310376) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738445) (lf 8265060184905422045248) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413527748780) (lf 140754334302278) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5301723147) (lf 810743601377476654) (lf 972891874627551280) (lf 5301723147)) (node (lf 7852171315) (lf 1008898683964227624) (lf 7852171315) (lf 7852171315)) (node (lf 103366625961301253300994070) (lf 698134917183275016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 7674521149379438624776) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675913) (lf 105561572532288) (lf 9076861061328427384936) (lf 1543675913)) (node (lf 2056371) (lf 7379508373079091216430) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 6124994650483552600078) (lf 3195149) (lf 3195149))) (node (node (lf 88858040197222780681601030) (lf 7527046286976412385308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 43435608825863) (lf 7896107282434980642868) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443613413) (lf 1130522264732368932) (lf 16443613413) (lf 16443613413)) (node (lf 3178833) (lf 9076734914359372414996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 918823944650850332) (lf 8560262117887677497380) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 7084360464600666636328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 1008911878103760960) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944145) (lf 1130531064315183192) (lf 7449944145) (lf 7449944145))) (node (node (lf 1712265) (lf 900818886352863267) (lf 1108015258624950320) (lf 1712265)) (node (lf 1499191) (lf 810742496161595436) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1130517864806744072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999134952) (lf 8781397851398063046664) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1279055281468375052) (lf 954875276826345539) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953559221) (lf 7896071250339426730030) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 747682760227078164) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 8560036925811680657422) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707362447522) (lf 7084360458003596869660) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874311) (lf 963869284760207412) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 936839992360697894) (lf 6912794663) (lf 6912794663)) (node (lf 3539291) (lf 8560027923010472411158) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 8560226081394077073430) (lf 1204357)) (node (lf 57727112224777) (lf 900805692616146972) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077641) (lf 7896125297933001785398) (lf 15638077641) (lf 15638077641)) (node (lf 7449976939) (lf 138003205521456) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 900812295390167080) (lf 8707755006783841157158) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7896071247040891846696) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1135019264605536332) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 1099008061853302892) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626131) (lf 954863182198366262) (lf 9076870049835984470086) (lf 99516339626131)) (node (lf 4362526773) (lf 8265006130714777223212) (lf 4362526773) (lf 4362526773)) (node (lf 15101272277) (lf 738675560435449868) (lf 15101272277) (lf 15101272277)) (node (lf 9335178535360133824700) (lf 8707836055084459556872) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15033958556) (lf 1008923970718318659) (lf 15033958556) (lf 15033958556)) (node (lf 8523341871) (lf 7896161322331974303790) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 747682760361295894) (lf 827459) (lf 827459)) (node (lf 3277107) (lf 1153052356020912142) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 747687701318516772) (lf 9463472261)) (node (lf 3154485291) (lf 9298113862040845713436) (lf 3154485291) (lf 3154485291)) (node (lf 1495254455284244554) (lf 1008906380545622070) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 68726792233005) (lf 1130522267014070342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537246853) (lf 918828892922937388) (lf 9076861025044543668262) (lf 10537246853)) (node (lf 3691421747) (lf 954855485617061928) (lf 3691421747) (lf 3691421747)) (node (lf 16443482325) (lf 123153758814286) (lf 16443482325) (lf 16443482325)) (node (lf 134705544077493) (lf 5534689829625983565832) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5838921751) (lf 105558351306816) (lf 1153052360450097232) (lf 5838921751)) (node (lf 11585104751533025017898) (lf 1008900880974069804) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 1107970729880502284) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 972854491231944716) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 7527028272577902870556) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369674953) (lf 819754096684089396) (lf 15369674953) (lf 15369674953)) (node (lf 1089999768121016482) (lf 1130537656955863062) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3211591) (lf 936830091722620948) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 774708756574732316) (lf 140748494602276) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 9297933724652820332584) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806791) (lf 963875879145553984) (lf 61028331806791) (lf 61028331806791)) (node (lf 8523735087) (lf 1130531063778312272) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745222795) (lf 900815593925050414) (lf 1098992666072973360) (lf 11745222795)) (node (lf 64324987297813) (lf 7084333445201925619756) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 1130484879457419272) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805189939383) (lf 6125057697579801018376) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972877321) (lf 954873077803057219) (lf 1153052362329145452) (lf 5972877321)) (node (lf 9224227824150015983770) (lf 810743598894448686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 1044920335231418382) (lf 16980353181) (lf 16980353181)) (node (lf 3424531) (lf 6125057700878335901710) (lf 3424531) (lf 3424531))) (node (node (lf 88859811120685952352403462) (lf 8264916049926136627228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 918833285265195060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1062939682415673380) (lf 16443547813) (lf 16443547813)) (node (lf 3424597) (lf 1153049057888632852) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 954848888547205148) (lf 9003056033251550101540) (lf 1122313)) (node (lf 26941189316623) (lf 7896017203845363302440) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 918844283602698312) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315726385) (lf 1071975468972752984) (lf 7315726385) (lf 7315726385))) (node (node (lf 10109185075051545919507) (lf 98966985883700) (lf 7969930297422576746566) (lf 10109185075051545919507)) (node (lf 7986405399) (lf 9297969755648862617644) (lf 7986405399) (lf 7986405399)) (node (lf 1777753) (lf 1130531058946473992) (lf 1777753) (lf 1777753)) (node (lf 140753864818904) (lf 936823494652854280) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 10537312397) (lf 1135019264605519939) (lf 10537312397) (lf 10537312397)) (node (lf 12685058221) (lf 7527172397661583638574) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 1130512368053829652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227941) (lf 1044913185855242254) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 810733703289798684) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 7379562420672666271798) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1044926383417786406) (lf 15638257831) (lf 15638257831)) (node (lf 3440993) (lf 7674593214670058078230) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1153035863883120662) (lf 1335431)) (node (lf 7046766601) (lf 9298059818845317169180) (lf 7046766601) (lf 7046766601)) (node (lf 15638012041) (lf 963870381587415094) (lf 15638012041) (lf 15638012041)) (node (lf 16040943819) (lf 138004547862576) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932933) (lf 1008898681950502947) (lf 8560226090190170095654) (lf 42333143932933)) (node (lf 1071961176664260750) (lf 7527172394363048755240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 954875279644983372) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 1130538762238869612) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 1008906378532118582) (lf 8707836094666878156880) (lf 117108525670533)) (node (lf 450601) (lf 900814488709169196) (lf 450601) (lf 450601)) (node (lf 778323) (lf 137998104920076) (lf 778323) (lf 778323)) (node (lf 115457101795695841518534718) (lf 9076861008551869251592) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 9298122879135705120814) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 891797948437413910) (lf 942147) (lf 942147)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 8560036937906308562980) (lf 10000375941)) (node (lf 11745452171) (lf 1008892086894460956) (lf 11745452171) (lf 11745452171)) (node (lf 15906480331) (lf 7822320312737077985344) (lf 15906480331) (lf 15906480331)) (node (lf 139104127590605) (lf 1130533262130511942) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758603405) (lf 963864884029186092) (lf 1153052357631524902) (lf 13758603405)) (node (lf 12282405043) (lf 92367433089064) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1008922873220038740) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 7305577260705321746440) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145171) (lf 963875879145439267) (lf 1153049062452035672) (lf 118209782145171)) (node (lf 1548443) (lf 9298113870836938735660) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 698140415144149006) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 7969930265536739541004) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 8264898035527627112476) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609349) (lf 7822284277342989189172) (lf 15369609349) (lf 15369609349)) (node (lf 7047258149) (lf 747687708499165220) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 1107966880112836628) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 810733699330375708) (lf 1153030367264423972) (lf 4765048839)) (node (lf 103915460010125) (lf 7379481348182792060968) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 7896161332227578953792) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407344877742) (lf 1130534362313244752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1171597) (lf 963865983540813870) (lf 1071975465952673840) (lf 1171597)) (node (lf 134702859460773) (lf 7895990184446622285868) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 1130493675550572552) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896665) (lf 8560027915313891016712) (lf 16577896665) (lf 16577896665))) (node (node (lf 729109) (lf 1008916274136809507) (lf 1153056760509939822) (lf 729109)) (node (lf 4362575901) (lf 7822239238048180518958) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1130534357884059662) (lf 8523620447) (lf 8523620447)) (node (lf 3440925) (lf 7969732108252646506510) (lf 3440925) (lf 3440925))) (node (node (lf 100616656707719) (lf 6715398554930970476572) (lf 100616656707719) (lf 100616656707719)) (node (lf 127008023044231) (lf 954862082686828596) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 1098968479434702884) (lf 7986815079) (lf 7986815079)) (node (lf 3424599) (lf 9076870022348193775636) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13490004103) (lf 1008892084880957468) (lf 1153051257985663012) (lf 13490004103)) (node (lf 25841409253391) (lf 7084369471799921393704) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502292552) (lf 109959619133512) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1657385143260479536) (lf 140751985139800) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12013723795) (lf 963869282075697204) (lf 9076734941847163109446) (lf 12013723795)) (node (lf 100617327796375) (lf 7527091331768779194412) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 1130534357481406472) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 1098953083654111240) (lf 2056435) (lf 2056435))) (node (node (lf 14832345229) (lf 117658683621454) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 8265042160611307880494) (lf 16980091053) (lf 16980091053)) (node (lf 141302345490641) (lf 1130522263658627092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 7674737325460087685134) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241189) (lf 7896026204447548293148) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 8265006136212335362102) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1071947981182058534) (lf 16577781959) (lf 16577781959)) (node (lf 3539297) (lf 891795194289455126) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 548869) (lf 3342691) (lf 1107967979624464406) (lf 548869)) (node (lf 7046766631) (lf 7527136358968959959068) (lf 7046766631) (lf 7046766631)) (node (lf 119311039013063) (lf 7822320307239519846454) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282128667113555558440) (lf 140754334040102) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 774711505823563816) (lf 1044926379994775590) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 8264961092519480180776) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 123159329734856) (lf 963880279876485192) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 1130534363923857512) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 1135006070465912884) (lf 1153040265150922822) (lf 29139004465171)) (node (lf 135801968320663) (lf 9297978762848117375020) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565960) (lf 140747891343368) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1711436586065756220) (lf 8560181037701221892104) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 157236471513110) (lf 138546787237955) (lf 157236471513110) (lf 157236471513110)) (node (lf 4362592303) (lf 9298077843139431333934) (lf 4362592303) (lf 4362592303)) (node (lf 141302345441489) (lf 1098963531162615828) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 8560226076996030562318) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8781695096670051434518) (lf 1089541)) (node (lf 92919873962120) (lf 918820094346887196) (lf 92919873962120) (lf 92919873962120)) (node (lf 5302231115) (lf 8265096208204882935862) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478797) (lf 135250333057072) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887797121270128132100) (lf 783720904101576748) (lf 8707836071577133973542) (lf 9887797121270128132100)) (node (lf 3288719401) (lf 9298059825442386935848) (lf 3288719401) (lf 3288719401)) (node (lf 1531287650685304852) (lf 1135019264740130892) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549845) (lf 1130538762373087342) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087049461892) (lf 900825483422728227) (lf 8707908152260916215888) (lf 954862087049461892)) (node (lf 516157) (lf 918828887218683948) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1044920335097200652) (lf 1810643) (lf 1810643)) (node (lf 141304157438144) (lf 7674521151578461880332) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1351717) (lf 138546921832515) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 7084369478396991160372) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 1130522263792844822) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3408255) (lf 936838887815643172) (lf 1351813)) (node (lf 24741897609229) (lf 7084324435803647606824) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 918839882334961728) (lf 14027432077) (lf 14027432077)) (node (lf 1135037413930598572) (lf 1107994370387132486) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7527046286980775231620) (lf 1135001672419401772) (lf 1071965570347876400) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 9298122875837170237480) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 1135030259856408672) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798732086115580952630) (lf 6051207670890045292552) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 963870385950048390) (lf 1135012670153392192) (lf 1153052360986968152) (lf 963870385950048390)) (node (lf 2056383) (lf 9298167914032467279916) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 85221681004558) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 6051198666989325418510) (lf 3293449) (lf 3293449))) (node (node (lf 8412526037914533249156) (lf 6715389547731715719196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125358554316932) (lf 7527172400960118521908) (lf 125358554316932) (lf 125358554316932)) (node (lf 16443580645) (lf 1130512369127571492) (lf 16443580645) (lf 16443580645)) (node (lf 3408207) (lf 7969930269934786052116) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134610055) (lf 900805692213190684) (lf 9002947946860493013028) (lf 10134610055)) (node (lf 1062952877763674276) (lf 9297942731852075089960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 9298122889031309770816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 140751448268880) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155209) (lf 95665967882286) (lf 140753058463792) (lf 1155209)) (node (lf 1098977826827436180) (lf 7084360466799689891884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 891797947497889800) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985305) (lf 7969741112153366380552) (lf 17248985305) (lf 17248985305))) (node (node (lf 1269899) (lf 109962102554696) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 7379562416274619760686) (lf 4094009373) (lf 4094009373)) (node (lf 8523604047) (lf 1130485979774369812) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 747675606690611214) (lf 3408159) (lf 3408159))) (node (node (lf 127005338427527) (lf 7895990175650529263644) (lf 127005338427527) (lf 127005338427527)) (node (lf 126458200121478) (lf 8265096207105371308084) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449927719) (lf 137999849750566) (lf 7449927719) (lf 7449927719)) (node (lf 3440987) (lf 7305649325995941199894) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 8560181045397803286550) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 8265006121918684200988) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 900819989488533558) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241449) (lf 138002668585008) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 819747502097350696) (lf 140748628820006) (lf 13624254603)) (node (lf 131403384971431) (lf 7527136365566029725736) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150867) (lf 954875276826361932) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 1130538761970434152) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 900819991971561526) (lf 9076861042636729712710) (lf 5704687637)) (node (lf 1107986125593821334) (lf 864785691690139692) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509769) (lf 1130484879725854732) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445872513900345131196) (lf 9076734907762302648328) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843357) (lf 1008922871206674499) (lf 1843357) (lf 1843357)) (node (lf 516151) (lf 1008901980485697582) (lf 516151) (lf 516151)) (node (lf 9445746397716005191888) (lf 140754333892628) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457327) (lf 1153040261392826382) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 9076861016248450646038) (lf 1409392645)) (node (lf 127554691580040) (lf 1134992876326469660) (lf 127554691580040) (lf 127554691580040)) (node (lf 128656552321162) (lf 9298122883533751631926) (lf 128656552321162) (lf 128656552321162)) (node (lf 8389500973) (lf 936857584546742342) (lf 8389500973) (lf 8389500973))) (node (node (lf 95118293049483) (lf 900814488306286627) (lf 9076843010646034153510) (lf 95118293049483)) (node (lf 4362477613) (lf 8265060171711282511912) (lf 4362477613) (lf 4362477613)) (node (lf 134705007239381) (lf 1135024762163740750) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664461525) (lf 140754334695542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 188435) (lf 918839882200670272) (lf 9076861048134287851600) (lf 188435)) (node (lf 516139) (lf 918828890439909420) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 1071941932861472780) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 7969732107153134878732) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 6715371533333206204444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295867593) (lf 7896026217641687826484) (lf 14295867593) (lf 14295867593)) (node (lf 1892515) (lf 1130533258909286422) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 747678905225494548) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 1071946878650023972) (lf 2617319431)) (node (lf 59926403915789) (lf 7822194198753371848744) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 9298077853035035983936) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 972891879123910736) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 819750800632234030) (lf 1044949469739221040) (lf 5301723143)) (node (lf 3557072917) (lf 1134999473530830888) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 1130480481410842632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 7969669054559328321544) (lf 16577781943) (lf 16577781943))) (node (node (lf 188437) (lf 918844280247222339) (lf 1153051262549065832) (lf 188437)) (node (lf 1400987) (lf 810743595673223214) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 936833944174329870) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 675618012652552206) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952419553314) (lf 774704903049543708) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821735768226848834) (lf 8265042163909842763828) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941733) (lf 1044925283906158628) (lf 1941733) (lf 1941733)) (node (lf 3342675) (lf 1153035863748902932) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355901063) (lf 918820090991370268) (lf 8707836070477622345764) (lf 13355901063)) (node (lf 1062952877763625100) (lf 7379508369780556333096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 1135012667670364224) (lf 5436465229) (lf 5436465229)) (node (lf 7449944113) (lf 1062968269717995608) (lf 7449944113) (lf 7449944113))) (node (node (lf 114358739894408) (lf 900818892459933748) (lf 140753326932016) (lf 114358739894408)) (node (lf 4228309031) (lf 7822230229749414133804) (lf 4228309031) (lf 4228309031)) (node (lf 9076770979996205891734) (lf 972862740790706184) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999134936) (lf 9076545756577952743432) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 156132597465100) (lf 963882476215304259) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (node (lf 15034212566) (lf 1130494775867523092) (lf 15034212566) (lf 15034212566)) (node (lf 3522847) (lf 1153012773601722382) (lf 3522847) (lf 3522847))) (node (node (lf 8486285992611741450374) (lf 7379508363183486566428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 9298167918430513791028) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 1130517866820010022) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 9076536757075279380502) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 8781587010278994346006) (lf 1335429)) (node (lf 3288670217) (lf 7822320292945868685340) (lf 3288670217) (lf 3288670217)) (node (lf 14027399305) (lf 8265060179407863906358) (lf 14027399305) (lf 14027399305)) (node (lf 16040960235) (lf 127553751547952) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 900812289283219496) (lf 8781541983078813581350) (lf 1155085)) (node (lf 855780147877691534) (lf 8265006128515753967656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 112158642389068) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1130537662727225452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670547) (lf 963870386754863158) (lf 1153052359779008582) (lf 117108525670547)) (node (lf 3691421737) (lf 9298023798844391161900) (lf 3691421737) (lf 3691421737)) (node (lf 14564368585) (lf 1130493675819008012) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 8781623031379431981064) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 1135024762163740739) (lf 303139) (lf 303139)) (node (lf 1040447) (lf 9298113871936450363438) (lf 1040447) (lf 1040447)) (node (lf 942183) (lf 1130494776001740822) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 6124994653782087483412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 7305658340891777351716) (lf 10000343173)) (node (lf 11745468587) (lf 954848891365916700) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920104460) (lf 1135007170112225334) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 139104127639757) (lf 1044943975603830854) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11610988677) (lf 94568939372588) (lf 1153051258119880742) (lf 11610988677)) (node (lf 3691405331) (lf 963862685006020648) (lf 3691405331) (lf 3691405331)) (node (lf 14832803989) (lf 138546921832526) (lf 14832803989) (lf 14832803989)) (node (lf 9298262528114529304756) (lf 6051198663690790535176) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691175955) (lf 954868679756480547) (lf 1153055658985029712) (lf 3691175955)) (node (lf 1564861) (lf 94566456344620) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1130538755796418572) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 140746883989516) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063557) (lf 756690504540028956) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295834757) (lf 7379562419573154644020) (lf 14295834757) (lf 14295834757)) (node (lf 1876069) (lf 1107970730551590934) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 972858889278455828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 774704902311346204) (lf 7674737337554715590692) (lf 4764852231)) (node (lf 90673421238059478307602444) (lf 774711503340535848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523106831) (lf 1008911876090347584) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1062963871671484496) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 95662746484771) (lf 140751447654448) (lf 11745222791)) (node (lf 99517816152213) (lf 7379481350381815316524) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 698140414741495816) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 738665108900970504) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 729111) (lf 963880277192015907) (lf 9076897092324469669996) (lf 729111)) (node (lf 1548349) (lf 7084369475098456277038) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 738668407435853838) (lf 3424537) (lf 3424537))) (node (node (lf 100617059377319) (lf 9297933718055750565916) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 8265060178308352278580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876133) (lf 1130533259848810532) (lf 1876133) (lf 1876133)) (node (lf 3539285) (lf 9003074038853966594068) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899282953) (lf 963859940924637212) (lf 9076843009546522525732) (lf 4899282953)) (node (lf 61026184060967) (lf 8264952085320225423400) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448841) (lf 963880277192065096) (lf 5436448841) (lf 5436448841)) (node (lf 7315529777) (lf 1130534362850115672) (lf 7315529777) (lf 7315529777))) (node (node (lf 10134659219) (lf 98961281540148) (lf 8560226107782356140102) (lf 10134659219)) (node (lf 65424633258007) (lf 810742499382820908) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 1062934733338279944) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 972852292208689160) (lf 1024123) (lf 1024123))) (node (node (lf 12684861589) (lf 112158642372675) (lf 12684861589) (lf 12684861589)) (node (lf 12685058205) (lf 900815588220796974) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818520) (lf 936833944576983060) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260709) (lf 1071934784022118414) (lf 3260709) (lf 3260709))) (node (node (lf 26940786663461) (lf 7084369465202851627036) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 7527136373262611120182) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1130531060959739942) (lf 16577847527) (lf 16577847527)) (node (lf 3473761) (lf 7969741119849947774998) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 8560262110191096102934) (lf 1204363)) (node (lf 92919941079177) (lf 900805695837372444) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 1008906378532208694) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 130852286480432) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217674757) (lf 1008898686447255592) (lf 8781587019075087368230) (lf 42334217674757)) (node (lf 1071961176664227982) (lf 900812289685913640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 9298122895628379537484) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 140753327317100) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136348821) (lf 1135007172595253302) (lf 8781623070961850581072) (lf 117110136348821)) (node (lf 532533) (lf 7822320301741961707564) (lf 532533) (lf 532533)) (node (lf 778315) (lf 891797947766325260) (lf 778315) (lf 778315)) (node (lf 17249050849) (lf 1153051256106614792) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351843) (lf 1135030259721961539) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 963865986225324078) (lf 1581121) (lf 1581121)) (node (lf 942115) (lf 1130512368188047382) (lf 942115) (lf 942115)) (node (lf 3391803) (lf 8707538824106122330132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 8707610890496253411364) (lf 11074117765)) (node (lf 15772016811) (lf 1134992876461064220) (lf 15772016811) (lf 15772016811)) (node (lf 13758980237) (lf 7896107289032050409536) (lf 13758980237) (lf 13758980237)) (node (lf 139104127590573) (lf 1071965573368102982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758734477) (lf 1008900880973791267) (lf 936857579513495600) (lf 13758734477)) (node (lf 12148170899) (lf 7896161319033439420456) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1135023662786642004) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975031351) (lf 7674512142180183867400) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145159) (lf 963875884313002048) (lf 8781713147352444665944) (lf 118209782145159)) (node (lf 2056381) (lf 954857687458938924) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1130485979371716622) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1153035863212032012) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436549) (lf 9297915703657241051164) (lf 125906229436549) (lf 125906229436549)) (node (lf 125358554317000) (lf 7896071253637961613364) (lf 125358554317000) (lf 125358554317000)) (node (lf 7852630117) (lf 1130494776941264932) (lf 7852630117) (lf 7852630117)) (node (lf 3375437) (lf 140747420860436) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9597689991) (lf 819744752848519196) (lf 7969930278730879074340) (lf 9597689991)) (node (lf 130304812884133) (lf 7527055300772736909352) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 8265096213702441074752) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 1098992668690514000) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14026924173) (lf 1008901984982138926) (lf 1108004263508508720) (lf 14026924173)) (node (lf 134702322458773) (lf 8264925065921484406828) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 747682759421771784) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001705) (lf 8707601867903835865096) (lf 17249001705) (lf 17249001705))) (node (node (lf 729097) (lf 1008916278633300040) (lf 729097) (lf 729097)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 1107970730014720014) (lf 794719) (lf 794719)) (node (lf 3473693) (lf 8560027918612425900046) (lf 3473693) (lf 3473693))) (node (node (lf 127005875314855) (lf 7084333436405832597532) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200129735) (lf 963869282075787316) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047274567) (lf 1130537657895387172) (lf 7047274567) (lf 7047274567)) (node (lf 3539287) (lf 1153052356423565332) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11342520453) (lf 1134996726765027356) (lf 1153052357497307172) (lf 11342520453)) (node (lf 61026049810447) (lf 7379517376979811090472) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556937) (lf 8265096218100487585864) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657385143260282928) (lf 140754334449752) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14161207443) (lf 1008905279020367907) (lf 1153035867104346182) (lf 14161207443)) (node (lf 135801968418983) (lf 819749695416352812) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 1098963530357309448) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 1107960283043069960) (lf 2056427) (lf 2056427))) (node (node (lf 8117414155484147122316) (lf 117653516173379) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 9298059828740921819182) (lf 16980091037) (lf 16980091037)) (node (lf 15101321425) (lf 1044920335634071572) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 7969885230639977381902) (lf 3227943) (lf 3227943))) (node (node (lf 3288670247) (lf 8264961085922410414108) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 9298023804341949300790) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 1130534359494672422) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 936831191234248726) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 140747555078166) (lf 90119)) (node (lf 57727112241161) (lf 864776895597117468) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 7896107283534492270646) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 108862053597232) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033271307) (lf 783718705078321192) (lf 1062940778772693030) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 9297978760649094119464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 9298167929425630068808) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 1099005862830047336) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946329093) (lf 98966986276916) (lf 8781695123058330501190) (lf 1946329093)) (node (lf 855784546461073558) (lf 819749698637578284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 140754333794312) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711436586065690684) (lf 1153030365385375752) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 157236471513102) (lf 8456355907) (lf 157236471513102) (lf 157236471513102)) (node (lf 532543) (lf 918829989951537198) (lf 532543) (lf 532543)) (node (lf 15101272273) (lf 1130537656821645332) (lf 15101272273) (lf 15101272273)) (node (lf 3391789) (lf 8781587005880947834894) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3277175) (lf 9076843001849941131286) (lf 872488965)) (node (lf 127554691580068) (lf 954848888547295260) (lf 127554691580068) (lf 127554691580068)) (node (lf 15772262603) (lf 9298113876334496874550) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 138005219033136) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10537246859) (lf 810742501865848876) (lf 8781623047872106397734) (lf 10537246859)) (node (lf 4362477615) (lf 900812292907139112) (lf 4362477615) (lf 4362477615)) (node (lf 14564368595) (lf 963886874261880910) (lf 14564368595) (lf 14564368595)) (node (lf 16980549813) (lf 140754334629998) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957683957892) (lf 900825489529700416) (lf 8781695128555888640080) (lf 7822230220957683957892)) (node (lf 499755) (lf 7822338316140471222316) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1130531059214909452) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 738667307924226060) (lf 3162371) (lf 3162371))) (node (node (lf 29140078370853) (lf 6346436651858344083484) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 7379517383576880857140) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1044920335768289302) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 7674584206371291693076) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3441023) (lf 972867685371478052) (lf 1105927)) (node (lf 26941055082509) (lf 7379472340983537303592) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 7822338327135587500096) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 1130538759688732742) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171471) (lf 94568939765804) (lf 1107994367903711280) (lf 1171471)) (node (lf 1482805) (lf 963862687690440744) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 10402881584) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880279) (lf 675614714117668872) (lf 16577880279) (lf 16577880279))) (node (node (lf 117659959222406) (lf 1135012667535679552) (lf 1153055659521900632) (lf 117659959222406)) (node (lf 1466539) (lf 1008900882987483180) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 137998239137806) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 7674512145478718750734) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 900818886755680308) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 1130517866685792292) (lf 1908965) (lf 1908965)) (node (lf 3457359) (lf 8560226080294565445652) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 900809546141335580) (lf 9076734923155465437220) (lf 11208351879)) (node (lf 1062944631225090188) (lf 783718702595293224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 963875881829974080) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976913) (lf 140754334384208) (lf 7449976913) (lf 7449976913))) (node (node (lf 14026907785) (lf 819754099167117364) (lf 1071986461069115440) (lf 14026907785)) (node (lf 9002857884217955877012) (lf 7379508371979579588652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1130512367248523272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443580633) (lf 8560036922513145774088) (lf 16443580633) (lf 16443580633))) (node (node (lf 1286173) (lf 109959619084355) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 864786791201767470) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 738675560972320788) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 7674593210272011567118) (lf 3440927) (lf 3440927))) (node (node (lf 127005875298439) (lf 8264925057125391384604) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 954862085505450036) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 891803996086911014) (lf 7986798663) (lf 7986798663)) (node (lf 3473755) (lf 7674584207470803320854) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1153030366324899862) (lf 1106053)) (node (lf 2751766537) (lf 9298023790048298139676) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 918834384776822838) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 118757658394672) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476787339) (lf 864783498371137576) (lf 7674737338654227218470) (lf 11476787339)) (node (lf 105015105872015) (lf 864783492666884136) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309199059) (lf 963882476215320652) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 140754334580840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 100060793061411) (lf 1153051260267364422) (lf 29139004465157)) (node (lf 1107989974220062870) (lf 7822284272944942678060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272279) (lf 698140415009931276) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345000124) (lf 1153035862943596552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15101075613) (lf 1135023662652096579) (lf 15101075613) (lf 15101075613)) (node (lf 8523341879) (lf 1135002771931119662) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 738675561106538518) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 1153049057485979662) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 1153051257046138902) (lf 2483134469)) (node (lf 127554691563656) (lf 85770363322396) (lf 127554691563656) (lf 127554691563656)) (node (lf 1679437) (lf 963870384271835190) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1130517868967493702) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093899) (lf 900814494413422636) (lf 1153049059096592422) (lf 112710479093899)) (node (lf 4362477609) (lf 9298077839840896450600) (lf 4362477609) (lf 4362477609)) (node (lf 16443449557) (lf 117656200593486) (lf 16443449557) (lf 16443449557)) (node (lf 139104664461493) (lf 7674476113383164837896) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 450583) (lf 105558351282211) (lf 1153051260938453072) (lf 450583)) (node (lf 1007679) (lf 954857684640317484) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 1130534357749841932) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 8560027917512914272268) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 7084306414808068325404) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609417) (lf 8264961099116549947444) (lf 15369609417) (lf 15369609417)) (node (lf 1990891) (lf 1071941933532561430) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 7674593213570546450452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 756694358065217564) (lf 1098968476816900132) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 7895981175048344272936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 918839885556187200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 1130522267685158992) (lf 8523735147) (lf 8523735147))) (node (node (lf 5301985295) (lf 864786796906020910) (lf 1062963868517138480) (lf 5301985295)) (node (lf 7852171301) (lf 6641611587432091074604) (lf 7852171301) (lf 7852171301)) (node (lf 103367511432038389123694614) (lf 698136016694919176) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 8707538817509052563464) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972877333) (lf 109962102161480) (lf 1153052362060709992) (lf 5972877333)) (node (lf 2056363) (lf 7896017207143898185774) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1130517865209397262) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 7674521152677973508110) (lf 3162383) (lf 3162383))) (node (node (lf 88859811084653856798556166) (lf 7822194192156302082076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 9298059832039456702516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 1044925281758674980) (lf 15906676901) (lf 15906676901)) (node (lf 3375445) (lf 8560262109091584475156) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 85767142006812) (lf 1153040262869221412) (lf 13356032135)) (node (lf 1433647) (lf 7527082322370501181480) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 8265060189303468556360) (lf 5436465225) (lf 5436465225)) (node (lf 7449747505) (lf 1062968267570511960) (lf 7449747505) (lf 7449747505))) (node (node (lf 1204243) (lf 900818886352986164) (lf 1099009158747635760) (lf 1204243)) (node (lf 3691307031) (lf 7896017206044386557996) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061472918) (lf 1130522262853320712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135256306680024) (lf 1153012773199069192) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 156134677913620) (lf 1008918473160097859) (lf 156134677913620) (lf 156134677913620)) (node (lf 12953559197) (lf 9298023799943902789678) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 85222083657748) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 936826793187737614) (lf 3178789) (lf 3178789))) (node (node (lf 8486322021408760414342) (lf 810733700068573212) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 1008905281033994292) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 972868789379727398) (lf 16577798375) (lf 16577798375)) (node (lf 3375457) (lf 1153011674626949142) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 9002947939163911618582) (lf 1138823)) (node (lf 7046832169) (lf 7896107269240841109532) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 918834387998048310) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 138004279394352) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932939) (lf 918826693899681832) (lf 1153030367398641702) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 9298023796645367906344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 7896161338824648720460) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 1108015261108060268) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283283) (lf 963870381587324982) (lf 1153055658313941062) (lf 117110136283283)) (node (lf 450613) (lf 864785694911365164) (lf 450613) (lf 450613)) (node (lf 15101272265) (lf 747682759690207244) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 1153040260990173192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 117658683949142) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 954858786970566702) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 85222217875478) (lf 843843) (lf 843843)) (node (lf 3178809) (lf 675621311187435540) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 7674593222366639472676) (lf 11074084997)) (node (lf 11611234443) (lf 9298122869240100470812) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386380) (lf 7527172407557188288576) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127639725) (lf 1130531063107223622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758472325) (lf 954857689941966892) (lf 9003083055948826001446) (lf 13758472325)) (node (lf 7717969971) (lf 1008898681950814248) (lf 7717969971) (lf 7717969971)) (node (lf 16443416725) (lf 9298122900026426048596) (lf 16443416725) (lf 16443416725)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 954868685058244672) (lf 8781695132953935151192) (lf 5838659603)) (node (lf 1548467) (lf 7896161321232462676012) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 140747891376140) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 7674737324360576057356) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 7822176177757792567324) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369674957) (lf 7527136372163099492404) (lf 15369674957) (lf 15369674957)) (node (lf 7315726437) (lf 1130538756467507222) (lf 7315726437) (lf 7315726437)) (node (lf 3260743) (lf 1071938082557001748) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617434119) (lf 783712101566103580) (lf 7969885242734605287460) (lf 2617434119)) (node (lf 95119232770189) (lf 6641611585233067819048) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 1135012667535769664) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 1130533262801600592) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95667109314694) (lf 95668451000366) (lf 1044953867785797680) (lf 95667109314694)) (node (lf 134702322573477) (lf 783720898397323308) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 1130485978969063432) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001717) (lf 7674584199774221926408) (lf 17249001717) (lf 17249001717))) (node (node (lf 172041) (lf 963880282359513160) (lf 1153056760375722092) (lf 172041)) (node (lf 4362575925) (lf 7379517380278345973806) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 7305649321597894688782) (lf 3375389) (lf 3375389))) (node (node (lf 96218610196615) (lf 774704906270769180) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 9298077846437966217268) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1071946881670430756) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 9076861015148939018260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152082650513412) (lf 963856087936163868) (lf 1153049058962374692) (lf 9740205152082650513412)) (node (lf 34637904994319) (lf 9297969753449839362088) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510223437) (lf 1008916274136858696) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 1130537661385048152) (lf 7047094321) (lf 7047094321))) (node (node (lf 12013707411) (lf 954862087988478004) (lf 8781587036667273412678) (lf 12013707411)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 1130533257969762312) (lf 5973401685) (lf 5973401685)) (node (lf 1040507) (lf 1044909887320358920) (lf 1040507) (lf 1040507))) (node (node (lf 14832345237) (lf 116553870327875) (lf 14832345237) (lf 14832345237)) (node (lf 16980091061) (lf 7822320302841473335342) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818512) (lf 1130517865612050452) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309861) (lf 1107963581577953294) (lf 3309861) (lf 3309861))) (node (node (lf 2751782949) (lf 7379517370382741323804) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852041) (lf 864791189248278582) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1062940781927301158) (lf 16040911047) (lf 16040911047)) (node (lf 3490145) (lf 8781397859094644441110) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 8707836062781040951318) (lf 1335435)) (node (lf 128104447402149) (lf 918820091125661724) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 1135007169977630774) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 138004682096688) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 1008898681950724136) (lf 9076734924254977064998) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 7822320299542938452008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531287650886656082) (lf 963882478899740748) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 139104664576213) (lf 140754334613612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 810733704834072708) (lf 1135007169977540662) (lf 9002983999846767853648) (lf 810733704834072708)) (node (lf 434217) (lf 7896107278036934131756) (lf 434217) (lf 434217)) (node (lf 680011) (lf 936833944040112140) (lf 680011) (lf 680011)) (node (lf 17249050817) (lf 1153052355618258952) (lf 17249050817) (lf 17249050817))) (node (node (lf 1368227) (lf 123156242088032) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 9298167915131978907694) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 936833944711200790) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 1153003977911222292) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3539325) (lf 9076545771971115532324) (lf 1155205)) (node (lf 15771984011) (lf 6420241649148895789096) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871693) (lf 8265042170506912530496) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1130534361642156102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 1008900885470511148) (lf 972886377069330480) (lf 95118293049477)) (node (lf 16308936883) (lf 8265096200508301541416) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 9298167937122211463254) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390102) (lf 7969660047360073564168) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100065692762246) (lf 963875879145463872) (lf 9076861052532334362712) (lf 100065692762246)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 738675560569667598) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 8707836057283482812428) (lf 3383707) (lf 3383707))) (node (node (lf 6641602578041397330052) (lf 756690507761254428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 116561924391044) (lf 8265006135112823734324) (lf 116561924391044) (lf 116561924391044)) (node (lf 7315693605) (lf 90170355744804) (lf 7315693605) (lf 7315693605)) (node (lf 3391821) (lf 7674737328758622568468) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134560903) (lf 819740898585133084) (lf 8560226089090658467876) (lf 10134560903)) (node (lf 130303739076749) (lf 783718699374067752) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 9298113881832055013440) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040935598) (lf 1130537660848177232) (lf 16040935598) (lf 16040935598))) (node (node (lf 1171593) (lf 1008901980485607470) (lf 140751984590896) (lf 1171593)) (node (lf 846776247694688404) (lf 9297942734051098345516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653068487) (lf 1130494775062216712) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249001689) (lf 747672308155727880) (lf 17249001689) (lf 17249001689))) (node (node (lf 1261056275651919880) (lf 1008916274136809539) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4094074925) (lf 8264961095818015064110) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 1130538755930636302) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 8781388847497343172622) (lf 3490077) (lf 3490077))) (node (node (lf 127004935774343) (lf 7379481341585722294300) (lf 127004935774343) (lf 127004935774343)) (node (lf 117661167575174) (lf 1008905279020580916) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047274535) (lf 1130538757407031332) (lf 7047274535) (lf 7047274535)) (node (lf 3277145) (lf 1153055654958497812) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490004101) (lf 1134992876326379548) (lf 891803990382477350) (lf 13490004101)) (node (lf 34637770711055) (lf 7527091329569755938856) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 954873080621727816) (lf 14027432137) (lf 14027432137)) (node (lf 1657385142991847472) (lf 1062977065811017832) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 8560262136579375169606) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7822239236948668891180) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1130537656016338952) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 140746615554056) (lf 2072701) (lf 2072701))) (node (node (lf 4228046863) (lf 123156241842254) (lf 4228046863) (lf 4228046863)) (node (lf 9298023808193998979228) (lf 900815591442022446) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821471) (lf 1130531059751780372) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 8560181040999756775438) (lf 3260711) (lf 3260711))) (node (node (lf 26940786663433) (lf 9297978754052024352796) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270279) (lf 864791192469504054) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 1130537658029604902) (lf 15503777959) (lf 15503777959)) (node (lf 3195235) (lf 972859988790083606) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p36823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bfe17986c2a5fb0bbc0e852fb889a0f12978c03f25e120a63dc88290d854be695f92b124b3065c92c52938be2102c94952f78b5a008a97ac3a705ee4a6c96792b1a5621ee2979c5c3007e1004978c44d07814bbe225843d0a7d136e26d853ea5db13640a252eb809e4afa17ec2fd06020d4a3ffc8310ffe167a414c7ed105107be0cf81eea5d32064973c82f10414b9683286e320d14b8e0a9905ca5c3065c02692598bd2496296fc6150c8d4b7630a865ca593013c96486e100ee419c3a282f10fda1e0496752db8bda197296cc4bb05d6051296bc4e10a7d4b5695e9066a5a71d643b246c5847a0d4a360c6c50b2a1b02968d05f259a4a92963c043258d4b3e0cb85eb03a14b363749068a593009401492c8a59701dc0a5802525933e9c25885c7258f105c1e152c584e6073a961c7b92562073a960c1730076488a95fc3a70bce12fc1e952bd8dba41a295dc6850d854ae600785d1095e0f0a95bc00f00324ad62588120a56705447f352b18fda1e02957c5b70c094ab62fa86d50b5e198a955c605255348c440352a784ea073a952c15d20b913be201883489db13b429684eea54701bc8e652a1891a13aa94fc6890ba216ca94ec5d1095e48e2946c2f725193cae01580271e554a6e2f384c907a54a663f68744a52f017c041430f8bf6018c1f1430d861a0cfc1875227832a489a946c19725194a56137865e904b1df43a8c8250ea14a4e26b83e2a523004c007813ea51f003c0a0528d8bbe015c0e842e980d20f82172c2e9066e0b92945c6f70ab60e5438b9289a2de06128dac06f23694a1e26a83dc828f051c5e0836715c9051e1ae835706b22bca0a1c1470032050a942c3870aba4862325c0f5023d192632585a30c914a0e41d8789902e1e22940c5dd0c0949fe2ea81c6a4fb0c14113527b895614fa93cc39b060d49de07a8140a2ff0a1c37b917ea4eb1e9440652738b9a46b2938c5dd0bbe423a0d6c195005e09340d6526f81ea0492936c11d05c549ae07a80890045433e86790d10cca4332934c19f03e317f40f85267873246fa932c5410a860f12931c84d0f470ccc3d787a28f2b211c4168794a4c3123c347525f8f664976418881aa4b7068411b8022a487013c921525985e2074292bc01b0b6549562f583d1874e0f42929c3a700b60f4a40ec80f1039494615d8352a49f0cec1a68262a49b010c090524b833e17e42d952498cc21d02253c4a72471491e03b87718ee220c43a152458cc2201a3e5d2310f95490e1d383d1248301dc3d8882f0e8148fe1fc83eb19cd48f611a8294a4770b346c347d3905a1f4a91cc419106b00e41e1468d8b661bec346853e8e6b20d439a92378fe215d291ac3a7079948ce3b79231905e1ec2917c2f114f948b60ca81ac8e071bd4381522b852a1972914c74d0ee5489e16685bb006206ba912c6b10e1d488e07a8120886b109421a5219a43215d2910c38d025e061290fc391019e061a8fbc38523ed1a7e356869f0b6548761b386330e0d486e2bb9219873e1fdc3fc87aaa42f1be42a586a50e25485626692138e6e1d9a908c575093a05ba388c54f0e2104a623886512265048e09180130251483e02183be8e5b0034396872aa41b186c216520b8aee1c64904d16d0fdd1d564168754a40f171c1de52058b7606b2901c4a9096614fa900c2c306a547fe2a4844ea3fb1aac37751fb85760c228fcc043024947de1ae839ea3eb00740a047db82c21f6a8f9c0f5028947c60ce8045004547be246853ea3db10048ee51eb846a098a8f4cd5b1ab214fa8f3d1e3101147962ea80450781478e4188770a3c3135c20283dea3bf101c8eec5f107c1476e26b840507c5476607b83528127059404947df901e1f7a3edc53f067a05f23b1c7db0ec5475e2fb868b8bfe0a5a16bc2d70ba61a2c35a51d58aba159c59951d3803a05228e1d1c30ec54746326829a88c311848c0c7390ed11c0637a87008f8f46043e351cf8c2a19628e6c5ff07c1472e2fe81eea393067c0f851c781f604fa8e2c0f5027d470e42187eea383046c08a8022a37f08d414d51bda36215da8ddc5ff07c946e60cf85ff03e11d36412874ca36f1be438851b58bfe07ba3ebc8430fad46ce3ac87f08e731ce43e34787906e1e1a8d8d1790fe11f6e42188328e6f1cdc3ed51af86da46628d6c6150c8919f6408867ca35717d432c51a9846a0a5a8d3c5ab0b5e19628d2c5a12347168c32c51a18e7620f2420c0950c424662408c8411086204240ac7391029462e1b2918aa33f45b4419519d86220d1c14f519b8342068c1a95199846a09a28b2c6f70ca245928cbc4290a7d465637c837b0c821c4a382c6f50e09464e3d48759906e1d628c8c1b1231f0dcc131518d82021a4425c518b8c5a1c1a8c4c2bb230f08d41b98352a30b45e43d45183890e14fa3fec5d107851eb63b78661905e1de232fc65f0b52198239ec73d0f591ca639487fd0b3d45fe8bf8718a303205c424517f90921e3640b878ca2fb03d4011517b891a12e2340c21b0d0145e641b8834a2e71bdc8b951778f4e45d64218762a2e7159c32883950e3245c60c3916f90961dae3fc876aa2db210c420516b812a09a239fc8410e7e20cc383516986ea0b828b3c37304c945961c485650e32458e1cf875f9082210c3d3473b8e761d7a8b0c4710ab215da8afc35b02dd45762ae83870309) (ReplayFast.packedGroup 6 0x32398c73100191cce399800ca4c317ac02d845507a149562fb83dca44f015498e521f80b64b3a8f0c3f125d5476e0ce927ea3971bec93041ad8b7e06b28dcc05b24a91c4637c8710a32b159c90f51898422489a8b4c06d23c141a603691da81ff058c07f468f8df61a3a120c1a1048107b60cf81ec83d7067c0f5417d82c205f20e3c19d038d07160ce81c4838306740e041c3833a070a0f4c19f03d1187e37e861e8e1f1be4387470d8df21c32385c6f90e1506fe0ce81be8e271be4389506386d21c12830c06b2395417e2fd92bca0bb01bc8dc50558a9e4652822c05500b63d4a7acc445078109b61a3834106110746136905503a201547ac43cd8bba0e9c95583cca06f12342734fe78d0a1a5a136c26d08062032136c80d04da017c1f085f71fce418a7acd3391eb13f9e822905e8e571a94392426d901a3f9c395806104da037c7ac8051239a0742136cfe702aa4174406840d20c2016482a426784ce0ce4136482188060f82395cfe7206e015c834459d9012201c418882f0e562084006859d0d8541a683092cd20b9419601c84030105418640681d120be418483190458cda4112830c40d00c63e9e2fb83e0861f103426a830e8f63185432144a7860604fa0e8c7b120ba4c4440684a720be41141008fa71fce017c82a85dd0f6241741f7866d20c600d407a81d1105e201c30292af265241a42da906120ca1c2430a84b70c8a049497d91689f4f1ec49874dc78b9a4bc240dc39b23111ec682284a70392417c4068601044e1ec41f38039267a4cdc8308fe70b9a053495283c28f63129c82a880d25aa3e9c0a693371fcd129e82f9055101a371c81b80610f620f9c1f7905d00724a74822881b1f4e05347f390690dbe19b4339906320c218542e684a724960f0c347850b05f603ec0a2481b901a00e482f84b10786173433990608f6340dc40d8fa70f6241740aa933f1fcd45a61b99067a4b6098a3d8d0452656419c8349055074e3e9c964905f042e4a04403882f0f624a6c7f385dd07a612ec406806101ea051417d80350dca4b649718515244645a409252d9a0be41542ee83a71f4e4b2410b9281100e20bc3d883d3097620340308fe701ea05140ea9055101a037c7ac931d0cbe418a40dd037029a056c7f3905d10360c1426c814290374114833905f042e41a40ad905d20be41542ee83a7101a1b942c490650b720b4499486851012201c418882f10361ec434b83d3093612ec20c85188f071e943c14779840a4bf20e8c197074e1de43d881d125b20f4a9a0c4bb02894cfe82e905501ea4cfc3dc87ed1016411482f83ef0bba085c9409329255e19b42da906520c2418c25b861523f21a74925533f901a018482f83ef0bba0e9c1e992bf0976419c1828144a67b19cc82f533b8852113a96ad2c9101a417c2ee82050c0a201c417877925fa3f9c02f80f525a94b2640685b525914ce606f880ca66f00e420c92968d7f164435f5335840a49649228604a397067c18291ca82f305e406253338fe21f4641b87d09daf0e9c76b527b896a49ea406c80d20894cc60cb81d0a5fb065c2ef92fca5f700fc97d52c3832e4c7414092c283e301ac0cf830503e14bee82f85dd25024abc2da92fb20c14cbe0218022a56705cc08f4ed789820f4a406ced702ba2032953c197254d2036406905d1dae4acc4068ed702a23f9c03683e520be17dc3369062a65b177c96252b389ae4aca795c06907c9203676b815720ba3b5c82a81511fce013c82f83f304323e9c25892c11e5601dc3a387a5101a4ca483286e520d14cae36f9068a65316e494053278c2e14fa3a2c7ed0e8a01da93ac06f2375137e93a874689b7137c26d52cb8f06167c3d28804a52701b494952bd80da13941f152878a9212e282fd2bd20be17c494383e725964b9603183e0a5a30f9c1f052cba5a23b5a905c55b24154af69658ed7257a4b9482e52bda57a4b2c76b8061206e017c7f382ef20aa17ac023905f0dc21b9c833906509921a143618827101e1dfc98c81fd20894b2e82a928720be0fc482e92c725954b9695e805f259b05547f352bda0aa4b34822928720ba417c1f383f11dae4c9481b805b0bd607f495e9067097e0bc492c87830f4a20ac361868525c94af695e905ea64b00e4991c22101054b36966905ea64300e4041474f8e920344417874ea5db007406b52e3806a020a963c5c7258d207e3c186970f4a207a96ac05b25d94b2e0ab8fa6a58f12c4963479b90861e6c19952a589623e9a943d05f25aa4a940348f5900c63b5c0368fe700de40dc02392e3208a102c2f881ff25961d143f68781258a17a49439066a60b18342d952a5a5aa4a9482f52c9896248e2962c19703fe4b12952d2a500be3f9c987806100be107c03c90371fce0bbc98252a59dae415495292b300d640dc10192c890531a14414531f8b864b7a98ec5e308ba0f4298dc0cf24854c6617792cea5ab4b4476b905f25aa4c5e2f8840f07c146d60cf91b4a62b209406853138d9e0c3296ad2d11dae417c20d9055259a417498a903726264b3482e81f325aa4be602d92f8a62b41741109313810600d4988c15b1f4d4c3e0aa905ca61b0db4131530b8d9e13b2976d2cf24b20bac9769066a61303443a887b4a60f14d429784e6a60b40dc06f90451eb207f41398a7d14b649e41cd9303868e0a52980c3390529)) (q (ReplayFast.packedGroup 6 0x3ca61108580898f20dc0309325106e018499081d102d2131c41b933500a2018441781f3231611547948fe500a219dc7d490770bce1fdc26482f30dca1edc83987e525753f960aa867720d53ca60aa8f28822f045c07f4fa98cee41d436f90769e53412482385dd07a248c4403929d209e3c8e2dc8604906f131c0b490451e463d547948f531e9207f441b8155061a1b847ad4f29a6223d5c7a985eb1e92015c0f987ed0f021ee41e984c125d53c8e82281691e463f840aa8fa920713c8e0e88169098e41147f293111e4649843dd87830bd6015409781d304e6055479490469e4749843da875100aa11547f1827301a202140728f229fcb05a482293111fca416c3749056a08b07448228580a5534cc495883d2a4fb04cc1e9520589620f0a822c4c702d2074498a822704ee411422a92a91ebd411693f8a9c9fdf021496242779fca115413b4f5f82622a8241bcaa1026629f23bec273039d131e0b4877d1e9207442638837258e3d160a68f44906f41147ae806324fa19ac7af477d8efa0184992877d00c220bc263816903a24bec7f783eb106e14642c49076906f12c441b4fefa3160742432c5eb04e648123bec4c70efa05a43748fef10ca4b1c0a68fa090cb131c98a877d10ca3ca60e884550dd23ca4829400d801a0342794c1fd1e514b3601c90358b8e0f02794c6e902d23fbc028933d20b51df698a816903a240d493f92fb259a01440728f290efa021423792c4a59b177c2f59058a06b40d41f5903a906f053441b4f299e5e0fac79452c584e62092263c1d1259a4b142638f5b26220fa47ab52cd807201844178083044220c2962c1d102d24b34962930f00a2415c1f4845520724cf62f587ed26731e043dc813107a9415e0aa9056a59b00e4031882d259a020a99acfeb0cee3f8a13bcfe100a63f947f58fe3040209da996cb8b02722d62006c75100194cae1e083bf0ba212e2994c2ad22c94c76078802d010a1cb298cc4b70ff94c5603183dea623018c41652c5a58a0fa482381fd20714c3e7f483e91fc94bf621480929b8b370c6e2853ea5f73fac1f58fe4a33b0e6c8ce4fed85de0bc47f647318e621e020b4c03902d14bae7ad86e91ec54b3e2e18610a58b40d40fe9042a553416481a820120854a6e02982730bbe073a93ec5f707c541167ae83eb1ead1df682183eb2091131e7ad83f51eb905a60e881690efa131a7d2d2b1243d1df6374805f07be21943be84551ec51df602f83df252e07cc11080e510ca41141d38fa500be0f7c1108865208a1ba47b180e5044207cc3be4fa5a58e3e923bec77d1f531ba4820477d8bd609cc0e7877d0ea2034404286e91e613e962e386e1259d2196374905a898f07440b4805f07be020c07281f304423e9443284c708aa3d6c7a992f91ec21b747b144c7898e056c93b92c490cb0f7c4324fa583a221941f490451eb6411c796903908aa09cc04285eb1049219693b8fa482d3017c041805f24ee05a493e814282d3017c1ef88652536462c07281f302d211542c0cf55095b19dc7ae416982d2160428c854d095a284c17292a9178e04247d4529b80be4a6a344c6f30d121bc294dd27725d53e9682b815b1f49219602f927708de21926e7c319175d2556258851890cb017c1ef8227106225541f58fa9253a0b9483982d110ca1bac2c4847917bd255602f83df231521961828142898f41147ad9047207209de2f5827304e34a6c8dc4169a5520e9c09590491eba373c83a8f2f1f5201542f38085005a0f443da87bb0ea203441388277028203bc399819b12aa131c0c287650ea60d540b4817d10c94aa62ee867720a63d543728055209e0f449549328a5eb17341e052f1805a1cb2975d2eb0cee41ac0ad8fa8a5d7411c0ad8fa2a5b3183437086e70d1e16ca96ac39b06114b3e7d18f5520663c9c828802d032e021492c83c10ef610bc3a5872d0206028a966c227105e20c2964c0a700454b168228fa31e8a3e84961d2610bd609cc94d52bda2f21eba955c5ed239d4a9622a84531ebd20960688825039d20c6418905707d641aa94dc7bb0f06073a93fd225209207f481d5225840a085c819521d8bf207b2902d31503a5462e821867720b1210e1758142906f3ea41f58fa490630fd41f49058905f17fc1f1482d8be20f8a39fc6f50e7d209e2ef9334902f178c961480f882e4c82402c3ef2651200e024932c9003013496247f980b64bd23fbc3a725351fb602d93188fd7065490247e98dea48723f3c6f9244910d62358434835706540d541a9832a06a20d7c195035d074e0cb81d28397065c0e543d3874e0f4a0e7c197039d07360cb81cc8e371bdc38d47178dee1c5a38ac6f70e291ebe37a918a879f0e9c1e743d5874e0f52383c6f50e0d1c6637b87188edb1ebc3b647618f5e1d823cec7f90f391f0e3fc87f68f4b1fe43e147338f4a1cca3a3c7a50e8d1cc63f687308f731fb43dc47c1902e1f02079c82d01e51e4e41b87928ea720dc3a947bf906e1efa3cfc8430f3d1cbe407872e8fcb203c41342b990620ae23a5c8310e951c9e41787268b3f20142cf47e39006167a3f0c8010b3d14863f585208f9b1f9429047a18fce14823cfc7e10a411e763f485208f271f8c290448b8f9a122a199c79f06651e463d083328ea71e7419942b98f220ae2397c793057103ce3a980f2801b1cbc00647278e4e) (q (ReplayFast.packedGroup 6 0x81c2ef8333263245542dc80a3227e0fec9c584df0c09028e079914b273e010c199931922aa16e499f90b30bbe039c78d82071f22021425883c3077e1754217907901461dec15a40a381ce3c6c013874b23c6028c0d781670b010cce1f3933f2166039c78d8f9101e6452c2ef820727161d0433082b5900243aa079cf9101ce3c6c013939f00864cfc85992c7227e4e8488685eb07e203cc209912d08aa490c0fc8e9b20f103ce9cf92c7227e039c78d93a1221a0fc499f90b30bd60e9c2e391510bda3e440428027008604040cb80491d320f04217861103e64e2c3a187410e961cb43309231014a028c0e7921f04ee0f4c1b2827b04fe0ad425e80f306654e869cf8401258e44fc0738f1b23ba01b40a9902ca73f039c9b88f1aa6f30b340d444d38baa134a99fd33f26f2452a99ac5d5008a4cd29cec1ed103607ba16ec0410ba60b740e2534989ae4e5299fd33f221a4d24875538d807e0efa9a4c06f269219dc1fe912ca40b0ffc902533f81ce3c6c87582191f220fcc2ee938f227e4e34015802720f23d0c9ce8445267d4e362ee80e71e360fcc87582191f22490c22a912d08224e7c2da85bb0b7241e49c69154a73f039c78d83f31f220124875821900ee4a644059280a73b039c78d91e5272e1044258912d1fae11540149242a73713841f253998b764d6a9cbc5d5008a0f129cad36520594e4e1f385c70c214e2e013804900ed45469bc914b271645429c8d38f227d20be26b83ff105d4e3e073815d1e354e3625784d3808a0f0a268c4d309a214fa9c5c66d21d54e269af80e700ee3c6a9c3c3fd1eb14e1625b82dd078a02f40e353838962483a9c0c5c708263d629bfc04326313d6601f8f58a67b087c99e52a78bca4a9a9b0d2c726c14df603791eca6eb0b3c9ba537ba2aa455e3719156a6f3039c78d815d02ae44fc9638fd6a6ef01b48ee536f8bca009c9b753758b8206ba9b3c5e3004e4d9a30fc4270c3d4dce15d830aa6e3055c7eb536f85024db603b936ba492073a9b4c5e326cf114c921536182ba44fa74dc1f301ce3c6c74d8e9726ca40b49b0806b26794d9607381511e354d8e2ff81eca6c342cc0ff90eaa6bf039c78d821521d54d7639387498e9202927f7c0531fdd4d6e017824724594d3e25d83d4a613015c177933081cf43ac073914b01d64cfa978c5d30389039e07386e922ad13e615d839b0615039e07384f908124c2497852eb8a4613aa27cc0e700c613e49759079269700dc041534386e64662984d30f01cd13e687580e700c60204975907904464d248a540e7a5d641e489f910d01ce452c1f780e509f207cc10e90b3268643ac41b934a89f34d3c9759079006e4c240e2837309f14c2697585d520f113e69a79199227e4434073914b07de4c249759079006e43ac9ab90b309f24d0a9abc061010513e6100827314b5039e9a79309221a4bac83c8037227e43ac74d8e97044617240e2837326b242cc2f5805b26ae0fa489691e501c2039c2408f911e8646643088273010a17b48a8845d01a22e343a884f90f6a0f529abd34326964bac83c82230b924c2488680e526ad4d66111803700c24cf29abc45521d63d0c04292bb22a24d562f68610a6a71aac8e5534fa5d641e401b90eb01d644b433b914b04464d362e481c2a687037c7c85309a1d6106c20a933f22954bae06f934b21d64d3481682091f22017c9a792eb08aa115c984910ca5d74d3c02f913f21d64bac8a591dd221a0fa441b934315394d46072844ea69f43ac20d867722954d360aa913ea69703ac89653498cda4c229a3c44522594bc6978914aa68b13041f483d2a6870884859533f8cee44b299ec5f30b924cd60f781ed038a206c0e153258baa0712990c34104d14c5e2ea81c2a61f018c98b41bf806e06fa984cfa722a14bee18682ef15054bc689692eb8cee43aa961c5df040e073a83ac5eb00b609d42298270a0e30a4c2fc91c89daf0a4c90e4581858e048a13bc0591dad05a60b4841b04ee16040e8427784ee106c0b44f57872e0e92797c5751e4f1e4c3f8427782d210647ab805503a2115413b806102d20f9c793906b209202040728f2f010a4aec83885f903da07bc13780d10ea21ed41e792bf098241d41828feaa5770154913827926113c9e7ab816900aa074422a827700c20f9c2ee83d10f6a1d4495d85f9010203940f6826f01a2021433b8f26a5770744826c6770cd641328ddc2bb05bd462e2fe81eca0ef0b0c8e54f5783a23d5c8c54f63847a16ca7b0c6ab0d520f127aec4b707893d6e2d486429eaf09dc03091ba9ea718743bcc08b048112b60fe87ec84ef09dc0e881691eaa1de47ad841f09591de613b8f5303a205a43bc8f571eaa0f9c33b8f5d1ec61b747b0905783fa4be23bccf55081e12b213bc1690836074413b92bb206509de0b4841b02d20f9c83b81d124c21eec3c185eb00aa0f1c3bc827303a6415c09782768ef305a41f3907703a249843dd8783209201541e392c30ef209da961d2610f66065c02a83a700be0394793808524ee05047d180ef25e14aee33b903aa0ef07440b484030836462a839c56f0325415e42181d2983704bc60d504fa34e1b52822c5450e153f963ac915e9f53017c93b4f498bee0f927a2c0570ef13ca63cf8756906f014c96144c78c2a4a7a0b4c1d102d220dc03084c71e923ca404180351e89) (ReplayFast.packedGroup 6 0x35aa2dc0df05355166022803919b1515e0ab8d70a8ab1574a04545382ae010c6b3545181c6333aa27c04d254d5136a1786690072010c67c944b82ae360aa24c0d723d1511e2f981eca88b09d40ff8a3ea85f058c0b291f1285d50fe071829aa877038c6ab5423a88a508c694542fa87e50bc19d834d04d2058c1a181650046067c14b944128865094a22943b1a515116123824b1ba5510ea21827904e637eaa21c53d0a6614ac29c8d4104ea47a2a20c16501ad50fea17833b069a09a40b1834302ca386468c8e1d1b7e0934011819f052e378ca12828101ae3512a1ec16302ca47c2a1dcd171a12344c1398249284950de0b18165286d50e633a8d1ea6db059406b826f26d950de0ce8022a86b058c0b288b3004550cea1981f504163372a19cdbb03fe3362a18d431041a08046dd54319b9a07d46f9542f82c60594011942d8b5a16c432c542b88061004114542982ba3482a13c6731a4950960b18165114a008aa11c2491a25508609881828fcf152c1bb87e6a83f17fc0379334a83b027c0b8541b88d6027c0b8915127b1506637e861b0a7d505e0d0819f052950562ad86f70f25504e0ee8228a82308ec14d46af8d421abc2d9540f8aae156c633540da6fe05f2060c0c102f9502e29a852f09d550260c38255a38615d2128c255064e0942a03c54d0e3a1a94a0153b58dea4ed2a02c6170859500e1be870ea803122427b84a2a7ff0a8c32990e6a7cb0e549f253db8aa64f6a9fec1d504494e4e19c833503ae4e4a14ec5d3038d0a6614e834105314fee244879ea7f3075418653b5a76a1c1a9fbc39b03aa4fd61368296a7e71c748db53f18b92071a33ec46d0cf91d7e3af8716a7df0e6414b53ed892a03fa9f5c371236d4f4e29284ea90734f4c41c53e98ca64f9e1ca85690e314d86080936089bf08cc26f53e5a2de06228e8c0c723a11e163cd8785049d1e3e3c78286a7c701ac0f4478f8ed61e3a9f0c1d5052d4f7e2e985cf0e254f7611982a304a54f6e1be91b6a7b3109421b53d78e3a4f56353870e8cfb0e2432885650cf94f4e3e984a2a7a31adc18653cf83c249e29e6c3890e2d4e462b29390a7970d8c34a8704a78702d49e153c98ace0e549c853c783620b7a9e2c6530e314f0e0548022a78306c411253bf85760b8a9dec6a5274d4eee297844ea77308d406b53b78b9a0f0a9dac79d10794ece35b93b182560c329d7d1850e0d4eb6328867ca75712e49d4c535089d4e9e1bd871d0a8a1c3a3d2c7a508651e563ca8716902310942194679902219e29d2c5d107814e8e3ff87b2a74345b438c539f83f242129cac1e12727035414a47d58ec21f529c8c6510e314e3e2b380cf03114e2613193858b9e07129bdc3690c421c1a9b8c1b105c14d9624684e8a6c31a441714465884a11929afc06700454d2641e87c30ae14d1e05e82688cfb19f438c533fa3021192827c5f5209d4c6631687af2506093a3e3c7c708bd4c4632b8718a5db04240b752a9868e0992923c34104c9483e3ce884aa2fb0e6414d51578d7a1c5a8aad1a526a907ae2f981eaa2a31f043ae514b8bf64b923d2c7a5107944fe216853ea25b20ec3e08436a21b098c11c8642a1d712e4859c04325e941e609586b7061540b60ea82949faf17240e04f9180da0f7a7a1c5c9006e070a78dc20926b5039e20793108147039c78d93710146039c9b08f1a8f2301948be42b58bd6073a079d24726b5028e0738f1b0146013c07940a3814603ce3c8910c8147039c78d8f91004a00a40138fd71e8603cc8a585dd01ce3c6c1f98f91004a00a47eb80271e860ad41e988070cc2028a079c0e71e36452c1f985dd01e50ad60738f1b22960fcc2ee87b9101603ce15a90790baa452c9af8f2301e53e460738f1b22960fcc2ee93890e82198491880a307a53a6e03292ed029104ce0328140824f0de409340a38976039c78d80a326ca40b40ab92771fad028e9af80a300ce0194859902d0266487a1c5c5bb00561d0c3a091e30cc21fac0d792c306be08cc1c54e998056491c9cc42b581ce069411782b48f23028c0348e9b22a10e2e2ef804d25860e2c99842b5856a43aa1c5c2b307160a1c3c68790856b3a640738f1b22a2028c13f90b3009a4d7c15a9079005601dc3a191e3225a3b5c7c88f43273210048a5512da21a44b48a880a304fe42cc2f58e9901ce3c6c15a9079005601349af80770e864a648f1880b26ea18148aa9157229544b615a90790b76452c2e0937a9f23036c0514e99814645440738f1b07ce3b5c88683f31d32452a76bc0691f4d3a668a885ed27250ad68a880e71e360ad474c83e71f4e44341f9914b0bda17243084e99856a454474c910d1d3717dc1f2934927213a660738f1b26e2454415a80a304fe42cc9ca80f50bd6039c78d804d26be05048e284bb05d64aa22c0c7450f010cce2ea84111eb10ad60518065272909fe0338ed681474e7c99f90b301ce3c6c7c880491d32028c7a182b5271e44fc96384b122960ccc83c802b04f601dc1f383f9268e483a13dc5bb0056177c02487430e82478c33087eb035e200c961933105660d7c13d827f09bf1e6c3c2825286674cfc859939f00860ad49c7913f0962028c7a18f910baa4e5c90283c3088a44341f3912d106e43aa15ad33f2166039c1018f1a81e74e148aa40a3a73e010c99f90b31f22039c78d80f32296)))) (q (q (ReplayFast.packedGroup 6 0x3a8e2e68ea29b170e2c336804b28ee0864a308601004e362ca3d85dd009e3a6403b8dc90e8248c469b84bb0822058c0a08d8f045e3d7a6c5c38b043214f4299852b0a72517c6c58dd71d32012407191e8a8bf517c6e451cda39a08a2a47c4af0779012e1c5804b0cee347a025c16302ca47c402553998cda3962025c38b28ee0864a30948f28f6524c9cc866d28be1ddc94c867700963962a49c38b0cee0742a48ced701d9523e013821902ca177402792431d3207449b384551bae34fc9b680d7052636eaa3dc2190c0214f4299852b0a72371474c866d009a012471e8de71a9208bc13f545f84323a64336804d009239cc6f7945f1aa1012e013938b00ee0134025947b1b26517c69d548d99f219b41c5548b81c633a2a44c08508ba4aeaa43c4bb028152162fa91cea90708349cc54778716001c1a68163067605948f882630cda33e430a85cd0c8e110ca38c67719d151a61d88022a8c30e2c0b1816502ba332c8f88cd9041a4e6433691e319f220240b2816323e2336410685bb250219dc672946919d14b7e021864a9d47110c96f4e019d4617e42fa8e009d473a8c2fe8dfa9a6f013c1e948938c2a492a1c5c38b28c234dc70a838b000e51dca3c819d033e36fc6f182270b7608442ef88930c0a201ca3884031c0d51e601c816302ca008aa3bc03907ce0fd4a37ce0b20d31734663438b9a6e38541c590690436338401b946ea0d334dc70a838b28ee383c003834d067651e401c8ce107f20fcc7058e07008a010c22182631ade41a4a40c5a90c8d51ee0b184d7028151e61c580391a6e38541c580251c1e3384a3c947b00ed51fe2dd80451b7d51f60dc8262a8f71d0c8f18045008636fc8c48d6ea8f3013c026804b1c0e378c4178d96a8ef1734003546f842236fa1c5ce0f000e0e2ca15c5cd0822331e22183c0871734dc70a816502c6008c2d38e0b25ee0e2c1f383eb0786381c28583e28717382c70a866b033a36fc0cf8de303f634640178cc728563384026807701da031c1c5542b9c2a06746df819f1bc607ec20c8227112534de0b181651a6e008c00385c3069a0cec295819d0b62098ca158e0f0c8a50be373942ea85734640ce8dbf005e067c69b800728de07cca3b83e72856106c7038ce1009e51c43a08076a8ef067c6f1819d1b7e0cec1a682630b62170c1a1852b069219141e186a51c421c3c36e830905c23894167947585e2239aa37cd3725ee001c2e1946f28e70f9c308546fa8de33840ce8dbf033e378c0fb841b112551c60cf8de300b617ac0ce8dbf02c61984918827707a6365c25d814905d607dc90f546f9a3206746df802f033e378c19d834d04c634dc97b800702c201cc0fc804d110a213c967809f07ce225c23f80ed0802514c70352f782c6059497b546d852e035aa30c15d19c134dea288d36a8b3185496c8610a8730cec29584430dce1924a17c6e90e1d504e1788a6881431a9425c4007a85e028402280391b7e3384107833b069a09a4a1780a11c32346469b80451b7e09340218d6f0072338401281ad0ee61ddc3a6929928a23854a098e0b08620fe4052800700ed504e70a8dbf035a1ddc94c8ce10822504c8348e07009e0fcc03b5069a0d250e2a09ce1519c2504c1f98e071b16199470e54139b7e09346708163148e052ca09813f1b2d51463748e28a873052c6cb4d37807233840218d6f02b2383a050d42f014234daa13c0eb1ca9362e2028fa69a6f00e40218cf502ae36022dfc1610b7e2c9a050d42f007202822dfc10b13950286050833b069a09a4a178d371b16092ca1c85bf28b2010ca13842f0a5614e49039461097116fe69b942f1b16477c125802528b216fc3b9874d28a2513604280a4a87334dc8ef8413284f19cc67840a1a85e34dc01c80a123bf19d467440a1a85e513469b80391b16092c0129459032a010c2df84111f4e33941d391df01c6333c04280a0a3bf0154a2845bf8b7e3c6a050c0a119a1362e01c8cca9a6f362ca138d8b1a6e34748ef94389a6f362ca1786731a4a0854a3683f11a421ba469b546d804a013c03b874323c650f468985bf284648b4689546b809e059406b82931a2e07fca29c5eb26d9362ea26942f1b16514ca35804f28da19cc6a9944104de0a4c6f981ff0bd6073c3bd91e3035a01146e6546d809e0e9c1258025010a19cc02280431b9a35f40ca820b035a02863b787730e4e1d3408180a0a8d751a43398e34a8d317dc1fe83e0a8cf49249c5546587ce0fe476b8e34a8bb042c6b854539b1619d43398e509b17092ca26942f004a0cec1a682690a7a0584295834928a606940ca85bf04164d6c3b794651b16113ca2e83a7009e03cc1f68e5d00860b9c6ba82d313862ba404b81030e4d5176a328073004a51741f380ed1dae519aa2ec20b0b7e4d6c3bb92990ee61d3412580f32716001c05284311a9a38b42008ed69b17514c10585bf26b61ddc94c944d285e00940b291df1b1603cc9c5804f009a3524a2e8de69b175194a3383f11b16010c0ab8d789b17055c02186e91b15519e19d824b069a09a4a3386e91c91519e72081a5067614ac1a485391c62010c1738d7109720b4c24e8aeca8cb1b8c373815d1cf5518ea318e2d07ee38c2a31c3ed07e23932a30c42f240e0cec37186ab242e51841668d8aa8c318ac5795453a85e058c0b291f128a5517e0b2945d8526) (ReplayFast.packedGroup 6 0x36eca18929b1b9935c6a3c804a99fb0d0c1a682950e9650f4025838b1a3a345c6848d1303ea09cc0b1816500724bdc01183e10102221a3a5d43d0e96012c1c5834d02c60d0c0b289cb052a33f468b8d091a2607d422a827314be235c03e802299fb0d344e5833b287a098c3a5804b07160d0c1a6829502c6059401c92f7004616c432e9443114a235c12392a4964f0d341a194389397037c025474b8096058c0b2874b033a00dc011474b9bd6347c025838b069a0cec1a1826303a2091c0fa80df052a35341398a3f00fa50922dfc16302ca2214011409781be0a52025c34d0686059404b804b19fa025c2df8ce902c605940cf932f239902866ba814b1b3d012e04b85bf19d20e2c10a89cb000e18541c5804b012e02843a585ed0cba16fc6748e2d009e35c41a68343164e0a54a298dea964f001c30a838b0096025c050874b0bda197414980ec9397025c05085bf19d20e2c025874b000e0d340b1833b02ca518ca3089ca8d1707fc2f592428b7f16fc3458d7108da2c9a6b8c16302ca47c4a3d4b278d1602845938d1d07da0e2c04b8d710bc634b4a3580ec9ae308549214b278d16009c1c580970b7e10bc02580a10e96001c1a68163067605948f88263263e19bc23a8dd71c7a082c02792430b1e03ca345c5bf085e0e2c025809701421d2c003834d02c60cec0b291f104c64c7c96845bf82c605942df868b23e23362345c33b069a069413185bf19960e2c12380070096025c050874b0b86058c0b08b2719a235c430a85ed263e19143458043163a0eb40904d7199ca058c0b28cf908a622d49974b2787162c9c9684cfda8da03b2593c33b069a06941318ccb0716091c003804b012e02843a585c302c6059430a85ed263e19143458b1d075a105c1d88ced004622dc24e8d050e1233f258ec2250c21272e2e189ca8b7f001c1c5804b012e02843a585c3069a058c19d81650b7e0fb4a3191f104c619bc71e89cb8c2a50bc32245bf8716025c02580a10e9616fc68e821502c605944e591f11a25272e02780070b860e2c1a6833b034a00ac13180770e8248c43378d2d0c2a19143458d1724c217ac9b68d088b7f025c6be838b23da082c19d834d034a098ca2280a102c22c744e59435163203b402183b5164e16fc6c18d70963b0cec1a681a504c60e2c04b8007009602843a585c302c605840b28b1d0046067c2d88853115e03b41d688b70c8a39040908d829c83082c0138de71c92013438480f30b82390258ec33b069a0694131838b012e02840b0804307620ee44e48b1d01da51746c1c20b004e0594027936701e601dc2c7874323c606a406b936d022235ac6c181d520e151160b18165110a2924a348a46a3db0e2c04b804b01421d2c003853d069a0cec299852b0a7250f41318dc5042a013c01385c326ce01dc6eb87410c2a48c4322868b23d94d6e29e834d0a660d0c295853902ca0a5ca2451ed809e50cca224d7d9afa1d04918838b048e090c0138097000e012c050874b0b8608548f6935b26ce50f46eb86150c8a1a2ca22cdbb24c217ac9b68d3e8d170cec29583490a721a2c925535b848e058c0b291f11b8547b605091ec9afb0e2c12380a11afa47b60278dc3286e0104a2b4d7d8716009c6be482f9b36052c6b8474b82c60594692874b048e20ba6bec21500ed1d2e6928cf11ca238d40b181650e9620be8f88dcc8e9720bc02783ed004e0594105936700ee03cc74187430b1e1d2ca268d5326da035c1498df2905f013c1f6802702c605948f88dcd041603cc2c7846d2485028602580a123da33c40b28163033e008c0218d7d0296369c417935aa87f1a6434752d18cde33e2924c07724924a9a8e6c1571ae91a2e34c868f0dba1c3a050d1ed078e025c025838b02c605946928cf11ca237cc01381ff009a19bc74191f11b9a03b4a3280f30b1e4db204bc04b0716517c0508d251d0633c40138097239a50fc6f981ff009a4a9c3c0929900ee0f9c3458d5325a2010c97b543f82c605940cf932ea5a34b449c551cd812e012c0508cf107163494a2f8e83069a058c19d834302ca50fc345829b1aa609e4a2291f104c6373412391cd147d51160f981ff26c637caa1fcd7d080a4d6e0ac8e68812f012c050945f069a0d0c71a943f00960284678945f1d0651140cf838b1a4a001c1a68163067605942e691f10886008c1318043012e4d6c73483f12912035c6a9535b8822523a04bcd7d1b9a091c1058195009e0e9c013833b02c20d2474382e70b820b4c9ad8ae91386040c3b780970e4d5116a2f804b01423a0c678838b1a4a0d340b1833b02ca37cc8f882631b9a08a4123944481430d340b1833b02ca518405054919a2e37ec6f394891a8150e614b94408143001c2e1852b0a72110c20990b3077a1924a1c80a0a91b48a4052542f867614aca17547b8056009c689545f800e517c7515241809e49048f054778bda1962a30d1f104c5517e19d834d287a098aa25c6dd1a094e663748d048097001c1a68163067605949cc804b23e2098c751404ba732012c1f3944b19d20faca488ce4a897012c9cc83e707f20fcca488e2ca733512c025838b28be0fe49cc544b80960f9c1c58007291a19b422190b32895517e3368cf88d170d341a1816501ae1a2c174404b82c605948f8804a9b1719b471e404b80960e2c003834d0676098c3368d8b1a5a)) (q (ReplayFast.packedGroup 6 0x1ac10182151bc5355e01e8d569bef16646fb8ce1041233626fbc20f042a36fa6e9d4331bc636fc0fc8ce09b5737240cf816302ca010c011806b02a6363a6c0c0432569355e2e7825f038516662cc805f05a516662cc8035256a355a694c07b05a5166669485c303e60cec1a485991aae107c041805d253a48e417181c50a1603ac3748169041238a26abc0e5009601846ab81551b2607f46cb4d579c1e07f46f74d299aae34a470a81fd1be5355e6948217040a378a694c06105a533d606c804a91a30a0422e932c8b33003c019804a8717058c0b285b100450b4e07580e5071504d62fa865c800f001c72a8135082a33d4208815d1cd904d674b813505a6355c034805d00ca1662169c8d11bee04d474b800f000e39541a6833b06860d240638d291b56017c0368cf51c720fcc1f88e7f1cda4e0496392b91b023a4c74e8dd304d60b9c1698e19052a09cca118ace9d3b4b1c9c0834d06760d2413482e323b534a60038e5501d6517a468c1351d2e01bc030806b0b3338e467a8dab07e60fc473f94531cd904d674b800f000e39541a6833b1d3a4a4c67a942700ce01bc0358d571c7236ac0748e1904d234a4013938b010a1d0c3a09231026a291c98b9422826b0e9c02381db03ae04d439685992636234209ac135026e2d5c06783cea84f001c72a943b1bee4a4c67a8e9d1d2e509c6d5806d1c7217ac0038e5501d2386469494671001509e6fb929319ea3a7474b8047000e39540748e191a5209cc013938b010a51743a04e9d800e395474e9461284e39faa30c2191c31509e74b800f000e39549c081f3069a0cec70c826904164d346e95293800e509a74ec0eb19e91eb63d6922c9d2f001c72a886581d2012a003c865000e0394694486590ca355c67a804928c2374c0158e1904164a4c03b874323c64dd474994691c72115492185e71d2e1b5c74e5469a8c2374c67a802b1c32082c4328d5700924a4c03b87410cc2001c694834d007e0d0ca328df7052a089494d827314b6100473f546582c605940cf806f004551860b1816523e251846d5946d1c315186a308e3928d251946fb812b10ca355ca358e18a8db518471c946928ca37dc032805f1aae33d40ff8836a8d70d341a180c708aa09cc038829500f62dd2a30c06d00c65182a34d46919ea4a4e1fc83f7252639fc7368dab28a74b1ca295469a87a0f9c0038d29007a018c71c83eb1cfe088c9a680bd25995196a1e806100d651866d5945f82a233d2a29c14b1b01219600380db1a51001ea298cf528be355c04a800700ca2192a29d45f1aae0254a29545f812a517c67a946108aa38e40318006a8c351846fb80c708d214f42958095089e0d3419d8161068609a470c829504e627845c0809f15ad5186a2f8cf5012a0184003545f818e11a404a807301d94a4e1f683f907ee38e473f92931cd9209614085e508ae2092a2ec1970cc2073c0e58597026a1c9aa2cc0d50095515e2b48186a8a70174003544180d25102a25c3ed28c950de0209436a893019c06b54459c1639649538deaa8730da438354359c16114c703543182721af46da542f9c2a0fcc7035425953a033c52d53639aa60fac6a4534fa5a2115c22a8e3ca65f01bc9b152d18a7a14cc29585391a9a47a42298d48a56f115452f52b582c6058495a51df8b0e064a8e6c3ed26cd21960a88daa880f33842038ccf10ca038c8ef8cf490cb47340258407199e01a40338cdd00ca33841a68343256e33e414b82752896219295bd1cd0096101c66785ed256d4b162e1801b069214e42f69458a56f185406a865ca39b101c6678ce119e219dca45486599aa3374672853306860d2429c8d01062213c426482f716b9101e670804b10ca3394037806d0686031c1a6829519ba09cc2038cd519ba0d0c1a4830703fa0bbc52c440799c2012c4328ce500de0d0c063834d052a101c67a86692399101e4328ce5256e17c4670804b00de0d0c063834d052a4b1420392dd25a233a2962d2b710ca3394025806d0be214cc29c83dd1a0a1b7437484eaa56f012c4328ce500de08b2952d1e523db110c1344ccb819e292a432d2a519da012c432806b19aa332c0a68cd09997058495b4865878e332c04280c719c2012c023834d0686337414a807123da09cc2f5886501a20bac3a881430f6a4d3a952c04b254a33740358cd5098213cc2998539078e13a46658ce1069a0cec962826f04f233e496d826919ea092c0678b30a5b717e496e52c580964a9466e806b19aa13cc2998539078e13a496281e125b613046658ce1069a0cec1348cf5049604bc58052db869a031c1a1829b009607948e752c5809601ac66a84c109e614cc29c83c709d2197c67c845d17154a9667081fd018e012c0e48343069a0a5467085eb1996021402392c523db11748e6c65f19f139062759314998f173401c8415198d012e1c580eb009535c652d82ab15a90e2e025838b033e51e267ec66d1a59272e367830a8717272c1c5474b88063b5a2dfc53d0a6614ac29c8d1d048e37121c5c74b06760d34a1e826300960e2c0038343052a33f46b894431b0650c4720802f048e41c4a4187730e9a173401c85bf01020f04217944d1a9200e497b8820a0e3354c1398df29c8336ec1398d3e9b07185496d4d71871633f41a1834d052a1d2c19d943d04c6012c6b885ad114a091c4108dc29afb) (q (ReplayFast.packedGroup 6 0x3cc2cc816102ca0314121869f0fd61ddc94c8077009a012406d8d408d3f001c0b28161018a097c33b8dbe888f03cc00386770b7d04d60798007026a332c2238025005600a4421867700e61664003816102ca113468780c504be20346b385cd078a50ac25b8dc91b56376c6be92451009111e33b803f0b32001c0b08165088e013c03b874323c61134062869f04861fac687469f8b32013c03b87410cc21d0c8f180070c2a0584295853902ca0314121825f0fd607446be819f0bf217341e2942b0c8636ac34f84b8888f1664003816102ca38b422380dd018a3524121825f0092370c03b87710fd5332e2cc800702c20594703804f0b7e01dc3a1929923c6202c665844d018a51fc9404ccb8b32001c121825f0fd636fa2dfc16102ca16fa2ecc7eb24660f4209ac0f3026a332c6c58599000e05840b2804f00ee1d0c8f1866d007e176422687eb04860312687c44d02c2059413d80c501ba097c0e84ccb800e0094015866d0bb1210e29e81610a6614ac29c8165199237122ecc16102ca33246eb427b82c205946648d3e826b04d40798599000e05840b28e071c3a177413d85d90b7f0094665427b9c0e067c033827b1086490a13dc16302ca0094011413581e61664003816102ca04d402685df04f6381c70e88171a8a16fc4219243199700ac6df8cc9889a097c062484381ba50d22dfc04d001e00949b6427b826a013407980950b3219b466485bf001e009401e80771bae09ec9ad45bf8cda332402680950b32001c0b081650b7e111c06280dd04be35646eb802b04f601da2dfc66d1c7a166429e85330a5614e472c883701b647a209ad1bd1bc503ce02580f300ce04d42df92931bc516fe2cc804b01e6019c09a8007284e16fc66580651086177c02580470b3201dc3a086612586343c13a8e070caa490a687c04b00ca05446d74ccb8096011c70a8d251be63a0c01392488b7f012c007941b0b7e50cc71a45bf87e616fa09ac0f301c6001c30a804b01e6019403394270b32344ca2c8ccb1c6a37cc6d387f9026a3a2a665d42701e6344c0258065008e003c2cc8ccb0f024a643dc8077004e00a468e8d0f1a164ad42ee82771a41332e2cc942701e6344ca2c80070c2a012c0328067026a332c6f38d9b251a3912665c04b01e6019403380470b32332c01380770e8248c468b86771bd6367c3fc8e609a2f365c3fb8e249a27512c72883f31c59332e6928d0f1a2e34cc1f987f89087009c4214137a4fa487a079d42701e604dc71a8d491c0e166468e80070b7e4e2c3a086612536379c6848d8a8b7f0fe47498e2c826f509c02580470b3204dc1f985dd0b7e01ac421802700ee490c3a092992462202c6898d45199619b46ac4ccb80d634ec6a2864d0cee332a689c04b00d6001c22a845d199636bc684c61519fb17e432c4ccb8bba011c0e4800700361fdc13b8e0119fa332c8e78e7299fb072470085dd0b32001c72c8e610c2a4a7c7918e5c9997003ca1580069087054468745bf8bba0fcc0258047001e1664003834d06860a542df80271a32342468b8803102e20dc3c08d2d1a3e1ee430a942b07a604d469084bf1a6516fe039804b00e217741f980470b3201dc3a0866124620f4c25d85bf10863502445cd5d0bea4b722dfc3f30bba012c023859900ee1d0491883d3097619841a1834d052a01cc038800f244e16fc6f188439086487a2dfc5dd0b320fcc9218455000e4a6ca488deb0c2a19747009241285637ba09bc04b008e003c2cc80071c2a34946a98027286601dc3a08661026e369c0358df30bd6200209bce151aa63494025942700e604ac0388007001e50cca448e830bf2473c00340f3a84e012c0238599000e0d341a1947b283601dc3a1874123c648c42df83a719960a540f0829b00d6075c4458e151b9a34946a98da7032a03cc042872d0b1e04dc1e9488b874e012c023859928f601dc3a09231249e17741e98cfd1a7e344c6c78085026e04e4445872699fb012c023859900ee1d0491885dd07a60e9c3a1819519fa351468c8d97010a04dc3964cfd8b32001c74c86771d46347a2dfce351c0e16fc3f58dc29997012c66580730452077c023859928f6001ca13941b00ee1d04918942f2876514c2ec8e9919f950ee96e8006a85f012c039822903be01ac023859928f6001ca13941b00ee1d04918801b1c2a37346928d531b4e03cca4487f70b823a0c74584c7898e3a1aa0dd24f0096003ca17941b07e650cea1d83ed1ca1506e71a83f91c5a3a8c6c54ccba8f6493ca13804b001e01cc2cc800701da50cc2ec941b287616fc6a48ccb147d50ee1f983f1285639a2a0dc599284e51eca1985d90a7a14cc03980ed249e012c02381610a5614e403b8741246250eca0d945d28a63712a0dc9a9147e296c241847f06ca298ca0d8a5ca8bb012c023947b00ee1d0c8f185d90caa0a8c3f58e82a8a734fc9138dd6a877292c1518a5e8bb350bc7038d451c2a38742ec845d248550ce03980ed249e3a8c0035427809601cc03480ed0096003c003942387fa41a298dc5e5254e073c1408d44a52737cc8dec66d1bf53a761fe8e6c9d2f01a40764e9387ce39b273fd1bd0e0d39b622191e49cab185471cc5f70cb938666f582731a9916662cc80069bef086c10a8e148b3307cc6fb8d570b32101c70c821502a2365a70cc59903e637dc6ab84070096) (ReplayFast.packedGroup 6 0x6c495493708e87010c93d93b68bb3113c02285490bb11c4632087108bb317541e1458f807a097c0e344498876112429f45818b96224a230c56708c2060a29ec3290f41131e0218f5c88170184110880e880f017c8f9440584ee4ac498441d780c217f499a413582c6059409a40a1801e0f82024c6a50e1d00962218642800f019406b4003800e000c0508407098e00949798ce4804b0284001840b19d20124667802519da33842038599000e058c299853902ca0f1c22a83e9106e33740cf803f004601ac66a84e909822ad40ed81d7080a4cb2263c0a10006102c6748ce10cee33c2205c0a1098d1016137827904e633e496d8cdc8093000c02480a1814209c602e8cf481430d0c1a68007004a0b4c030829500f2018c2cc80a11c62383c6a88def198e09cc95b8e4c81430284169806100f2017c03180eb0a6614e401284e906860d3414a83e70b32001c6e384051c5a09c46cf84c114c110160238599000e0fa41fa8d491a3a379c71a80852556209471e40a1804a1664169834d0a660d0c29c806300f6018402f8079052a13a452d8f5f1b2e364c1398d3a804b0284012806305a504de05e86428143000c01280a1081633c4670840528e100960018137080e03a409b8003004a51c4670413785a603ac01281370b32163c29e86771c5914f62cc8137004a03ac2c7834300c20d3402e82950a6614f402f80070a5614e42c08d4d1a8234ec1f590750ff2222c8f445818b3204dc01280eb0b1e0d0c030834d00ba0a5402f80470b020e9c2cc800707d637ac6cf85cd2472371c0cb929b0962347c3bd931d1ae9163e1a18061069a017414a8e071c1635141f5858180f25092012c025000633c407580251c6a000c6788e150b320d341a18e5105a6018402e858126c60a54838845500f2297a09bcd29026d1606030805d1be620dc6a940f380b603ca20fc05b102d04de1f38025000616642038ce119ca131c6748137083e3372263c00301d2101a20fc83701b6333a138ce191c1504de6788ce50bba067c1f38599000e058c0b0816519d2173401f844d00460f14062804700ce12c4121825f199e334466c845500621762024c0db080d00960018025083e4e62012c0070b86000c01285f30c2208849cc4025800e4aac012403381ca0892012c0070b86000c2cc834d0a660d0c1a48539052e00cc02480a100ba017ca218079259e17bc18484f10049028600180071b8e101a024c0071b8e012a019c34d06860a5c1a4853919c2381c70e8de30b1e01240258b27006635141c592f708ba0a0430888d725b10126703805b1c3a017402f8d452636365c22e9338804b299c530943114b1000e00382710006012401280a10d3e518a050c007000601241f3802500e604dc6e392c7009603b403280a107da20ba09bc137004901260398049009601a43a280ec84f705446d1413786760d0c37483a502c2477a024c00307ce371c0034003800e0094138869f0006160409b80491c5904de09b802525e6001a09bc003009604dc716806d02a2367a09bc04b00e63a5c00185810093009400392ab0cde38f2001c0250092009c01480031a164b1ca144003800e009413880490d3e00ac00185810b3204dc0e880db04f620dc22a92bb1b76375c2f991ce826f001c138816102ca3322024c271004a001c34f8743026e013c1e3858104e200942cc800700921dc406d80770e8248c426392d1269e489c72c44c7809e166403b800702c205942638243089a03123b8c21f1aad012606d858f078e490c968934f009237aa3a1c0252556001a2dfc0db24960a522c7c5e30bd637ea09bc04f0b3201dc3a0866100960094039800725561d14076806700ca51149b492310cc2013c6fd8daf0bd604da2c0c02528a21d14705800704e21604703858f004a166470785bf1a324d9c9558e1c8b7f001c13885811c0e163c02780250b3205840b285bf089a0314121825f1b7e01dc92087431c4a478c91685c10db238823a2c00704e2009434fc41320d1163e1f383ed28dd160613880070b02163c70783f72846382a2c7c58107ce163c0368d9704e200942f8816302c2052c6b781210a160f722c0c58f00d2351413894651bc601340128599000e1604707840b258a38749b7931b1a321e042df87448b03163c03685808b1f009400392f3009516060a98d96898f1d0c3a091e324620f442c785e3245a375a223c0db009509c6007803f009503ce2f58270809301340e480770e82198491892a7288a498471e4025800e03cc01283e71b8d009607980250092385209ac19d007a008a024c599000e058c0b081650b9a00fc2268dc7078a0314121825f1b9a00ac0248df3033e51940118e35008e019c03580771aa6369c3a1874123c648c491692270fee17047418e8b1c02131a024c02b00e6013403b87430e82478c330922d0b1e170440081cf1d0e354c13784af01ba5104210402581e601cc003816102ca04d40248447004a00ac22680c50d3e097c4064447809204d407980070b021dc4223803f28c91dc607981350092001c34f8e590cda382a34fc5cd270d16060038599001e011c03780692846382c2c08dea888f1a7c6f5804d088d1a7e1a683431caa037414a44478bbe111a2c0cd4d0b02200a223c599000e0d341a18e5526da0a52024c0f3007e03cc024844d000d012609a9465088e))))) (q (q (q (ReplayFast.packedGroup 6 0x3562730d3dd1cc25072a5bc1d523391cc602d8731056952d6307822ca9670e6c0ea94b30ed6212c67293e70d6e19349fa54b3872a15a4a2b8185018e04aca57d4af101952c6348938aa95f0d1c667548b86d2522a14ec037053952b618481c905051e8e3d1883f0e05527e13185cf293d52ae0f08294a9530bec14a54a785820d4aa52c2352332528e132803d294317240e2469b8d36472aa4fc037038952768ba916d20f20d1c8de4289846a2104422876523790a16144832d0509526e2e48266a933199c38354978d221bb26f9c5f31be552561b0811102dd21061b4875922f221028dec3952379375e1c68dd6908334ec4208706a9270e3c9c854918eb205baa47c0452649522e3ac917902de0b44831548987320e92a3fd06328f720f439d8d50a8f315a40c25471807a00ec16f546f87124e42a36c359049d51ae2dd81aea8d3003c090546786ee4eb4389546385c601041705461a2de4982a2fc569072a0612a2ec3770d62152c3895457872a515a4e5c12b139549069208bfb06362a52a2cc2051ddd514e1eb8420815f08ec05792fca8a31154864544b8c9a031c14c41bd8b96191208cc119037a0b92a22c1a1033e0a5aa21c1e1279e019414c5441902a19ea941d2830e0550ee9f383950ad245c2a1ac2df2806070a93ed27d24c150ce2e78644a8630aec354869d1b851b1637e86c4a6b716a432242f5a2da4d6c37b838d22ea45b4a2b82f5018e1e6c118829aa85f50940358294a853194459954278a924e2a17ac38f0ad2339417a81849bdf1bec6f7542585360a542fc81eea3df15248f74e838aa20dd47415421892a14faa0dc359073d50360ce81a305c10476355854d023941e62b4839522ea45b483c540385be174c17153c580da05129b8c23326e14eee1708353034a08c412748438ac613dc421411d823a4e2a9d6c2e10b9e38529d5ce6104a54e7e2e791aca7370e241cf539980ca04fa9c5c50b22f54de69c88b32a3a304048e85185a30a0e7a9b8c6550f1d4dbe39d884aa6db084484253619da608447735033a06641249cf8ef6a0674d84103821320654da61ad9367821605ba979c1a525e54d8e02e80610529491e92383a4a6c33b540fd8edea6bf0f149cb803f04c5476e35b812b23b54d6e32693e6a69f17cc117528989261b1c34e8e18908712244214df7872a15a494493e699c337dc678821719c14aee1ca92baa68b0aec18353399dfe3ef40a59006a63b45d4930515786d2455a739ce731a754c6e98c821719e54c66671821b1c2d4c5e02f813ea62337941018ce2a5ef0d1c1314dcd8a9a3732979c10105bd4bb63b5884b19c904e62b18395199604e494452db8caa32ca968c2d506a54b3681192c582a23c5a961c05f02894aee11a82952352031c326927d28ad4ade030918aa56b0a6c14a85f9255301840f7529b87ce1812949c22f044e0184934527da2de4f9a936c5611ab1376e2a68ddaa4c315a4910524f88621c1a90ac2bb1ebe206c37d9214a48b15249d5524186420c645425233857a03d416f522586ba1c1290ac2bb10360e6c37e8dc2a41706c413352058aca4c428efc12b060d476e9448ce4a0f3339483c8184a3a306941724e078346381a8ded3e723a2515a8abc707234234ea838c621268541a629193baa05b0cfc16f4f638dfa08e41a94f5f86e606ec7aec6a905c13d0e3168233049d38060618e009c8b39140b74ea38f520e7a74cc09523fd3a5e158879a9d2745e43834e8b82c60af48c34e8786d239cc0b74e8382320302739d1a120c539863c4875c9cbb01ac0f64e59822604640114e558ace4882722d193073d38f68bb839e9c6b0dcc1a382d504c538961a38339069a37ea710c34706720b8270ec1311855386615f868e9c2b0b8417180410385382e3168b2a9c0f0af4011478fa32a0e443c74e018aa205f26fdd19b1ec60d4a6f9c06703dd37be15f83529bd70d4c8cd82390b65379e0dd82669bc700fc1e24ddb823a05f230fc2390c3d375e09c8563030937361b9811d018605f26e4c62b0e0d370e2d98dab03c60c226d7c2bb1a9936ae36486cd0b65365e0d8822e9b1708d41324d7d8aa250326bac369263135be37b920a880b17ac20241d7843a075a6aec3f1248133e63558cf89ab30e4c9e24d538ac650826a8c36125d935361b993709a9300c49bc4d4580b24d123bec0530ef9122e1d5848a9a830844912472f83361cba15cc19b057134fe1b2941c99cb15a46724ccb871e332a400c377100134ee1b48170856b016c15a4d338bee4e6a696c043240934a6100929a8fef01643fb458f8b9e163a263c5d1098d349602293169a47154ca014d2184463d0a68fc41b2599347602291da9a2f0e548ba916d1a2d34669e4920922c1345e2b48ce5030a1adc09584ea9a2711dc2bb4d0f8ab611c49d64d0b823605f267cc2bb24d933d62b48833107e45d48b6873d030e4f9c13c91f699cb0e5438b4cdd86d21d648bc816f26c2418a66cc10b19a30da40b74ccf83aa49e2665c56122ad33262ad8574964f1aac25c48d78aae15d2445cd231a4214fa421d215030920de1a0833504c920be2b18131030920962ae86f70aee482c3f7864d22ea499c0638186902f15d49048716901b0e6c8164803884a1482400c6a70e191e861a38337036209923bbc297053602249af477186e64aa4170474586e6) (ReplayFast.packedGroup 6 0x39ee1f3905b059e170479c95b500720f0c24d8e7a9e7306ac78d82491e72371c8874e7b8ede1dd4330881d0d2e16549848fa9201d39961f395b500720f0c2558e49089219d48874e499cca39241f48e7a8f331b74370856d07ce417ca06930f02aa4b123cbc7990f2e497433095a2a81b406c81183f7261e3b42682c56d07ce171c36c85ef0dc21b7419e86fb0dfa39f47558e670b660fdc1f4819d033e50346838e4b1bc23814073905f059e1b3c6dc82ef11cd15b607586dd0dc2171c1f395b300860f0c1e084ab096a10e4adb8f171a0e34140aa853f0ada3b42adbc15d02a239f473d90230a7e15b62be84e30ad956d6ada95b7220a0fb489155b787e20fdc87e55b59e2e3c3c1f48f06ab6756cc78b815b1d8556ce0ae81571fa13f7e16682cf1fbd56c60aa8ed0a8e7171c2f79472ab5f109c22755ada61e4322ad5c1f7211956a60aa901aab4b009cad255a7809a56960ff8076a4a717ac92955a38d2e165498455a18cea437aacfc26f05695676a488844ab3745e4a1c559986ba391227ac4f511ad1d7e1c485610ebe4e6aacbc063010556563ac8cd0aa43156ca9093ccab2715742bb920919c956462b59364ab1f14b42c64eddab1e3b740fb8ee8ab1f083c101903cab1b01840f6558ba0f607dc85a5469803251a2923c36d248d562605e8266ab0f18bc529558586d655341d25583825e0e34a9247218e421c3a8bdc5410a0e45ea993c5cd0c861bf499352d399a24b4c0c255819aa24b4c417557f855a506aabec55b06ba15dc3f787f122da45e49e687050d6e1a44377557b86ba0ab431693af28354fae38f93eaaaf31a9caa754f78e3e53daa80c5f107b9534690485788d5b18ec3568712a4c71bdc11992631ab120e69e58695107151161c98816a40b0deca804d338726481267cc37519f10b1616294d0869b01b4699433b869a000c310833b04d120961ca88248eef51143bb53b586ba4ed297dc12b25f555de0329276a5b3182496c551d8a0613fc61d54cf82c6533a67ac38519e94e862ad93a10ae9546e1708f71a6fe0b7a7b4d51b1ed23e2c13a8f70aa375474a8d9082aaeb0d9c382557386ca05c2ab8c217042a082476d556f866a0c2aab6c017001e0312ab5d2d322bd55a63ac8cd8aacf17441e25565895e0b8aab1d1a10fd155861c3882eaabf01ac93b555d8eb234ec04a837304d20d1c66e516b99ba34ec1a3916aaab71fc42bb5559a38615daaabc5ff0b6555562818b229bc711346f15553a0c2139a109c21303f2426a293c5350a4e12e2aa8c36502dd553e1bb8712aa43548442553a1a7421fbaaa6c33f066a0b8207cc0f90241551e0ce9546aa97154c38955498a2a108298dc3891add4c6698d93189bb70dd46ed41178922045aa9cc49102914d4e15f9352a637085498d5085aa724212aa3c1a104c94e6e1ae939aaa8b188400155439de6080c84045c58b8a172417047958b8e0f0a17cc79505f1550627f8a34aa7f13fc27d8c5aa30b0e248c2553d89fe13ec65b553b872e0e6482e46af86ee1abc38948178ab6205aa9cc217042a07f4773553786ea381c17182e1033a3962a9ac3912a4954b60ce952c816f02dc0114117857a045a12ac55d04aa060aa99c387073d54c61b982e2aa5f0b941718373038537ae1b98deaaa5b067c112552b8eb234faa94d0f322320fcc78455278b9a0ef26f1c5cd1bc527561ad835906ba27528e1d1c3030954962ae825503094d86a92821b040a4d82a92d52503ee083c9b05525a076080c76d4ee5aa4a549c0fd82131dc9549e76c8207207154968358f1103f2428a842d525210a086c76f55258406081477b552380ca019c9a255218f8615daa8fc55d0aed547613c8273214d546e14090daa30b0d748c292249e673ccc1269046aa3315741c395178aee470c0c354098aba0e1ca0455159dea055c7da51bda2da45d411a839b2379464e69f9193283552e62a594b89cc3027c3178e60aa270e444175441a8822122a88c3690eb245e469d8707012a5362a87cd59233e3722a86d47b0f5d542e15994ea9c3b04bc70e55098b8646b2a83c1d504da2032a82c5cf038d472603591c8aa0719c486a55018c7a1a8c3864fb9859e0b347dc4e0186f23802685c54d06f202fc68554ff80d6471aa7ec17d05ba098aa4ec1fb1e151e8e1cd949c848b0d7c12282cf05921e8aa7dc6cf028153e61b88397298553de1b88048a9eb0a0484654f38082098aa78c197259607326e7c31d1b9d53be1ae87068d1b17ec3465401821a5002a76c38d072a30caa75c23306be1d4aa74c2210de1539e8bc8dc8a97f031ca5f51db873607541ca8569199e476c18454e58c5a0d9c74954e38d9e142c3764e0b9c1632843178b449c1718ac705471186f61c4234cc37b0d321c3aa70c37b06a5537ea458764a9bb024421654dba5a63542a6cc62104cd0a261cc836d0511535e1618308a9ab07541cd92baa9a707541cd91a8a9a3125c34754cf8df60b141a954cda2ea45b48de54cb8d4a4152a58c16f20c60404a5854c986c63722a63d49523424f2aa62c19d033e089aa56c1c9262501262a5804886630cc415894aca5b7530496d8ba0a9871c7c1d254c18ca619445c64731874e1cc21c1c383071230ca14ec227053a08b2a5fc12b0d6e19348ce54bd8c9a0a7aa5dc5f10b6552e6352870aa83b183411653dda2da)) (q (ReplayFast.packedGroup 6 0x4dc46aa405784460f8c27280571c6d13961f1822303e63c8c330821d1bea385c918805b0bd60ad490f9253254e1df413782eb24ba12ec9568e8480af0f8c11181f31e46198410e8df51c2e015c6d486fb0ba6355413980530efa072c92c85d705d6139474645d3844608741f18e1703e63c8c3308df50dfa14ec1a885310a5206749b88e850bca09d40e685d305e21a3474645d39d0a385c2e7841f8cd23a0202bc6fd00ae4c2417792a70bae072c9eb8e8487c73c8c9188661043a07cc1a2834b083e1d2c18383e30bbe34a42e993090df614c429b8d3d00ba451c6db92c51b3a13a402d86d5254e17d46d851479b4a14c429b86b705e24be427581cd1b3a09d47a48db08ba734a42ef85d31a7a451c6db82f1243e07346ce8275081a3b5c6d85147861e367402d82b524a64a9c13784bb255a36c22e9c5df26110f8e10e834b068a1d2c18381f31e46107c91886fb1b2a0f8c9be8de900b21fdc1e983d11c0612ec36a85f5214237f46a1845301c237b21f1c74b043a36541a58345060e07cc791841f25ce0d3c1f185fb0bee380c14b8dfd05e6451c2068b5704f256b21f1d5a300c61bf437d819d0b66174c6ff91e91c060bcc34286c30976130c1f1840d1be1568e2ed8e0323d30c3c8a3c1551be11d2e3a585d728191d2e0f9821d1e46107c33086fb0e96451c694933105d649748f485fb09cb139436a51e9a46207cc33092a726620bac694853b0df614c429485372b461b542fa80df23d1568e25d83d301be352a92ec1f31e46198492c80df1abd451e3a581f3043a3c8c20f9231068a0d2cad18de907a612ec92e95b50612451aadac6fd069e0d142fa80970cc5497685095aca28f08742038d6d1bd207cc791841f228e202492e92311c064afc6f8808109a64a7424d8dff0b721a141688696ab4708741a2834b258a0c24ad18d6d08063e4426b815b1be1568e02f91c48e971d2cad1808120bd568e0f9821d1e46107c33095b501be568aadac21d1bd20154ad6c0df1a851d2e0f9821d1e46107c330874b01be568c6f480551a85568e694805b1a9552a66f6805b1c5d1d2e06f874aa6e3020476b474b8e9607cc10e8f23083e19849b88d2905e2357a3a5c34b068a087418481f31e46107c33086fd069e1d2c14a95a3295234a413a8e391ab552a637e8d4304f238e46fe474b86960d1410e8309069e52a4ad1874b052d568e0408b56a9530d2c1a2821d0612568c0408ed7181a52a46fe55a3810207cc10e8f23083e09d41a583450612031c1e38c0d1806159469988490e7219dc233441f8cc20d141a58de50bbe107c1848e2705e2496490f81cd00a638246a384030e96303470f94a98cae300a20fc6612462107c70492c58bf6503220fc2b5243e494c13782eb09764ab470f841f01be351a791c21d044607cc0ce8807258a385c6f294a91c4e177c7918e230dfa4abc94f8e1b0bea331cad0ce1f0cd63832a54c5df1e46388c9578e1b281a4a746638e131c1a4be43358e090bee387a962c807043a088c0f983450696451c6fa92c51c6e016ca5486b70ff249641848da90f021ee492984bb0285545e0758e52a953088c10e81f3100e451c9628e371d1a52a42fa940ca95337d4742841f20ea35540708e52a8e71b7c747540d8dfa1bec0ce85d50b654b16111821d25894f5e1378662a58b37d437e834f0a761bec1a88531068a14a41a5819d0baa100c34685b31d1a0c242fb82f1052e3a1413a8b56a28f00dc37e86fb033a451c2ea85b30bee19cc33686771d22508c72d5147a58a451a9bec5dd0bbe37a2962c0370dfa1bec0ce85d50b66175c2fa92c526e319cc6fc8cc70cee37b2962d2c50ce619dc9b892f91c76331c71753718146331c73152c58ce63c8c9628677222d4b1620c929d07823a5422186771cbd4b0e3368e3ea28f19b43398e91198e44d633b8e5aa22f39c46638e4ea14348c43308d291bfa489c6f4509789a611f49cb472186e21c82796c2491e59416e2e8917a9f8711dc3158e7e8bcf12fc2f386c29e83016426483d49e7b0d1ca544287870a0a9c1cf8327050d3ce63298d6e9cf70e1c2ae921a9ccb033c9b84e4986ce18b473f4d058aba545a3ccc55d1cfd1e5e2e385ef0c2116561bb854527ad13d60858cd1236613d2202c1f7080915b602f92e2864751cc37086dd0ada0c8c3cb859521551e5e3cb83e90f3256d411090968f334c3c1fb937d1ddd1e5e850859584424df4ada43239a0a15b4a3981f307ce171c36c85ef0dc21b743cc95b50072088c68f83c31c920c8c891913503a243f486a85c10b2a12ac0aa901b0f2e138c93d8449084e44bc32c866922651e5e20382eb243e1dec8f18f1b01ca3cf22cad12302b63f32191c6dd0dc215b43cc8e492b6a347c2e383e700720f0c2a49473044634140f986d90b2a451c882906f21be0b3c2e087970ede198490f87ed05d6408c19184b92716124496143238646101a3cbc1ab1e3609247a08dc722810c8e36e86e10db2451c111906f0b820b3c86f849b03e63994271856b20461fb417787970ef60c8c8f1839d1e36064c0b98f409ccb12ac68f84492b4245022cac6e10ada1b743cc95b51a3e171c1f380390786152424d9473044634140f986d907d2445cad6905b059e170479c876f0eea198440e86970b2a4c248078e7b09c639949c54e7b87d2445c73d815b1f85) (q (ReplayFast.packedGroup 6 0x65c39844e587ea0fa471b44af9c6639ac1f59116840f0f9c103874b083f00a46884207840e08666868029083e3492103c3e707f20fec2db84af0432081c0ce85d50fee3792257c3c700521bf429d83510a6214a40ce85d5291e503426987f70d1a0b1c2fb849b09ca207c72d8e751d4a12bc75086850d2e2064330928d22d236c240fc5d50cca19b440f44e589ca19946fe45b7878e0f9c014948f09a61aac2db474ba81a17dc67d83e71a1a33cc3358ceb005234942ea834f067a3a743a544d599f6337c1a78345052e338c10084d49a6b00a49a54d1180c64d2a686c19d0b92361a26ac27514b1015e37d85fb09a900a602b80291b6e06742ea940d0fee07740ef81511b3a055c8e28d7299fb19dc70447f78dfa1becaab4057805236dc10f80570dfa1bec0ce8cf319c6339c2ff85b30b9e19cc67b402980ae00a46db821f19e6338c37e866d19fa33ea3a3c4d924550f8e19e834b08220f8a199c33309a50f8e1f184d2866712c4ab240299b6e087c19e834b00520ccc1f383f107da134c7358e5307c712bc25882e31e810cce6db821f0052385c02783c70dfa1bec2ea924b1d0a1fdc3dd874707c6009c6938e39066639023fbc0291b6e087ca0685fd1d1a1bf437d85d524963a140ee81d90bae34dc91387f70976355474d8da887c736dc10f83e2805336dc0f986fd0df617741f985d5249600a4012c6fd0df24abc0a2881f0cda396c0128e90903f1bf437c8e1b004a38320a2c6770cd6387a014cdb7281a17f40ef81dd03b21bf437d85d5249607cc1f985dd100e48c469b84bb10164a640a2815d005105161f985dd009e201c91883d11a6e12ec229845502a2356c74d8db08053013c03b80270052344409581451a1a03d440f83331aed34468f98d350fee34428f9d1f30fee39e41998e62a3e736941998da09a1b34348f98d10a4571bec2fe83050da947a637e86f90cee19cc675802519ed46e667583f519dd3d0668e8045069e0cf47a045b78b6e16e474a8e5f1d3a390a791cd4710164a640268077004e036c68d40dd9ab6037469745e59bea013470b8e85254e1e0494c95a51a4e00f43dc85e5033a175419993871cd638dc8dc845d04ee35546d48f2300ca009c0148d2724d635fa8a5d3310d7a494a8a3c6fd069e0d142fb8ed724553d06199942b04d13c8e6fa804d1c2e4924742441fa81a385c2fb8e851e46349c12f841e9e4750342fb8e851c2e0d3c19e809504d23a74720c66f1ca536de02b8db704590f8e71b81f300ee0f9c1f8815709a60f8c7354e3982ba39aa701c56927c937e67d292529b6f1824a064d878dfa1beca5d4bad82ba39da40fc15d02ae35ea3f6c15d1be11a4eab284d289cb37b46f48e9d1bf1135626a86d487c712c46bf43d59cd60fcc67740ff8d7a380c1778db680af087402b83e707aa139407f914b07c60d2c1a283070df614c429b84e90daa17d434992c31c111a4e1f78f2287c750341a58345060e1b7c3658e2b0df61b5436f85f507c503fe27283d500ae0f9c10e822303e603fc3f685310a6e13c4269929d093612c43498db7029a3622349c33d06960b8c1a2830726fa1a4c6ca8de91ada37fc17984c905a22eb2349c2f10d2636cc6b28d9d0b720b44342881f243d1a4e7a2877f0fca1a4c264814d1ae51a4e17886f9029a30b45d686c30d26361a3f6c3e70fda134c6ce814d1ae612dc37740ff89ca015c1f385310a6e39042728063006e0d3c29d834b0a6e067407280df0126008c07f8d2d8baa34b2272c05707ce139471c84d789ae3e4271cc4e507aa50342fb8e391e47384c3368e749c731394a0685f700ae0f541fa80eb1a7b38342efc66d1cb513961ea8057043a07cc69e83e70bbe134c26c84b109c9177e1a2834b0bbe0c242038d3d09cb4df41f38037069e0cf41a585d509a60f0494e849b05c6071c05e8269198e38e41f58e6309ca52a46f68d771cbe0bc4342933105a2207a71cce090cee38ba69ec7ed1c660fd40758e2e8bbf177ca0683e7006e0d3c19e85290a6e16843f68e3307ea1b34717840709a6331c7ac84b904d21aac0e347ed87de0fac0758e4e8bbf177c36f8e4a8bbf0fac36f85de8e973d6413445df81d6399a272c5b70b72397c6638e9487c719b475343d580ae087411181f31bea385c1f18e3700b617ac27285df05d60bc4746940d0b4217d474292a70f021ee41ea840728e60f9c1a7833d0a5214dc73583e91ca6134c6638f59097209a43558d1c87ab12ec1ea84532a2d177e1a2834b0bbe0c24366940c8bbf38dc70b8df5069e0d140758e5301be0a546aa827308aa2d62272c223043a37d41f18e370bd6385c02b81f3069e0d1437c834b060e36a43f682ef0f021ee406f82951aaa09cc5b08b63072a139474785df16be1d2c27993a1102e11747a0474b9cd60fa4abe45df8b1616247298d451cd51396111821d1bea36a41778345069e07cc1f18e3706960c1c3f680df052a385c6aa82730f021ee42f5805b067a2d541d28b5516c61c8c5af81311a320f521f1c2231c2e08746fa805707ce0f8c272827504e63a1476b8d5489cb037c6fa8da905de0d2c1a28307069e0a542e980eb09c9174e37e8e3887c7088c10e8df500ae0f9c37e834f068a0d2c82f8e8d06120bc41f180df052a03ac71c84e59ca63554742845716b10f8e1118e17043a37d413a82731d0a) (ReplayFast.packedGroup 6 0xd746e44e7b86ba39ea94ad4e70f511f561bc87d4a51b0e740c9526b8f821fd292fc4fb0262549292ec2a928354926a9587f0a47b1d649b34207840e0742917c57323663542914c4fb2b0547b61b583a4a3d30db41d2502da05a0e92896c46d084a44b28e6c6a70e3e348a3eac0b92331128ea4a87d50945468615082330f1f033c3c7519f88da4f628b4c0bb1bb5451ea1c919f27cd35d611982a31ae9445e2a880bb02f9428e1be817ca1430dac9df50758d4e0ddc171505785763c8e1cb83069d4b06c41724e9da36615e20c1c0c703053a161c488169cc704ac8ae4e5f84460712432c53310ca163272dc56b09cd38fe35a86f29c6f08340fa90a28bcb179485f4dfd8ad613a26f4c399247936de1238f3e9b6315741c695589b431f0c6894d9daa9a47ea390c72119a1366615d8373278d35deab18d3e9abb45e4a1c86212ab9356e3f885789aaf06640cd87529a5b0a9c8fb4d118f4a50e2686c2bb19b9338e3488e8691a355a43f848278eb61f4c25047ed82b63342390d1a128711a4e34881011d0d1a2e04a91568bcb43742648ffe8bbf3cec0e88247219515ee30a8619053513be2d0948089ab0bc413a81cc883f043408489b6882f29c408589aa882b0d9c31687068827091c0178431035a48a4a264333a74a12e2103c211041243320a2c4430b960ef425984a90e124c9c2bd8484805315143904027808a0094a32941e804b1bec37e82070baa50340138145004a393c014849b1c1a0ccc72984132496177a209c41309de057467544139bda085c71792f90cda398c2fa8e5a866700940138e0d028a393ca0682071a1a17bc2f98e2f1cc6415c6f64029804a009c0a28e4f281a14c41a2834b0a6e00a47298d0d0bde17cc273830902aa056c6d0815d1aee101c6754029804a009c0a28e4f00520ccc16e815b1aed0cce0138025040e5034014948f058e05147278e5f0b7234f42fb85f90bea38bca5484d51cc5037636584e6804b00a46928025272e11141a7833d23d90096a0683330bfa17d44688413082a081c98c80250bca33ca012c8d1082a104c98c940d066617f42fa83fd0bae17541038417004a201c33080dd1bd238fca278e0881bb201c918820701ba387c6f292271e4503761038807009e202c94c8661028a428420f8dfd2b4a037220fd2a70fd9105e671866d19f50cce46884130052523c8fe81458052523c19e834b028a10441994145882e009c0a28e52882f00a4a47833d0696105c9638692828b009c20f8e5f0b72051220fc0271b610516013940d0052523c103833d06961a441718d2d1c5e38343368e5b0bf217d46f688271cc5009e014948f067a0d2c013868b028a4a7488b4145883e3444a0685f5028934be546831914fd3446345841f0c0200a48fe948e99fb085c6db468b883e175437e86fb0d16492c0a247f79c7e3a9425f8e748e97382471384bf1c251a2e20f81450baa009c91c841f0d1619dc709468b8baa009c277940d0bea107c10386771c1237949248e2689ab1a1495f925f0d2d107e013868b0836385c20c8e6b083e38dca0685d5040e1bf437d84d51bea492c3378e848e8347f49cb468b804e107ca068029291e011410384d30d1611a4688856d01060174030874b1c82356c6ca8d9903fa2a7226ac1fd25f241d474685f51d09107e201841e84330c2468182f109a901de0b38192804f009ca06807704321a2e71b8e090bda1fda03bc02719fa50342fb8144804f01dca0680270dfa1bec2ea924b0be64c640a2916900523a047428d57239a349a03bc6fd0df61754013924b281a17cc0a28cf2804f50342ea802719c647a43378cf30bda33ea013d169281a081c01480770cee19bc3a08e851d2237f491785ef1aae34bc75280270d1635742388e75082e36742694741a81a175c10380290bda3a046fa8d571a4e009c94a8e9c80ef013c8b4940d0052081c70d8de51aae346c013925d1c2e05148a380770e821984acf865ea4bb17b470f9311239934be68d90751a5d47ce8f98d249ab711542298d5aa493081497c522f9c3e07fc6fe51f3817a47928b4d40d0ce219d43338e170bda387a8a3c0732631445e25882e29c8f3a0433b8e1a8ba709bc2e94d35868a0d2c2f785f31c8e34d46f44f418ce63822750c15d1cf93a760ff804d26d6569a74dd2a3228d390637e834f068a196432f85f90529198e2fc86629b6f08146f24db18dca399a6cec5150a262a8a69ac309040648ba413c05b104d207e10192e08b6f2a9c3298a5a87c719543298c7a840f0f9c8f283e709a634d41f18029008217240e185b7040e0f9c1a7833d258e207c6a3cd4719ce38bc1fb8e329a8f351c67583e919dd351e1f683f11c9d34d6014948f1a230cf41a586ab05c50f8e68885b7040e33cc71b83f107da0f541f18e529a23081c2db873107ce2346014834f067a34948f2881f817a4a92398d23f19d60fcc71745b781d616dc1038029281a0d141a7805d00c20a5402f865f0e6238bc70487f78cde38fa398c345069e0a5432f87310e9636646d0866f1b611d2e2988345069e0a5432f834b0a6e1d2c70b8d471bca387c2f7831109e223423a5c65f0e9637b43378dfc8e97197c3a58d4f0cde356a3a5c65f0a620d141a5853704e61d2c7428e5b0bde115418884f126591d2e139845d03fa297a398c3eb1a7916de1f38d34832f)))) (q (q (ReplayFast.packedGroup 6 0x3ac2e3853b069e0cf401282630dfa14a437c8645089e347a3a3c6092609104e0128ddf059a36220d4c057004a0cf41a58b8b105a089c67981a905be03946bf80251ba2385c104834f0a760cf429885290df214dc69382630fb6091c6a48af315ea270c3ba815b029a042c40e8e6b1b5216243a38af11d1a156c2ba87f122f2418c2e08fe6835333cc5c580251ba2385c10480251ba2037c07280eb1aaa349c7298413005e091c74081a90ee61d34a26842f216520b60128dd11c2e082419e834b19e6546c4164cf3804a374416782cd1d124dfc6bf4b8b804a374470b8209067a0d2c1178b8b05c23a24167882d9c2e00946e884d514820924123882c971733cc3728e38905b349c6e38e80903f19b43398cc71d21203e012820d040236f23bfc0251b811dee8dc83f907f6393a36dce171c1a0fac704468d841a07d46fa45db9aaa353c1f58d4a89cb136412484e51ce1174e2948537265513669568e568817009426c840b1ba9136612482471a551356012834f067a098c6e38ee6895b0394131440b84963452203caa714b645bc54e440599f619a467b41e7804a0d3c19e82650a6e14c42738e1f19f639d43fb81e707e22c7a15ac2b50caa19445ce42b5995e194c5c541e7804a37641248e90839b00e494b4057839a341c15a8e8f00ae079c725905f0815079e0128de10b76083c01583f3250205744048e7d23c6101a02bc0251bc20ad474785bb03ce015c0e68d07041e3ab42ed84052546392c1f9928102a2055c4038db91b1a48c407a93411a6d101615a8ead0dd63a3c0128de1039a341c702881f0ef6478c8c4937f1b190ad60e68d071d420ad43708eac856b079c02b80251bc20734683820f00561bf41a585370dce3aac9ba876f0cc2207c702819f0be64b640f741e783ce12b40f3819f0dfa1bec20281cd1a0e0ad420544078ba606ba15ac5dd004a37842dd81cd1a0e0fcc02b820f2502055c4038d8d246203d4a438d3683cf0bac0128de1039a341c107802b068a0d2c7028309060e417c2034057804a37840e68d07041e00ac1a2834b00ae0bac15a81e71c0a0c1c03684079c96487c3bd91e326ea05747558e7d0db2174ca358e8e83cf015c0128de1039a341c107802b0dfa1bec0ed806f03ce078472592570b8e3a3c1f985dd154e296c8b79242856b0d141a5830900d60c2a02bc1cd1a0e015c035840a80af006c37e853b06a214c429484071d5a0ad472580570d1a171c26a42b59c0a17ac2038ead004a37840e68d07041e00ac37d815d1cfa1b6c75593750ede198415a93091b72019426c8d610daa0a042fa8ea6880f381402380251bc20734683820f005649643bd878123c61ee49ba8eab0efe01b42038e4a8eff0734683840b82a236e2203cd0723c24ae473e41cd804a37841a78531068a0d2c29b8e2b0412073402e806100c6017c6b082951c0a392c6dc830704e60bbc9498ead09e213245ae41cd868a0d2c0e68407101e1dfc370840b0611203e0128de1059e1b9c755477f880e0734012833d06961b9c170880f0dc23ab437e834b0a6e088496c94751c09174e0128de1059e1b6c75544079d1e38ac20386771ccd12b69518e4a880f19cc6638e9e839b073470292a3033e1bf437d85310a6e12b420384e70bfa41842d9822109ab174437944079cfa392c20384ad004a3784715820924563ab425f94e9154112b673e81551b71101e0cf86fd0df60fbc202ce8f0be6171c2d941cd9cfa00946f08e2b041207346dc84071c9612b4202877b23c654fa203cdb905de0d141a581c9060e1bf437d84070bf6135419185c7121a16ca26ac1c9004a378471582090dfa089c379888d253d101e6dc81c91cfa00946f08e2b041214c429b8ead09d6130c416822725f5073671581cd0ef61dfc8f187e5080e417c75685e905e21bc40128de1105a12ec36185911e36039469c44079c5639f40e687810f721dec8f180251bc2082472584070ba63a9ca9f922709a954fe0128de107d20fbc7338e8f2702331c69c81ad1d3d4a4e0128a5916ae0c8c9494407839239f42988345069614dc18484e7080e056c6c645d3839256d20e6c0251bc208240e68e4b0bd61df426ac0df1ac107360128de10412417c75685e905e213540e685d31d4d548e085816ca95708d4406839b06a6333c00180650c4250f41325325873608d415d881b1d16059419d94710046548ca5552c9868e0ce416f441f808a34949a1932484a3069c12840b7815602da059c0b32591029e053811e882f107c20b5517aa2e2afc27d8abcaa2f13fc27b8ac298bb54fc62e54f58b9e224a947c013251d317662e84f718c5539e31789d2a97728ac8b98a3aa2df34cc8b791949fcb3f943f854a988ba3d1aa40c35d250951ce3289144a89f190c133542b872e4dcaa0fc55b1ab14f961c98f38a7b33de4a7a90f0a7af0e648d453d58172098a9e3c12f1b614e96080816ea70f0e54417536da092083c77b527fa4fe08240fb936ca4c70e4c931537d86e2530a9b8c36526cd4dae1048ef2a65b092470947358e6a1c1a956c02503a209247064ee7869e4ab2105c20b03ea083477352e18aa61a94092817ca58b0dac7ab4f3184923cc274ece9d1aa11cfe39f93e6a5870e1cabf52af817205f2956c02504c947a61cc91e8a54f0e549d052a586ee4f52730c3651cc14a760ab8f9aa533) (q (ReplayFast.packedGroup 6 0x6a40538cfd0062015c0e681a9014e33f455386f9154a00c42798057004a0cf41a2834b0ab615d43f787f122da45e40d686b7061229f46658aa10dca142c1708144835b06a40538cfd154e156c01884f30aea1fbc8b681ad069e0d14a228715297a296a0d6c1a9014e33f43008025035a08ac55386f9154a00c42798057069e0cf406d8263148e102c1b38621035e07362c48aa2835f156c39a41ad8352029c67e80310c02015c012833d0696017411392e305be29b437282d0814f06a43008025035e08bc98c81ad014e101a0d7c1a9035e03acad0866d226906be05381cc835b015c0188589004a0d2c19e803100ae1b9417086df035e029c0d492a30c021bf41a785310df214dc07280df04c603ac2ed81ad05a209ac20585cd0c8909ae56780cf15d5073637e8662835f029c02b81a900624a8c3008025263208bc398923f0b0a00941a5833d0dca0b8436f85310a6e06ac0d682d08357295c53c93e514e9029e05381ab04fe39020d6c4b123f2146407a84f0835700c402b8589014e06a49518601069e0d1414d80df2632038c39880ff954e2a8c68c8a9c814f06a43008025069e0d14117945b0df61bf40cf81d9234a16ca04bc039077d00c601881a9004a084410b8dc0808f462c18581e88063025c95181ab01fe025c0cf81a90c02009437e853b0df614c42948537006237142ee80a7035a06bc2fe85b3253e16d41689281100e48c413b83d31b22011c18291c4835f0094377937f02b635a20d6c097035600c429b853b004a14c42948dc5014e06a407f8601067a0d2c0d686b709ce2f2c7b886ee835b025c0d580310a6e14ec01285310a52371405381a90bba0e9c07f819f03921bf437d833d0df20d2c6ef85fd0b664a7c2da85cd05c24a041e68dd511d62f3c5e88bcb100e159427486cf025607c45d38d8b071e2b9c17c8627056e1ca2053c025097612fc2608ddf24563642018c1a9012e03fc0cf80250dfa1bec19e8531069614dc2dd80a70ba24dfc2d982df0bae17f430284e71012478c0d68a6d17a22f2c0d781dd00622e9c35e8d88835b06a42dd809701fe1bec37e819f014e17442d985d70c0a201c918880923c61be49bf85370a6217f427386910356104c0d692bf097e00045508c8519060f343f581d92aea2de4419916d1a6506b61668d72814f06a404b819f0c021bf437d80a70b9a16cc2fe86ee814f06a42dd8097035603fc30080a71c763a542ee9281059e202440391e324621bbc0d78277000236b41e984bb2455029e012834b067a0b840d485bb012e06ac07f81cd0e9a0b442ee92810086202440391e3246206b413b80a683cf03d495940a7833e0b3c6988db300d603d40538022839b00941a5833d05c203fc0e68ee715cd073607f86f90c5a2f3a0d5c0ff0352009429d85310a5214dc6e585bb0422073471992811012478c8c48d7b26fe39dc3ba9375035600bc4458dc7265a39c20e6d2a3012d051653693cb153d03fe0d4809701fe4a8c3008e3307aa12bc3398e1281ff0fec1f783f52546339c7178cc71e8238ea04bc1a90c02015c012834f06a20cf41a58cfd012e08ac07f877b03ce073426a8cdb19fe17449bf81451eb20b7c6698cf7199a09ac22244d5804a0d3c29d8351067a14c4294834b0a6e0fec6e58e770ba24dfc0a28f5905be35ec738826b11161116166824d1481079e66f83fb1be10736012834b067a1a441708601045633f41a281cd19b633bc16783ef0e8e339c82f830719ae0bbc53441cd804a0d2c19e869105c233f41fd83f31b9638cc015877526ea079c3b7905f0cc23d146d240ff835218040128097045633f419e834b01fe0b8453681cd059e2e2a0e6cbad19fd03fe0d48601004a025c1158cfd154e0d2c1a280570dae0c2453e838f0d2203fc18c8a8a81ff2a9c37c8aa50352015c19e8723154603fc20a8701148e188477340ff8ab620cc41e916d0f861c643358576812f06a43008057004a0d3c19e8345069633f411381cd09aa111407f8a470dae0b8453687db0546025c6b8444580720d141a581cd060e0094300822719fa14c429b84d90dae1114acb84e8888b00941a5833d05c200e426a8345060e18041138cfd0dfa1bec37c86d50b4217d41e0864509ca11142058a41103e1f6a272c53b0a524d4226cc6010dde14dc29884eb0072135430080250dfa0cf437c834b26fe06f416f85d3262a1fdc20584450db6136427288308fef290c52a8a4f14821af420940ff954e0d141a5830714fa14c429b84eb01fe2a820e6c0250c02089c0e64775859e39da3a6c2cf1c851d2e1798d9483cf0d2c1a283091be2079c73c47479a06009466d83450696337c18481e783ee504a0d4c1a900ae1d3437480570b8e079a202c0250809079e37d86fd0e8e079c2d68610880b082410a8cda83cf1bec37e874726aa1b7437c882d0dc614c429b8d870b66139c2f984d50eea079c3ed874b262229ca0f3c4d5069e0d142f982970a6e14c427386fb0dfa1d1c20281e71a8e4e04205821514aa28fc52786530fed079e2f9834f068a0a5c20286fb0dfa1d1c6b88d3507c6079a3a3d52d0e8d2e2e66d815d1b9520b6012833d0696207637182e08fb700946e082cf1c450b4601287db1bba0b446b447db859e48ea3bac5c30c89102e012840b1b82346c1268e1a8e9b1d340d447738be60884954474d81ca) (ReplayFast.packedGroup 6 0xd4c9b488e9072e20b616688e68e170cd41aa837111d20e1c385923d0ec91c2e2b1819f0346375c0c291df11cd0c3e00a8021280e047c18746e58e3a15142d885a70e164e9c24086468d3f1a949c5430f8e3a1514a5c86a50a261bcc25c869f2b1d0b36010801b027e0b32176c317063223a2166c021002a208408f8307033e06840d182cd05da0d4c1c08317063223a41cc88cb120e04bc2b492611f2a1dac178884b1f2e09d438d42ed9ada0bbc6b242cd829a2084183819f0342068c0ce82ed1b2a3f841a982cd070221640ad810b1fea0c3c47b42ed862e0bb4410830710b20c640ad810b11d223dc18781a1034636941a983a120450c3e285851311f2497c47f4307833e005400d802102c2208408f8307027e1b944168859025e364c6b182f102ae056c0858db519aa368c47b830f01d61b8428a8d9b1b3e369c1f588ec905b008400d8307027e067c0ce882d059a363c1778dba905b35ac1778d628dcb008400d8307027e00540b08821023e0d0c0ce885d11ce04246b38d63063a0b3c0aa890b1b0a35e437283a4860f0d0c0cf801b0042068c1834821802a00840d1819d05c20b7c35581208fd7058437c837d23351dee4b08965124e1d7c4ab47778c5a240a2dfc55d0ad2159c6594307860e14e6a7d830888cb240c18e8944888f0cd41834349873608d414d816106f20d4c16082c30c0a02b405f802285ab11b4232427b83aa47ea0dec16302ca008c2239416826b06f41cc836b074a08d413d85bf0a720d24299833b05be0b8c0ce81b1026a4c94371936305aa1b5c6708191017a036c074829500d613c43bb88090ef62ab42368ab68ef71dec235922915011dee9148a7e8eef2aac55a8ac308d620222dfc5bf017a06f41cc82350fd6459c2df8e8b007a1ddc326877b103620842388477181e49f464a4821846a06f42df839906d6466c745827b01ca036c07493c3052a01ac404481f8aba3f0a404c8091d96055c7cc4809829a054475e47eb8b7e0e6411a836b1bde09ec12f82e50b96036c3d0c29b11260a523bdc39906d60e9438f85bf073206f440d836b23363a2c11a83a50ef6459c01e87770c9a1e8439186dd0dd2062c05e80db27860a5416a806b09da1fac6628ca3196628ec3fbc62b084a11b468847eb9c3a37da3d0c2350ef6459c0dd85bf037a0e64745836b23361e8405e80e501d24f0c16a954926bd1e8611a877b22ce16fc0de8399230e1e848f9477b8b7e02f413d85bf04be0b942e583990c86036c2bd45bf837a206c1cc9187046a0dac8c88263037216fc70380d3284916fe1b58235073237bc2df80d50c0916fe933806727ad09ee11a81bd06d60e6413d8e3506760d4a13dc0bd04f50b56034806f052909ee1cc82350b7e459c1b581bd05aa0d4c09a93630362551c992803b1d161ddc0b983a501b603a414a812100d646d4299864d1b02479421093650dba1dec13d87eb1c1e085467647eb82aa1eb60ae8cd484f71eb413d8cec8f5b1eb40ae8d008f5b12fc0aa8df7158d1dee71881551b3516fe01d81bd07323a2c11a877706d6188430a80031bde17342df4775aae24db4108821b1da906f61b5834b004a0b8435581bc8e9b089c93f8884837b0e641b583a50322062c3a6834b004a0b8437e834f0df21b9437186d7037a3b9c09b8262837b0d2c01282df02020b8437e834f0df206f43ba840b28e24b0407280db02424dcc117801928491dd634886fd0df21dd43bd8e87168a13fc59d477b9c2639ac3398e708eeb214c4e789d328621dbe27f958313891d361a580251eb91d2e15d93250df60094773858105c11d1e2ae8503245d1cd637a87928e631d649b44729a2ee465238ac4fb11ad1b6e37b845108a61e4c42287148cc70d749d7839e81830df42a9811b0181181611a86048c4f08d48df8605852a4664a7a82628bb71d648bc94b08ba70404aca45b5a4d610ca2c2c5450ad61634a5c86a522f64d94021942289471d648bc8cd1231a1c120fcc111094501360988842805700ac0fc804d0f5a4cc22b9c25904ba0d4a29dc5410b1a14b429bd2df097114a62f78b1c89cb4dd4342876f25ce1b0a26cc2f305de422a26ad00505e23fc2257c5a9057616ac2d08dc2888b18b43d7883b107a1e2439d946d23a23342209c37b0d3248148db86370b65101e2f692ce87ab01a41ef43cd8c2a17dc2d943459a3a074217cc35d055e54ca15bc56b206d09fe2ae91c30ae509de2e8871284d7185c10cc08d085907361b5902c835b0f842d4842c835706ac7c58455220506ae22984571ef906a60318820828b00dc72f40a785e21d2a02bc0251bbe0b3c75440318062029c36f8056814f06ac0a281a9014e06b40e680df0e623b5c10c83f91a7908660128601044e0d2c1a28218839b37b41fc80df19bd06b607181ab828a06a40538cfd006213cc3008057004a0d3c1a2834b0dbe1b941848227052a06ac0d6802506960cf417081cd14d20c7453d41ad869e0d1414a802506960cf417084f31b7a37946ff8d43059e16245358a7914ae29d41c48279274106ae1a78345052a0094300822706960cf4170830919fa1c8c0d6826b1b7a37fc1678a7508f206aa135c02506960cf417081cd804a0bc47138ddf1d52357c167827314ad06b6012834b067a0b8437c8a69150e2a2454287db06c619cc0d74145814e06a43008025044e))) (q (ReplayFast.packedGroup 6 0x11e4237897e888b06740e890d121a60b3c418401f80ae067c00a81a10036068c0ce801f061a0c5448588a905da54dc170954d10ba0ddc14a891d119a08cc2224355a98a183ca968057033e06840ce80df09aa0d540538295101a55341764355a98a54b430784d501be03ac02b85b10b4e067c00a80210346067423286450c8e348c2a7870f254a0cd41aa82ed023e0c2436781691f722192232d4c52a5a183c26a8057033a14e4370868d08ca0bb496382e485db0bb426c4465a98a1b840cf80150042068c0ce8309061a0cd4aa6888b0e1a0c3c23294e303260d9c092911710ca219c7dc904a8d1b067c0d1819d11561a3418e83092a9a229a29cd4c52a5a183c26a80570dda14e419188ae8a731bb4a62860f0b4e00541e190ed297214e43cc83190c5a251229cd4b90d6e531430794e306461dea26ac5a7002a1b6426a85390d560f0a346c8ab063222a229cc057061e064a26ac0df01ca015c0cf81a1003600840d1818d09aa0cd41ba82950612029c09f831509b3239c18e890a89ab015c26c868d0a7235f426a468d802a0084970453980ae16c42d386451afa219c476846506c60c744a0881f1255136602b85b10b4e1a9c3228d7d09aa13644a0894512561574295c3671f85136643382ad21d9135645588c3117e22cc1ae881e814f029c45282ad119d029e15182a71155015e02b8397066a029c0c582cc862b136426a40a780ae0cd405381a3033a0e5c45482e10732233449085b10b5a169c35383148567067c0ce95ab20a5029e15980a6862b196c3cc864527fd0c1e1b3862d08f239fa053c0a700ae241c1cb83171241079e7b28f7705ee3d32053c057014e0e6429540a7860e1d6437b8057072e0e0418a80a71186542c48140a7a9ee062c3ac86f700ae0e0405381e72a1623da0f3c1e726e2216218ac91d11ce53dc488949503162172183c19f00ae15a442283810eca061c06383810e320e8420242b3860e015c1cc839707021bd42ae8315120e231c49088e306c608cc15987530eca488218ac05707320c54295c8cb072e0e6418b88cc862b0c1c2ae83151ab1101632693d904f209d47b6436f8a06560a18ac057072e212c3b5831524c2239a18ac8450eb2015c1cb94610316354442e4307861e015c1cc8397070222fc4cf891911ba23fc0f3c2b30dee53ac3b29260814f015c1cb88c7114e22a445b8853292a4c743ab40578a560c3c183833d0df216c42d383a50c8a015c1b794c50e9a2284451889d0ab618b47238e4880af16c42d386f90c8a00c40cf801503461b8c36e860f06120c542058539080a222444682d100ae079c05345398df21f6c3bb8e1a880b03942024315914e221418a88a88a570c1c19e81a3033a14ac40e83a48a575314183836f067a1be40d1819d1142062c17082df0d26213a1b7c19f033a0dbc70b8dc103f637921b7c19f033a203c3468dd0860f06840d1830706e20d4c29580030c424faa183c3070e0614e41b748b58e32199c2bb436f91860dbc429836b114e0c3c45f948b0fe2458445a474d833e06743a64539860e14e438148678c5a18bc4b847038342006c0d182d306a514e61d183070e06039429c47998c5a247229cc19d0a723cc479a8539833a09341259052860f0c1c1b5952d0a722362183c3a50342068c1d1830706a51c0e001870323351d1e81c820120d51c0e1b587030a730c7c29c831b11cd1c0e47588d906de0dac1aa85b10b4e0e8ca6287990d220c3c307864511da1c0c43c891510cd1c0ea62860f0e8e51ec381490da8f650e23ccd4c50f3216c42d3830f0c1e191448688ed91fe23b448ac0eb08f244ba3a3c99b12c211e43a3490d802a00840ce811f11e704247ea82cf1f551e6643e80810322219c43c84790f3123ae0cf819d044a23661b7884f06d622240c8889d1aa215743ab9175244214e444648d78342068c1b695472a8a0d4a469c64106f6551a438c10910e120c641889069117006c010814090cb23a4483916511e5210e0cf81a325a914e60cf801b0042068c1cb8539033e068c791482da2ca260a187c30f032206344168109120e20c40a68df690631944479430f831a0644416818d032220c40108015023e0c3c421831d128a24dc2a08e8712921a441ca938b2b0224f2421c30f11ee23a4481854119a21d5c8ba956111f2338c9c54831861e067c416883111d2240c48383870ad24b4c176812b0262239c98988f89063531c232430f861e144c28b85a7002a0f0a416c83110b11b96085810d10b10c3e0c6830f002a008408f882d10861b940c8831d126d1b96372850109ee0d849b3875722ea1c740c8888b0906038c4a7892706264654486886511a5222e2a2858d0aaa15ac4cb9221122a25eca2b9195018e2364432c39b282d1b9638e85450036219437c85b1003e0644445856b0b1a1b942408691085a460c0fc488b8222006c01081411f3604c418e893c9087210c187482d8e3a15144164843832220c618e8860905b1a9425c86e52b1d1fae23e858c8e170abc8b2430f861e06340cf81a30fd61b3c38583088fd7239c166837105d91c2e187818d066a0e04418875722ea20b40cf9313120e04aca3c430f861e23dc0cf801b004223e438587eb031e0e040a082ed009a4f44473470b90b20c3c47b870b10621d5c8ba9387120d20c642c830f11ee1be40d081a3060e) (q (ReplayFast.packedGroup 6 0xc3c00d81a1003e46440cf819d0065203e1c9917e8037228437c801b111e015c40e880f11a60e044438191112e228c44e84771e71006e00d88a3109e0e1c0cf839f0f4e45d48b686e5110e45bc44c484f834206741ac835b110a2164427401b855a006a450c8a1119e223c1c388cd2af62212467c8a10342067402b88cb06da025413286210316455c42748cd86ba0674121801b0cc60e7c31087a92a8e54441bc884e919706840ce930d00ad1ca639491f6918f11c406795189187021441648bfa2da45d42b481852766339245bc48d0a0e13aa459c54d23824e2a457d1b52aa522ae2a7871291531c7482248a78372381a452c22d006e089a446c2ff05f60d4a006c051010a003234fc06f0d3d222e36482c3061522263488e7291030df4aa5487584b6095c17e4871806e4d5a435c3872af51d2e0b193c30675189e2188d50826f0e6ca0b8235052a0784313886710d60cec1a9836d069246fc3a58861101a04dc53589af152e2a641ca85690212560496989cb152504de1cd9417046a0a548df874b10c2203409b839b282e08d414a81e110ce0d248df874b101a21c41cd9417046a0a548df81e10c4e193443a8df720f21d5c0a68cd090eb0e6ca0b8235052a46fc3a5880d10e921f63ab814d02dd21e654c8875863a29e2435c39b282e08d414a81e10c4e219c9e1816306a60db405e8095069246fc3a58861101a21ac09b886b10ea18ac410487590d6455c438c31d135521ae54b8a8d135e18ac8ab486787361bec8df86fd046a0a54432d1a52495189e1cd833705820b0c9e1862690c30e6c11a829503c21be41bd88612786058ca53486186f61be41cd823506764804313474b86e61d2a42ec12b1bed214e1ae876522ea45e43d387ef29de0e7c33a8576908705540ad956b22b9208618e8a6e8187030c700864120aa0b741334573804a15ca3ccc33f1e791dee1518e64888b0a8c22241d7804a075a34fc02526791a362a0868c8a97152c34f42b78a0e0ada356c39723f5187e2a786ac869f0d041a7443f804a4d62135c43f04d505162e48144867b0cf4773424d8c72187a122c24d04890cc61b494b086570cac198475d8736370a271c37929f913561cd9430888b0d9c7a14435a81a4cd21a7c34f1c4910162388a9c85db0b0c3474137863a29da053c37b0c824d1a00dc8530b6216b40cf81a10346067400d80a706da551c131862100060364130865b072e0e8409b80db059b10147c98273217504de1b681a1033a233442c82cc81b30db409b40a790a606840ce80a72a8e459c1bd837909aa067413380952a8e0de4430837b128a34ec0d09167017a1d743e0892b061e250421a8930814f006c42981a1033a0364053833504c6039415382af2a5a221a053c621000606840d180a704c31be4a7040a7833a068442c813706e60c7405340d98c42006c42980d9012a09844a2915701722182130c2610c42000c0d081a30df20d4c1c088cf1042233c067893081b3188442981a1033a098c1bd837906e62514430890d11d1006e00d8853033e06840ce80d906da09c642e8de881b306740d0885910c20bb44a280d904e21d84495883f017a5364a1c42ed8f32064a138c36901b21d8441f8dc881b306840ce8d3b1aa202548c788e88037214c0ce81a110b2006c1908864803706740d08859073a067c00d802103465314a96808100621dec176880d2956210c93c837b088a03641388141091a099c27184491a3d219618e877b1111217606d826290b30de49ea4853803e221402b8321115520c6a2b827927cd04de2d885a70342067413181372a8d20b6017948d245920864a4856922e24fa240ec8d700ad203e1cc88d68f331654187474d8ca637da2e9d44127cd029e05388e889ab0c7405344318eb21fc438a40a7888a029c3a688ff1206174c21887ef0fe245d43ac917922be489408086910f32558447c4431901e10c43488e8709aa4892407c0150042047a218c5d306b610c440781708863174c218880f8eae45d43cc871511f11e66246850b27161b3c2918e6309d510c61ad915f09aa10c4a1c44d5906645d40a6915c88631c5447c94b10a9210c426a45d3873a0bb2218c4312a3d11163a685d3063a23dc222915f0eb21fc42ae84648ba7029c3a6899b11fe531c4c540a78e9a0c3c4108373014e0d6c2e9882d1345174e46182a90f31029e3a6830f10420cd41b9839d061e029c1c385d28fb7150c240858c8a731a4429c4777a7a616322e9c19d0ba61dda0fcc48903f11e6600f88a0814f067c0d080a7285a0a5a2e9d18527361a443d485d305c91ddeabd87770346067416fc2e10d260b7a3bbc373118d1d4ea6f81848e9b21f43bb830f0ea61d343bdc37310411dde43e835d034221e43bb82af0e9a213c2ae8fc310d602f48c8877a8eef1ddc3bdc31d10b11dde43e8753833e068c18c882110ba0cd418486b70d9e22043af88748e9b214c154801f109d1c363ac8d508e07157491046e5a8ae512c9f3468d8ad6141c2c64539820245ea26cc28104f2420226ac86b1aa223c2232c4ff0ae91116372887111ed0d562a990a2803f54b402b819f003e029c06f942d0531007ea6283550dc61b74a96801b0042037c00f813f298a0d5436e860f0dc654b407580df0b6216b40cf81a10346067440683092a9a0c3c32d844508ca2574238894e88cb) (ReplayFast.packedGroup 6 0x18ac68846db8dea0eac1d485210f3a4ed439e884b273619a438c46c1831a21da35dc3ab074e04c426546b987521ae42b383ab0e691ae63b291948d5f0dac92842f78bf606a2015c2f7005519fe0b994f3024919ee06c93728cf338dc3a342039e32080c85746298736075414b834723b5188e65d8cc51476531c5f745b7a2ea45b441845b387520eac3c9459f8c6a008228dc4ff279620e441e851b0f8611922b6c1f704124202221c1f724b11016221952681e73bfc101908c81c308ec049405d81c2101437480f30c0e18242f785f30bda17c42b6805d2106056c7d6405d854a167c10482150b6601740ad8eb68b67429c81c866f0cd2426473690a480bb12fc02e934b02b63e822cfd0b9211619bc3348209213e028c736903e8adb038437480f30c0e18242f7856d03fa3eec86e81f70406053c8288efd200a00dc94b405d80ba017c14c84ed16f115b607084050dc61ba407985ed0bae07dc10181fd05e216cc2b6859f208e051469082bb2a61167e02d84bf257e1edc3dd87e50f06179c36081d30d0a194c877456d9dea12f60ad8eb881c3101437186e901e6181c30485ef0be6175c070805b097a080c0fe82f10b660c342b68efb0cfe3bd225ec0e101e6181c30485ef0be6080c0fe8efd0ada0c3418a85b281c3101437480f30c0e18242f785f30bda17c425e90a92172422c33782a5042a427c77680e10ada13047fc44bd880a1ba407986070c1217bc2f985ed0be212f42b6830d0b660c5417982a51fee3fd433784bf01c23fca25ec4bd0b3e3b7c104866f0cd23b4c7718e6d1dd1167e10a815d210503862b684ed01c20a645bc44bda14e057477544058be217cc079859f097a10122cfc0f30be617b42f8859f03fa42543378669211e331c849459f8dc6181c30485ef0be617c483f90c703ee0bc482185b3028a348418682bb06e615b417144bd842a080c83f44059de207f477041298f561f0c3d3916d0712156c45a866281e7181c3048aa70c12181c0798aa3080a182430380f3154604a4545859f263504a625e86090c0e03cc55185ef0be617b4553855b080a15dc3f7917522da507c52d959328be515c09582f7018e467409444bd8c0e182455386090c0e16dc54580f3154617cc2f685a90b4212f438f862314b6507c42587c322c22a72311caa527ae291c322862d0e1e42c225ec6090c0e17cc2f684bc8b6f182430385f30bda16dc37490bb0b3e2a9a2dbc6090c0e2a9c304860701e62a8c2f785f30bda17c42ad83890b3e1c6484a90b9214e212c25f876b1542398c276459f8c0e182438744bd8e1e42ea079c6090c0e224444a85ef0be617b42f885a90b42175c3008aa70b3e1ba437187230e3a2a2c55280f306ba18a43118a9d0ca216dc25e9095217242dc8538685097e1f843f283190d8512f632886230c5212f4889911105e21a14a7845b7854e459225ec5650ca2188c31485b7228619e425e86db0b1644c233cc3191bf116de2db8df924a61aec9d145b78d7a1ae4965921e8b3f18243038aa70e1e182430385ed0bde2a9c44888950be617c42d485a10bae18048ad90bb222a016c33d91590d0a19e455280f30c52188c3f1859f0f721e0c8a540f3954a2a9c07985b7151519e633c8621115119ee2f685ef0be617c437386ae8b6f0d7438785b70cf60a9c52d82990e97031c8b98a9c8e1f194454e45b79d26204a079c7230e1e2a9c32886530b6e4f5c32290b501e6443a387caa722b642ec88a87f91bed19e630386090bde17cc2f685f10e3a16545368aa70cf21c445238a9d06be4ca454580290dce1c74553859514da0d7c9948a8b29ee19440c781cb02460c5c7ed8fc11f623f4425f8df88cf318243038a9b0cf2064454546afa2b642ec88a92f9228919e63048607154e180454e846d28de194433c45b38c0e04a45f986090b6519fe25f8829257d16ce1908a7c8253181c3048a7d0bda17cc09493d716ae0a9430085b3181a194c87845b38e463024606941f0ca6212440a867f08e2300a094c6070c1229f43008af9055604a4605862d181a105441d88150cf6194460141298c0e2be43048a7d0be616a42d0871f0252153c3238c01100218bc7eb958a82531c7c1b8870f0dce181c30485ef0be617b43768a7d063e0c845d38bf30d56301460685b305ba56cc0c880eb181204a460145b394fa0c845f98191181213fc85581f720dd072e0e58109021a28520e5c9ed02162f22029c27300a6072a2d8c68f2396149429a844f272d087610e8870802b005445945ad802a21822d3c0150e950f3600a83cc882700542094349802a0d22257c015095d135600a93248167005405940b7802a02da187c0150f21070e00a86ae8347005472c41a1802a13520cfc0152429067600a875c81b300546d54057802a4702019c0152785008e00a929e804300542d9401f802a008a00dc5730385005640e801f033e068c00a83090066015c38f80d8802b067c00d819d24fe007c37183352a9a0c3c44281930342067442c830f033e006c93f801f0dc607cc2d885ad0b4e005401086110e4a22043239117075a0492442c3a1003d20760cf801b033a49fc36e801f8036067c0ce801f03fa082482042b383fa0824769403380360c8418d890a803f0acc00dc01f103a064c00d819f033a00cc465401f8036007c0d0819d10b1213e2b583e4903b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc43e884a10202445a3d2c7470aa64a944ba89090e2223241af87a50f8b062c4a547a5800a26843aec2ad25091d3e38f894a8e8f0df400283a9134211dc3a78991242e18843a384328e9f0eac1d48747086618844408691093e4ccc2bc47478f7e356a398c883072a220c002887b0ab60e9c1d4881d0e32212439c886f08e2117a35dc55d07520eac37a8f2e8b370eac1d48f2e8aab11c42cd419d87560ea42b181310d761f7439b876d030a0cbc3e64005800a06440ce894a8a734f9c22bc45728ad0676002819d032224a44998569074e0ea42378554899f109c010449d9e523342198d1790eb2334429c9062814b15ac45b400b8576476a002c005014a25d42408543031a02940ce89670016140427e899113321a3438e89a50eba0cc2005c38711060d6c0ce8731001626444cc868d0e3a00c44d285db063a55ec3d48909119234b418c837311ca135449140a58e9e0634002849d014a21b400587310fb225b44b589730e3a1a32052c49d0e9e06340ce85430f4a0294267856b0a1e163438e87c50e8e1f6443744cf8016262439884ce8f4b12743a7818d033a144c3f1856b091a1a3438e8d170f4e4b0c3d287d905f20c6469687c68fc7002c0ce89590f8a25f224ec005093a06742a08543129a14044b5449d831a067424e87d910d21f14437449d833a1d3c279818d093a15ac2c6871d0f4b258c3e28984893b15a4002819d0f4a1f8c1ad87d9104e1c74388849d0f79209e4ca84fd12c51f8e43b84fd10d11f662b486f707560ea43cf85930eae4da23e2c46f0b35127627e8999093a25f23dec95112ce4ca445847a5929a13f44b6449d88de12723a7c00508d212044ba859b12d114de3528536814b02944a947238e3a1c422cdc565093b0e9c1d4849c8b2f0f741ef85a1001e0f022c9c35d07520eac37b879d107a1c141c487930eca166c2c9882f063a165c97486968d8305348af45fb8bf60ba2267c00b10ed11d62b4879e814b1cc44344005831a0012005c5630d76484cab04005885e0012004c6f707560ea42b287e2800b1e94002800b00121b044414009814a1c743f384750eba002223ac6f706270c7448440a58fb2133c004400b8016159c4378569033a259c4c885010e61002e00589a510fe1bdc004400b833a0eac1d48545001621a444184750dee1e7c3de84330c4218bc42a837b27e5002e00486f713221c8c0ce896708ea0d6c1c392c3073e232415388e5001645d40c380c70b5a248c18985951211002e1d487570f7a05c4a4a8433012a41c4484400986b60e1c1d583a90f3e21f436d4005870e002c004800507560ea4436835b0f8a25d437b879d0f3e1e4c42587ab0eae1d946ac93c9258605c40c3874f01491f162b389688f4b0d740ce83a90f8a21a44368dc90c5611d43d247c5833a209c31586f506ba25344b4838707560e9c1d4856708de1e743c987ab0f8a0e7c334845e904f0eac1d493b50ace25444b483a908ea34423a3c87f131e1cc61d5810b104e4da2391c7310f5106760ce87230e8d06761c384830e4606742a28517105220bc4cc856b10631c742c648298e460634441819d0eca1d649b489910e3a1f9c484810922bd200e39e92c28f8f215442b885129aa217a391c517033a1c8c24185450b1a15ac0c8818d254a1f1c431831d10b51f1e2b483950dee0eac1d4879f0db61d5c0988d5111f51ae62b483a707521ae2391c71d0339127624e946e8d8315a41d383a910de1ae62368555a792127632887c687171ce422f419d89061c8c35c819d0a2e0e2c24e85410b1a266409885550dea1b6c1c38746893b1bd41d583a90d8212744c4887719b21d5c3cf856712f912764c8856307560ea427b873509391b0637a8547031e16342aa8999129604c41c386da8d731c8c1c586f507560ea42b4880302621ae44c4879f0eae336436046b98e46200c0978131122e15a40ce8517071615042c6897d0d72236c36085330a621bd41d583a90f3e1d5c6a883ad11f625b440d8d3f1175200e2b4839507161bd436d4723833a145c2b5858d0a8e1494346856b07161bd428b83ab07521d743cf85210eae1db491087230d9e13ac095945f13223364441472390be336448946db87560ea4290869b8eda06121c5c19d0a2e0eac1c589950ad6120c2c6868d0a86151c4c7897310fe042c0c8894722be1d844c285671006133e37b89a48717269409888311bed06761d583a70db626942b48829132a04c439189472ac20c7409c8df70ece45d4482891f0ca61cdc3d382bb11c2133c35d92c307361adc27b88c523f60c2c4c7819f1ebe01ac947869b07160672414c6db105206444a348298db62694414876b10964f9c418c651130920a62b586db134a145ca2f92610256247c36792a1130a263c9e488450eb24da40c6887e8fb3159c4c246db8eba06443ec8829031a220c1c386da90531f640c68862903b194443747d98dea0eac1d483690f3e1e4c3ab88330eca33446a8870524421a443ec814d28be06141c3894a8fb304040a6945f12124284491449d8fb21aea198c6f507560ea4441879f0eae20cc198835d0eae20cc24e8704902718848d747eb8a861faa3fcc86d075a21ca2cbc3870b36165c422876519ca4bfc0c2449d9322220c24e8cd08fc7483c9c847918e6a1d923aec5670ad2261a3a3c19112951c3e31594388dcf) (ReplayFast.packedGroup 6 0x82274c1f109d101c61ec807091eb09a4465864291e317cc30846798cf2411c84181fb21ad23bea51826891a3550c10a88d091db108401c95668423074410881f7213523ae9bb84e691d308d41b69389235d12f6a8a815d0979239e2d08f5a91cb3bd40aa8ec691c7433c47091250cda44aa470c6690ce6449a46fc16323b12376886826691b706c4710919091b3417493484ec91af1a2471f48d39f6a05347ff48d183fa3b8a467cfc51e12052c80848cd83fa3bba465c2690b9e098a464c00d0c7d2316a67863e827b078409e931291834cbc37485f31cba4c2a45dd05d0dd21b742f991c909d909fe281827e916f11dc9f248b591a21192454c6a7115241d2459c039084122c615d86cf07364dcc17188a9a8c6488a400c6371001228e31f8de691431a443a241c38a9e070a44fcc3b140652545da489d80724bd2351c163284111ae1bd86a308d5086e10d80b1003d0bbe1779098913310842e383c4912f08e4134489584d2099c020925a9123186ca6e488f827a04ec00f48879c42098a442c56f28be1d948bc92250d221c9437648698a4a4baa31fc63f0c72008210dc869003d080e10d820291071a9c82a487f8e86113a43ec6d705c521ee01292d090ef024ca05842b074d21ce303860b004121c628184ff18fd21be18c831d1765146e086851a835b06b429f486d876e0e9a434d25b25f9218e249868e817f007424a913e815b02b405f4861989a311c9e58bb690bf06c48c882670e123882092c019001e049242dc5ed0531215e0b082350cfe03dc130485589fe32e2428c37b009120e627f9218817f02fc00f48298582007a31ec0fd278918de31e86370041209e3538dae903b0e6c9f046d58bfa1b523ffc36102e11e5e37687970de51e761c4879c8ff315dc8d887e88fc71d648b5421b843651623f0c62b0c5a2ca23eec3191601003637d9200800b001400647d9800a53c2399c0050e651c9e00287268f8f00143ff47c5800a1f82396c0050e591676002859c8f8348844fd47bd871a04bc08592d28f4b0c8418e8a728f3b0e145ce476d8d762f723a7c3631f851d1e09586b728562d3a398c7a30fdd1c66a15955f0d590b562b38655019e46548c082d485bf0dcc0d882bb05bd1c4e34982e08db70e2415391631ab104a615381291a591b1e334931a8d7711c4328931a8b6711c4724459380a20324290c75922f2148229ec39108e2033c6824521800a0da466881711b9203c4016935c893b0dac15d8cdd00110eae094939a87531adca154329a492344a0cec34120f101de19a907880131d944228ce528be1adc095942a800b001403b855d001206741d583a9134a1bd41b4849d0a421e742d9874702021d8441e87f109e605c483187070aee02549278691242218842348975248a2642002c005033a002419487e712120d842c994f70a9601244a5810106f60e1c72282ad1191001629e839d033a059c00281928a7b00243a7432980ee1574004819d0a7a1d1c2ba83290fe21d649b389908a7b002429e80768b2701dc363859300ee157400483ab075253dc35d85210eda252cab089988d771aec03b46c780ee1d1c35dc32f24be2664004c39500111ae6367942a801301dc1d583a90dee156c79784ff0d72002428186ba8d7301dc2ad83ab075250542dac7f11a25166e0ad915e8aab1aac8504457858650fa1d3c6cb0d8e008203bc005074e01dc0ce43a7800a268437b819d07560ea44c08565074e25bc22b85210eae1db48ca8d511a7e237c4808135118112760ce83ab075212721d3c00513022684328859b0aca15544c683a707524e44424873908be11bc1d6895e8b3700141ca89a08aab067400289a10dee115c3ab8569072a336436d899d025e1f1a22bc00508ae268223ac4931c3111ae31e8712833b00140ce89a1033a00141ca80091301115e1d583a90dee11d2219c379255d067622b888308ae067427f88730a0621a443787f908d610cc43f94f70aaa218a219c55b0c5610ca22bc59b08ae06740c585b509fe1cc22dac4ff1271166e22b853d0339164e27f84fb1311115e22b819d0b2626941be92170c42140c4b383ad12ea261c2ac85b48b27115c0ce859b0b2516d61d484770b6a344a2cdc4fb0a060df490b86a529ee1ae46e3859b127e15544be459b823a0eb42cd46b99bb6166c82a83ad116224a4477835f0f79166e2cd8933063a23d22cdc6b90aaa24b22c9c59309f626522c9c11d120a062c18e89468a7b13fc4c8445788ae067437a855d0b661d943e2815522b910ce1d583a908661f0441d853d0e0d115e0ce84ff0ab61bd41d583a908ae3c9c2bb44578316164c2ad86f507560ea41ca8793126621143b284570e31164e2ad8592862711c4a6893c8833b0c4c2cd819c8e6315544bb459b8ab61bdc2cd419d86261cc40ce87a5000a1f6448091cd0d4e250c18c83211236227c15d8d4d118215a48ed92c311be4f743d347d9800a0c7418b89430f8f53e448d47a5800a264c002899d0f4a240418b831f1236227c4c0916f2966237a3d2c0052512062c4a1838906320c84abd891b113e230436782bb017246449058f5f0c3209b40ee80208d7725a44bb83ad12a10c4e0ce873106261aec4d2474787560ea42ae8f2e8d77001435d89a086271d1c3d2874f12ea26641be87c71322047418947c7800a26842ae83ab0aea)) (q (ReplayFast.packedGroup 6 0x58411a85ad04c2342c414c0d301aa20a23fcc55d100214ac15c89411a261fc48bc863118da15743fc8b17073605841bc8235017200348cc88cb0c421e8438380c7064a34124a8c379046a02e468588592332232c9c286430c2a534a4a0c55d0a560ae468987ef0fe246f48bc8d1918ae1054586481f873605841bc823501721f5400688cb0f412006839852b831614aa3a7c74f160d14ae29582b9100225642ae8399103e1c7ca7c91ed1152344a40fc3291a262d243f881350eb235445f84801873220044ab8347103e53dca7c8d191281207e2ae8d130fde45d483c922113fd20062ae8399103e1c7c8f68951299a08d44008d12903f15741cc895122ea53349108347046a41e440f49518aba25424acca3d29ee53e4aa088d4928327e44a08a2690031fc4a95880092a71fbc3f891750eb248844a9481f86522c123a7cd1915f914ae15c881f0aba1d3c4a89175244225643d1852b13ad256629589c48e9f15741cc8235026a255c3a789f292af1574a6689518fde344a40fc369103d2516097838d0ea522a63f787f122ea1d649108d51176520063f787f122ea1d649108d5115ea251457146cb8d46007a291c0751da913c695285230a4a4a2435394f706e220048f686cb067e1bac45485f109e1253e69f809f275511ce03e822884ff11cc13f494b929e324a15cc2b912962e1c4a582b90a7a32524a5c2b9129634645c0494fa9ee32324a5c3930ca64e8449bc1551bed24466468941181d23860c58a24890b24442ba42b988ee0ae4470855d0aee1fc48bc87ef22ea121449b818b2442253c5b04937857245e424283970316255c4a889370aba34644a58ba292af0e5c19b836d20f225224a8c2bb20f22e8c4a487e313d1253e38789da926f2e3c387818b13c123862ae85770fde45d41c8818502aa0ae4242893711c1252e387874f13b125161cb8f57066e41e2488c55d0a062442470c94503160dac2bc87f127ca23824a2c18b27ca2354ac18950926f0ae43679535025650ac2bc87ef22ea46542ae848527ca32d43a78be291c32384ac18c3491c323543ac87e32b06254a46ad58314012306035813e89b3230426c8f6f04ea3d9a438c1fd213512164a282b929ee121443888b70a0613fc5bb448588ee0ae438f94f7128a0dc42b784850cbe44cc0c588d51eae23844a548d5a7ca15e43f7916d0ca2253c46a89371711254e5008d3f160d254674e8bb289d313a4273494fa79227824a6d195145d252657089e90aba0ca24a2c477057214440c5871f29ee2524a7c855b0aee1fbc8ba93e5129e13fc4a68944929f49845ad494d8cbe51ca4a4c71f29ee0dc47ab8949129a2e5c27f893e9293252427f8caa929b15642bb87ef22ea46524a5c93f13d24b1474e8b52929328bcac18e9d18424b145f14947a23a432c13c8f82928b278446a893691c34f94470493fab062d8a470c6552b063082460d0d1213a09cc7c348bb829a3f922e7c8c11175006e2e7801a90eb009443a487b8cea238216cc2d910f516ce2ac85b28d5f0e5c35747c786b24ca22c2c71d0b091b0617d94fe88af1b2422b469f846a20322edd4650d3d09ee1cd827a895f0e6c257434386d2176a122c6f5048906f61a181bc8b0b144c2c244d586e6135215cc93f0f8e1b0415c8b81192604a464a493f8f8e1b0415c8b810aba24fc64a86db06b20d5c1908b2517a6209c55442b988e20ae2442c1551109250627f9582925b0c645d4492b86323042411c31913f11f1e23b82b88d830ae4318c47108ee3112312c4ff18a10ae6360892b125a250498d855d0aee1fc48bc82b9170a39ec33494ee8573548498d85e10dee0e1c2ae85770fde45d40c2812d063a48843f89179097625141ae94ef244a189431886850d86208c15c87c703321e6a4a2c55d0aee1fbc8b68943870e4e445c749418aba15dc18e87ef22ea48843f89179170e2d8c5a98ba305761fe49128ae10d220c846a68a66925b24ac3609073063a24b45a9831d0d762d32496c3870aba15dc3f7917524421fec39e916d06fa1a9c4969391128255fc56b494196b2209c1908a5e925b2d8c15d957f05c22b840d8832114cd24ae360892796e234645b346c1a7ca250449383850aba54642bb80cf0fde1fc43fd91750eb21cf49108185125a0c84360894312560c744a28d2d17e125161ba80b91a5a30d456682bb03623d7c46e49439a5a28f24a0d3e5124e15742bb87ef22ea1fec39e831d064224b49109519019e2f8c4958abb104e3082493c55d0aee1fbc8ba9195124d24fe4638319181d24f60788004927348845fa49378aba15dc3f887590fde45d4a91936701360c946828185025a0012499cb17142235dc627493186322d62496c3850542506a495d3e5166924a618c8a00924f4f9462c492382162eea490c4151949247e0d18354807b071c020803d06a9142628492a08fc745e43f148cd86d23f0a079c0f3042a233248ec03907891f8e9bd87e29237194c953491988f24f92015c5e90055245e339912e859b0b349ec49159eaa3dcc0fd8f6492270e5c00643499bd207841a44911a4423032485c065238d24260ad8ebc920f170ca4d43d787ae17bc2764905a10a4cbc21049038856024a32ed2dd0cb92406102908091ff560c60b48fb82a2404247cc6d30619225e11b80928cbb225c32e48f780be018c9b246d18da2) (q (ReplayFast.packedGroup 6 0x9fe1c3941b05522b1c6678857025609fc6424477865a147c5a18b9d0f3a15741ac82a108ee486a194c015013a04f428f8328865b0cb428fc55709f615d43f784cda2ea5582196c31d17d60cb421bc0b9036246449648237034601e40ed93c086730c64617432d86422b1a194c31d17d504f6128813c85af0d1c19c82e284a71cbc3e2413d85ae027400a813d0ab6147c1c4957f0fb904f6129809d002a04f419487ab0f861332194c253013a0e2400a832909fe55fc2a5432985760e2445b84371d0a0ca435b855304f61a9ca33432999921fc48bc8e850d6e0e24194827b065a506c3f482a915890ca61948ada8a9733e459b413d8ab6147c1c488b7027a152c2cd957f13a1152e2ad87590b6910deabf8ada827b0e247428cc90d6e1fc43ac813d04f610dc4e8925d137110de69f832d8642293a16bc253013a005419682510ab615bc21b80b91bb613343f7917522da0c84a0f82d7046a464454195172b05147e6d087aa886f156c68987ef22ea210c3e0432d865a094c04e801504a210da266c55b1a2510de37c88b70642209c26a8a6086a31be426a432d813a0054128855b065a0d747e1432d8d7632b2191c6bb15d5094e04e801504a20c743b6417da8561ab4947806b24ee50d209ecadb1a7e279204ec015057202740c5940f18ce13ec23b85710fe61d543fa88150fe21efc3c387ef0fae45d409e925f0262560c6a9832d07020c945ff80c71f86207c6368b170aa60df43178323020205f404a8253086e0aac28f8a99099a1adca834323826213ec0af807306a22a640ea94b5030608b41918c4286a30aac340409d802a0d4404e847704a24f1c5fc409d86a20054128809c88af078403c8224813b11dc2ad893b072a3464ac98d1327ca34146b786b70fde1fc45b580c70c9a45d43c391bd28be2c44095812d0c5e52dc54982ab09f202745de435183160ae2194c7e917350b5e9108b5c857315bc15c8193002a157416b84fb0652497c46a83251f8653e451e43298aba0b5c27d857506520d44454813512a50d4616b84fb023a24fa194c55d05ae13ec2ba87f10eb2354469f9179065209bc38794f908ad0ca616b8329023a2522194c55d05ae13ec2ba87f122f21c3c3ac8d511a7e0db408e8b5308ae497c192936702de2e5c08086b1277d0b5e2ae8a391a261fbc3f8917522f248843878c2f29f2330a15cc0150ade064c128855b057211dc68993e50fde27948ba92210f4627ea15cc55b0a960d4427f84771a264f9419487ef22ea0ae4412922116010ae615c82d68a97156c2a587311a25152e2ad84771a264f943f787f122ea1d64ac9945f1aa21d1a22bcbf1174604d45a442d785ae04bc23b8db086a315d43f7916d072a560ca2a93e713f6031c326847727ca0ca45ae926716010b5e61688cd13f50ae6a7b8b92853f01ec0764251872a497a09ecb7118ce04761c8925e822b067c1a884d4802b0b5c15c896111762444128801512ae156c128896111760ae416b8911002a0454495893908c9045608e813c802b0e1c08c8963110a005408a8b2d193615741568838822b0c7457487c717a500561be86f907360584246850b0d4a152c90b8457022a13bc2e68647069e185408d829f03c2223400a80b310ed22161c38885194a55ec596482186422082442c119110904f618e892c82331b3c1cd816106ea12bc15d928909f204f4362802102760684a018119003e0b8411d82d8910b0c743678bd70e623324279888485af0ae411a8961017222ec488825105ae09844b446438ca237da16bc235017215bc3928969046a02e41bc82690c8618542d48801004a05841cd86cf1036534c1a9895105ae1bac3768511259d25a618e832106322ea48c88a7e92c70d641ab8ae8917709444888962908715741c388430aea22eca924967a36645824b1cc4f1a3231124abc319182d1c36386884492731fbc3fd91750e7a24e4961895692c32444839494b8e3e4a92488c2511222062c512894b22c232524a5c55d0fde1fc48ba87592442354460b8bd929f20dac15d8cdd194924460c5855b0572094468c8a1f12c2258c4888c0f09364884097894b12cb1d946fb836922f252624b1d4f919261e8c14488330f5e2c924b0cd190ab615dc41287f1164a1d648bc87af26e2252a4afd2092791257608086b12141255e9108afa928318bc1568940890f121c3cf489192ae2bda318c8910c6210b24acc6170c8d255ea498b0c929f0204076494186b2464c196894e925f0e24abf418383aa4fe4184812b03061e62408c39b24a1190e1bc80b92332190c1bc82350172232a400c23510b11fe613d94668c6308f414b411b82360454295c0d301aa007a128c55d1a2609442ae880105721fbc3fd91750e7a488429592c3063a0c843a7855d0fde45d491084770fe21efc1bc823501724664310863123222044540463190222eaa295c2510aba1fbc8ba922122da14ac5ff93c917ed09462ae8d1304a20e1c2ae880105721fbc3fd91750e7a45740c3831d0256031c40f86cf27f213e4abf8321148109462ae8d130fe21efc15c88010ff2098429586cf0c62094462c8b170c5e204242bc1d5010252d2128c7f10f0e1fbc8ba826f28be515c095812d27f213e468c8b0d125e2ee4547862f05560276128809d00090986130837d0df20e6c0b080b91036215c1aa42618736) (ReplayFast.packedGroup 6 0x4419241df80fe01ec00f40c3a1b644dc33b911c815f02bc0ef80c30c82153c9f5412581ea4932061c0af06f6077c05e86412332153c38890552af21cac130812502462254061801d01ae1e746be4261815e077c2a784330325077e05781df03160d4413087130fce18dc27891ed067e0e0483a8101094a0c6c5658abf04fe2b0a252ce1d184a30cc615945f009a12243b286b7094918de1bd81b1074a561492383410d42464432386368e271c7c0ef464781ca4d3c9e041df86a2490413080af0d4e3a946a688db057a02e405a81210fce5174358885f1a9a00cc15f80790c6e077c9e0435184c202bc1a894f90e26064a141c64705051c4e05782610d4e220431088270e26191c19087ab15590a0e5b682a5152909861418261015e1c7c8f4428384c20a0ca7c83170e622d7a2d6c00f023d0a0e5ea872f16a1098605782830e8e2efc1308c6b0f8a16b43e047c5941a031ca6d945684c302bc13087c08e8f064c14180af04c2373a141c2830e8e1f045df47478506373a398cc1505aa3072141c7130e8e1cc41ca85690ca61b6c9f4831d1bee0c9c424812b02621e345f494ad05051d1e5d08cb305aa328a398c31d16a11cbe16a8bde85070a9c14141dba32a0a9c71e419da2ea067445f945703b6031c05b92fd003d1c6e2df922089bf137c635469381a65042223c337088d19f635180b68aa702dc39844dfa2de31521b8c2a309bd066e2a58020815f066c0578b13067a2d1c3a38adc867b0e649be419b8aa60cf40cd83990e3e47b20cdc33d0e5e53b42a994f70e3e4734952854f06e215a40cd92610eca1da43b587590f1a212c3e289e7054608cc329871b05e20a0a1b8cba114763984651433d8aa60dc419e839929850cf639785530cfa062ca7b81230d26197ca60833d02123edc18b82a316bd066e0cd8c148f8b4dc469f8c988e5f53e42a9467d97421dec6594553815e31ac39787d1032602bc63585530cfa02bc3e247d1815e31ac3e8872f97f61cbc93047d1815e31ac3f087d08f8b1f145b647e1815e2efc63586cf0fc231523f6c6cf0fd30754a8380df04491f863bd8b6d0ca237dc09593f9063e2a523e8cc63270e1cbe3b5884b0e5d1f163bd8c548f830c5c5fd47138e26312a3dfc60900411e7623f894e8f0f08f48d540af815e4a32398c44f077210a400f47178d4e0aec06c87f888eb1a8423a4383830a45d43d3957e867b279c3bd8a2a815f02bc5a3871707062c0a057c33d070e55fc3d3917506b202bc2df922118664ca460e40af870e55fc3d39175017616fc0c38185018e04ac3c38731015e0c743ce82bb279e247a3cec35917de4ca45ef47878b7e0d643bd86db19651cc61ac8ba126522e3219ec33d0e62328a349cb510ef62f7a0e1c63b03850cf6946833d168e1a4c5818717825e50a46fb4693867a2d1c1c1c55307062b7433e831d15e119f615d86a70016519a1c1c56907120a9c9f486530db621246fb83270f1a04ac0988283295a2cfa19ec33d07060ab4317957f0f4e45d438b867d0d251c5e18c8c328d27498460e433d8d261c5c1c3837d055a18bcabf87a90f0e0cf415d86a702320b840d2946d04661e7219ec3872afe1e9c8ba87170d9e0ab431785bf030a04ac19e93f90f560c7c5f7867d17bd1eae565867d156d0cf618e833c8f3b2e8433e8b8c8e2f0e1c1be8161055a18bc1ac86f92afe1e9c3d491750f0e1c5c15d86a727760b841cd81a528da08cc5d0938717311c5e1c3957f0f4e45b48ba8359105e1e746608be928ae031c38b419b833627f2349c9410d2628ea3cec79d17310cf65a88af117de0d6419e4717998215a438b945f27ce1adc095864d063e52dc5614311a6060c4201ec37d0aa64f7c01e479d867a33023b6c33f068e0afc3d04747a2de2cca398c7c7192112963e884a1094a13cca4b47098e124eb2397d3c918a91c4e5b682d518a91a4ea7389d314560ab433e46818ca60a9c878419d868e067232bc4ed10d20f348db41bb83761c4ca014647855e0a9c531419b960639845af41998332066c3cd45b78ca21cfa2b8c5690ae116d62af93fa8b37194c39f45718cae033c40745578286401a2a5c39b03aa0364a6b44878ad21bdc2438d168a3f150425c44a386d2128a23bc1b12322236c34992c886af0e243ab87590b6e3a8a196c32d07b90d26317809f1a7e45448cf433d8ad21b6a196c3d50bee4a8c14c4325801e035a12ac12b0149027604e832d002a327c12a851f189d095600a809d065a327c12a84fb11fd095600a809d065a095464f88e10e2a497c3f883250eb24d9c6a8816f193625745ec4255802a02741968c9f194a1c543f8917912422cb41b687150fe245e43f7917509f604c4417811d04aa0c945c380c70e0e1884420833d06922892196c251065a027400a8c490d76323a196c32d013a00541ab82510ab6304c910917529ee1fbc2328c9686af53e4196c251013a005464e8395065a312409483ab2af60c645c182af1652304ca6a8aaa865b062c128809d002a288464e83691086312419687ed0673156c3ab87590ec245b43f8883f27ce52642bb432d86d24a9c0d786530fc20a245c1432986da3d5a13fc6bd009904f61908a52813b04f404e801504fe147c19c42b986b20d5c57a427f857204f404e8015065a0ca423b851f05762d0c2ae827f0f561f0c67c84651971)))) (q (q (ReplayFast.packedGroup 6 0x1bf445047098aba070c38b83ad0d42040438485b3060e0d9c19c816f14251c2668c88390eae1c24aa88503143520e68ba8703183d1c5e68c86a9082a0d9c3168833035e45d427f870318311aa602e86a789fe32a22a7c5550eb222121bbc6cf05760dac35485c51162142c8fe41c3813a153c0e182c7002a0ddc35388ab0c6a1c5c41c88a522d222da3fdc3870aba119492f87fb10062c0245bc8b7063222fc6148aff0f8e306245fc55d08ca1fec39e92c30e9d22de45b88bb97fe34645fb48b78aba04bc38191750fde119463088a98f1237da452c83920e510a60a18116853f11fc14f40d38476034c21480ab01251c262ae95512b0627fc38489f682fb0aec1b5817c914718b48ab48a185760e641b586ad2856078c0f0813b1bf6220605b804a838716842d181c290db055c7d948118576204401282e0907752443f8482787da43fa40ac52527511f9e36281a08fc70a6414a85ed069d1f8641388148f83171470a478998a21944630473ba1aa51447bc46b9a0221324879463786d65222222c23506e651f21d4d29d1d99047630c8644802b005408e819c85630dd488b423388f23102094d5250256330cac18817075230b200ac19d0252005411982b106d6062c29e8a29195e507c42287e319590ac641c809c846706740948015013a18dc41c86b906d614f4656836504660e4437a87af106620ec41e879b0f121cec158844525e605ba35cc53d166118de0c589d10ef628a2126ca3d13ae0c1c50e40c9997a1f8451e4015825200540ce405d8aba15d43f887592b06309c582937113fd005600a818b0cbe18dc064853d0d7202f412687c109e6140c94486ab10da1cac377805d0dd91f0627f836b144e32ac3f1884527d11ae629e80150f820e442ae85030fce061491083ad02561ae460147c18722157427f87c1144e32ac0c28369029e217e19c816e8fcf140c3b284f30f8212342a484a30fcd1f063b5884b0eca1d649f488a081930e442ae94550aea033c3f787f101920dac1cb82bb20f233745174637802a217c06788a3110213fc28186370f81228e42f80cf1102246c65a4371872e0dc2450ccab145e4dc459a485f802a0e442ae81870ed6212c42f888127d2191a440c8390029217e1c894548193560c48780c913f1215682e84e88f8332a48b78cbc8e3f45bc61c471198a245bc6304129813a04a40ce87c10e221c7c463884314511c7e46382a722d2329c4508cac8e231574441871f108628e438889d08e3f45a438f88550ca624da38fc2a712364a141ac8b428253067442f8015118e15bc38f88a3110232ac0948ca89147231c15388a10fa232d2450c4ff290122561ac84ff25091c7e463855d06ee1a9c44188ab0c422254450884322d21c7c51748a199561c44597489589fe231c153891b250a0d6459a485f802a06742b7885f110345a40c945d38ca6174a42fc53d18a231643e8c4ff12351f1643986ee8b3718b41b3859a81930e442ae952528aa15d402880c90fe245e43e242878ed245d43c687a7050d1f163d785208f8314f462947ab8fde15d23a4c66f0cea1cfa384c41508f24d22278c0bd01d906760ce8b531a322d320cec19d013a20e40c5874909f613fc27887ab172513c627f8503013a20e40c5885f06d61f443e087090fc61d94004870309e11f0627f8503013a20e41b587c109e20aec004917919ba1f123e8cb97075a2dfa3e0c4ff0a061c0c3b287c10a920d0c1d689de8e93217c2ae85750e921fc43f7836b072e0aec686907913d11d262ae85750fe2560c1b587490fa1217e4408ba28fa31574ac18575112a2b4495e87f08e13277c1d689e2833b41cc04e9169033a1c2427f87d116d11c262ae95830aea1fbc8b687091142217c21b88a30642299c9e48a5e914715742ba87ef22da2dc49e48b6691432dbc5b08321086e2992384c55d0aea1fec39e87f122f21c24450835d29de4a1420a86690cea4c6c570470996de4b0c56f419d86ea445c08991690aa23a0c44192a52af21c2427f819c8e132da45cb8ad90f8e2e220cec55d1106560c2ba87ef0ff61cf445182bb0e1206745b892c315c106761ca819c91431054569485f8aba15d43fd873d0fe245e4ac18b5510be53bc19092250c42228452c48a390be2d5244ad58313b51d263f189da8e4f1c9c3a4488586ca4e92440cd19171d21de15689c090bf4b0c56848398a9e252a413c15702a23e7a0dfd27f037e4212412c227114a541240aced1029a3b0a407c9f5063626ba3fcc47118a11fd632a8c588fcf0eb450947e1a6e22d2227ac4f516791f063e08b888fa32e5c35d8b888f8b10544e047c1972a16cc56c47ab89f6140c1d68b788f0b11c451345598ab615645174747a2c232a238fc55b070a0a9c36d8d0f0e3d1cc68b08caa8e5f08dc97e472b91460082323c50309fe191c645471f86b22732389d57b15d51c461ac86da8d431aaca134647875a32f231bc3ad18f113c65ad83ad16ad133e2a4834286bf11945ed424586be0e4412243719d2e41e2164c391271d093e1c391f70f4e1ea48ba81870b260612122c2330c5a1bd412782c9048a0dc2142c6211d31062632a80cf050a06240e493b0859706140c380cb00a21482127c6f50f0a0b2c941824e894b47fc1db84ce8293004c007814886a301948fa8006864b3c2ca9483ef1e0109fe02183c084c3) (ReplayFast.packedGroup 6 0x540ce818b063a2dc200ac55d002a02741c8835f075645bc22d83690e5e0dc41d68bc70a06184c9d085752b065114a2a81030fde1fc413e80c886e30eac22d835f0aba1cbc421836922de1bd41c8809d1aa204243ab92d30c2645d48b6812f0a06515c9f383ad180609f41b8851888b70d7c1d587d108b6027429e93e5075a08ea29ec09d03160eb40d1811927c9116e8b78a270316068c38843ab86be157400a809d08b60da445a83ab1aa204243ab861322ea140c8ca8c7b075a32aa22dc72b0a7a28ba1d5c53d17c50d7e1af83ab22de157400a872f08b635643868be088b7210c8b7845b29ee2ee2397c01522de116c3e88bda88b735443ab916d27d10eae1af83ab08b614f465a445b908653dc22d43ab802a14f46558be309fe04421afc72f22de0d7c3998a2d22de00544f7831d29ee0eaa399d16f0fa2289a397c35f147a1cbc04e94cb13ae1dec517472f87225504a2a80cf145d0d7e1af872b22de005404e872f075a0c7448c8bc68e5f45bc0c5809d075a194c08c8c3927ce140ca68435f8e5645bc2ae872f063a0054a0f884b0f860d7a397c18b0fa21c42395c18b002a116c18e88c717c51c4e3898be08e530a9c394424f90d6093a33fc379086608d446f867e8e3f10cc08d881e8e2f08d41b691af06762322384c7590ffd16d602f814082d3037c0b4417f86d21bd4098848902164d9c969875722ea1f5c2da817f1aa51b1e19b956e8d0f3f8c7f082011fd51906491810d821204345044627817a19041bd91988b93189c128831d142111e6238847918f1131632987f48917152406980bd10825444251825d0922107c9c991f088b72dc429e8c58849f0a9c1274005800a116c06680cb0f3e1ccc262868709150eae29e8a0683470d742ae83ab03461b1c73f40d58b9203520dfc1f3037d154e2a485528e070e6c9fa454b8b4a152a222c0b508891a9e0ce8b50802b0b1c00a40b181621cba33fc67f0245191e0f98904817f058c05f462595d6346457a411186c20444309424b8c4a3ccc1258f2c8c4b41b46db90d88c27157441d85748bc31e8c419455598da3184a638bc28a9f4f9c326862889eb1d5c3ac84f52ab514e614d81e3069d146638f8b6489eb45d48b6853885430a8439444e398ae1dec5b740f18aba15d448d80f0823311e42388c3881e31fbc8ba945f0fe21d641b295512ae6026407891750dee0e540cc8118895f2ee468c8bc2890b0ab41578a4083cb28d40f289ce88cb2c3c5488345834e0d12218cffd2196130485e4377a032448426090fa86df0a9c43b42b1882a3192129cd0f18a509364488b1682930524ab691d3018901de03b8d0c847711e42388a1283cb1f1c51341c388e231620d1c749075505fe0bf81a188b2132a0bec5b31871046668c945f000a515a06ac21f0fc501762b782c7002a017409a809d0326373402e809d058e00541b98235017a09a431c88cb2322034c2b7813511061c940be85511c02138c08c81a30f2e146406a9289074e1cac37581e510b505f6163801500ba15bc09a819282534e8440b9455297e549208cc0d3056202ec0d180d5053d044e19089bc819317848bc90630d0a45e437a83692872418c6ab879b0b7a184c129405d813a03242b7805d22d20ac408c812902fa044c741837502c2070c1638015049a0e6c15d86c503422044170823b003e07849e791fb02563ea439286b701b2171c101928b036e29544358a98849b1574126871508ca308a126c7ef0fe245d48bc84151602558457b417d8ade0c6462e95828253046402e80c90562044c8b48e8306ea05840e1953d02520b1c00a856f07360aec36281a110220b8411d801f03c24f3c8fd812b1f521c9435b80d90b8e080c94581b7159904a6ac18bfd0ff6309a08cc2c7002a070c02e80c922d20464094817d0e9e10542d9883f10062fda0bec55d071a04bc3818db12b06214c2388624825304a45fe8c27160a0ab444a4129825e36c4ac184710d4d03260c5805d8ade064c1b581c3049a0174064812916862d244eb84fb0e2a560c3f88d0d160d04a61ca812904a2274435481010aaa0eb4580836f163d04a692f8b40819315740648251169213d44eb40c99682274445a8b3680bb09342ae81c300ba032409484150b6620f43e18715195d04a651e8cc30c8e1c54ac187f10a9e30d2064c0c9082a20f43e184650e2a32e2064ccc30862032202ec24d03860b1c00a805d025252cc004855502fa1d648bc81010d6e1054aa8928b026228da094c3950aba0b1c00a839902521054183836724be20cc17a83ad180d04a61ca925f0252140c1d68c8280bb157416380150732017400487a322f21fbc20a953d0ae901761ca925f00ba10541b3862d106606bc17a84ff18450176a9e805c849b15740e1824d06ee2d244eb88b5167a15241d6848d0a16128caaa923686ef1574163801507320dac0e1848505760ddca59800920f238548bc87ef0d221aac23289cf20c62cea242c1c3090a0eb43508101095e1aa44e2836f13911aa61b4885e895f2c141b78b20890b346435484850ede273a242c55d116a2bfc097870312ca36c2126d289058e00540e18709095e157438b83ad0d42093408095510eae1d648ba87f109091c5e2ae8717082a20cc41e91750f861c0c2328c288e2f191c02e4709a5120b1c00a8709095f12bc36783770042)) (q (ReplayFast.packedGroup 6 0x9340ed8c56849b03949c6803f087a0f0c35185c7249a3f3c7e283f91d7d076e0608c41019200c426981db0c42549c21d800310fe11bc7e2424b8182126c2698c410a0203a420281db8496099c58a40c1802a31a40c68c57018204ac3218c6c8183005463481db018215ac2848c57047731b432886cf1bee04bc5fe40c1941e317c11d8c5703b603040978bfd18da45bc9e486cf16de211427c8759292a2f0211dc12b0183030463642338126077a0edcc650387315c63681310c85032600a8c690a8615049cb83e7271a549c133801518d2151c5078543189a2c54064809f1e7d069e2e187b083471514418419d8df61bf4010409d8a8a02720c1c335264105f63d382f8828f005458186bd167d04a600a9379168d046e00a8be902722eba08ccb7f18e60b5463d4111870e0d6c0ed410f86f2496c0568262820b005426f8b6c81e3532443040c9962a18bc626409d8e3a104a02ec62d0c562c2a02bc015196500f6329819c802b01740648105007a00540788289007a156c45a8369013a015c00a826f0d520ce408381031a7600143f788330aea105428181a715d903c606480571a322f840648d19020a015c07884ff29ee2f6a078c0c9021e00f402b80f10c49043e68c809d00ae00543138be08193041402b80c9021e1fc48b08be2821f00f402b80150eb245e469d8415287202544098af48193015c08784ff01922f9a087c05717e2560ca7c8bb2820b00f402b8843095d00f601e805713e634644f740c9813a140c0be40578192015c04e81050a06354408487590fe2043c1d686a922c231ea087c0c900ae531c6a887590fe21cc408486a88193015c087810509fe35443ac87f10e8e03242ad8577025211e202bc10f020a140c27f811106c6027401e801500ae046c2ad8129142608ec2d986bb1cfe272408c8a0282530eb404e411b813a00f41d68a1c80af04441b1809d007a005402b855b144e1e142d986bb1cfe273c50481198c42051a088c09d007a13fc2818a33075a286a087c015067a04a2082c1190236060c2ae801504de0d8408886130aea043c08287ef0fe200143844183807a560c18989f88237046408d803d062e2802002d16d22ea1bdc1ca945728be4f9c67281990009051e05e91ae8233046400a855b0f461eaa094c03d20e5046608c811b86c204243094119807a005408c8a3d023628e42ac85750fde1b3c8ba8183063e26fa08dc363007a027400a87150fe245e438384150c42275c05e91af0b91046601e831d29f2284202bc03d146a146c51e403d813a017401e81470252140c00a811902fa070c08d838900ae55ec0d3411b875a2f3a02bc015013a017401e8119028e04a4281817d038602ec06985510866046c02b829f03462f3a0e1c627034e0eb40d7c7c7178d069e1d68ae682fb0eb45e84129825204640be8389034e00f402e81af0f8e1c4a0d7c12902fa069c08c803d00ba068c579412982fa069c0a3809d017600542a8871f025218840e1417d834e05f40a3809d0aa2005438f81ae828f00f402e814709fe2f9c68c8bda82fb017401e8119002a2bd45f89481070e5024a9282a9035e031c09594af14f1051e0c5805d007a069c1198147023200540be855b07123a149d092190d6e193418c848527ee2b8cabd8bb082fb08cc08c803d00ba05f2119c05d034e027405d8551002a0d7c094839b0c4206bc0e1c119007a017466487f122f253bcac18bb0835f046402e886e834f027400a8627023200f402e817d034e04641ac83890ab60ab490c41a7813a00543138119007a0174191417d95ea0ae43ae411980ba062c257803d863a062c01e8363034e156c04e81af0a06070c08c83ad02fa2c2208cc09d017600540698551086604a408d80570c420a7c08c8e7e838700f428d8363034e156c11987f91cfd06be0d3803d06c61bfc2ad809d002a15d40d787ef0fe218848b691790e0a1a4411980bb075a04640e182530252392412642538ade1c942a8871f29c60ac458842338c4200f428d809d002a18b405d8b0f02530de48cc40c19bee194462b403d807a0c5c45d403d8386069c04e805d002a04a401e83ad188208cc281857912be315a01ec5510e3e02ec069837d007a030430f83550d4a485c02b86210c6a115c06c907700420c1c1ca8252860f142c44783db2615094e5888a930556094a094c01500ba02742a8839b06be04a427f951d08fe215c628847108c904a60d38395002a04a40ea81a71a320c7c5474251826222a20e1c251034f062c0d38bff03864f1a0d3c1a70a36318404e8551002a1c7c2ae8b17060e0eb462141a7834e062c0e141a7834e062c18b8bfe834f0dc402e809d002a062c6368c670c4e00f436781a70fd22a620d3cb17034e0aac1a2847f01d6148c62141838736060a1b8c4fb0af21fcc3aa87ef22ea017404e80150262354c063818b0176207c6368355007a04040af831f00e64ff454c435f9002009433f427d8a2a1f120cec65116cd03268b08cb4802b02742ae8015033a03241b8836306be09f46a8810909ea184c28183ad16e90d7e0ce851b0aba2e2427a8d5106be278a1b8c0c9002a06742ae827d06c2210c6a8810909ea184c27f8b8916ce53dc5c7427d802a09f4064435f83160c745b4427d84fa34644f0427d8316067418e8926819300540ce8b91019227a44b38d508193) (q (ReplayFast.packedGroup 6 0x3d442e86cf0dae04cc17082950c3a175406c485d85761f9ca21885b8d9e49da3f3c36b258a0aec43e836b05760b8c8dd839b0d5a0784a1e87e690a710cc74383708edf214c15d942b0322062c1b5887d02021dbca7280088edf1dbc2094853a856064405782a90d6e0e54672884b0d9e1dac417853c86230e6c188464191a6056c0aa8f96821b190408689ea84ef0ef4a938276800317a40004843908605540ae8ec490873fa40a88ed88aa3154480581511e0515460aa815d1d910e4e28083170ae90e161c2832307260ae21c2c389070a0a7a0e1c551038518eea6383170b91167e31d859e8ebf1c9400a865f0ebd1ec62e687b0907b0c7418c85b29077243427d4839863a13ea41ac509013e0c4a418c31f0a011c3e28d83210865027e04f870e8fdf0da43f78146905715ac28781a28b27194c9f48df72876164c42241478ad21bdc31583690b6e051a413c82714be194c55d4827819e1944533481782b63b62409c61b089d200e3ff83eb1e21084e0e88213293a3b8a3ffc3250ff60fd41f48f048ff70fe41fb8826898b0d7426247f986460c642f84325864a54a41fd83f121e91fd625881248fe712fc26090268fe34a3c94b47ef8ad2543a3f4c13114151f8e697832106362fd23eec3872b311c3e315912d0e1d1f4616a8c38898b4a5417c403d807a13145b842c9819e4cfc16447c5911a4f8a3e1c2370152024c21588f48a6f16542878545091a14da3d5c1010e41012638e80488f3f1aac8bd479b854e1e5e18e86a68e1b1c3415782ab09bd1d763ae84df054e18923c2c31709e91dbe31687208ebf43c43ae862504aa1a0426f475d85460ab4191474fa92615d23a4d0ed2a0643923a3c33d06320d12399c2210fc50d561aa86510825161615282a308c9154618e8518837306e446e4187831a277a0a3c62b030d04f62328a530b2a290203bc07702fa16545a0814702722c14005813c828f051c0bec0af09e5051e2ca8b4115be49b4425876b2a2501de03b841506ba15a436d814705f205f40c68625001611920bec18d0aa204e427a414786ba15a436d83890f4e45d48b68185279a04ac35b817d09f206340a3417d831a189203bc58502fa0d741c480770e660e7a03bc2bb0f4e01dc3d4417d857622e42b4824f15b60e6c005907902fa293a2c2c7dd0b0a1cce09895611bee1d94334959a8b0b0d743af91650d7a2bf229bc5370b091cc61ca9580882b10543988191138d1cc64eb87310ad210542ca89d50db60c644e089c500160c844d34731863a270a397d36f279118be1cc836b05761f9c17045cb8b960b8204cc4650c5e18b41b188ab086500162b487af22ae1c8441980990206042c002472b8b424d6a38ac7151f3a055c767471582a2053476043a9875205740ad8eb28e27033c2f84711817a11da386c457055a11920ccc62b0e41061e1b4870f0e42455c419802d22ea06640c2893d030d1c2643d88e30cde19dc8a441ffa07607fc76d4707838a513a382c33725ed1bee31684de8d87159c0c244e5882645bc1aa4443883620d2000c2f10d0a1394361800110561e0c2214015802a4b6a141c015050502be00a80ae8c47005431146e5802a52ea35dc0151c391aa600a94ec8d3f0054705467f802a490231ac0151179189600a8adc8c3f00545cf447b802a11ea309c0151941141600a85048be300545af45c9802a27f22d9c015175d15e600a8c148aef00546044575802a2fea2b7c0151861157600a8c328ab7005463e4559802a30922a8c015167d151e00a8c808a7b005465f4523802a330228dc01518d1146600a8c3e8a2b005447e450b802a2bc2284c01517a9141e00a8be48a0700545f44501802a2efa27fc01517d913ee00a8bee89eb005458144f3802a2d12278c0151665138e00a8b2a89bf005458944af802a2ce2242c015113511e600a8ac288e7005453a4471802a298a232c01514a1116e00a8a8488af005454a4433802a2b2220ac01513a5104e00a8a3a87b7005450c43ab802a27c21bec01515950dc600a89ba86c70054556435f802a32c21aac01514550d1600a8c1c867b005462a4339802a2ada198c01513cd0cb600a8b8c864700545b64313802a2f7a183c015190d0ae600a8c6a8563005465142a9802a331214fc0151741095600a8b4684a70054644424d802a31da125c01512b508ee00a8c6e838700545e641b3802a2dea064c3950ad20cc4422876519ca061435b82548183215c06081b30192241c1e040c98192075411641b3a9a603040d9826703aa1ec42e184728193037c34f40c181b61a7a03ac01518d201d40e1850f18c901d600a80c1188231a40648c6518ae0f24237824b0262093424080e301d6094c11d8f0300ea2a5a129cf9107ba239c2fb85f1203e4084332901c849b43cc7c890108497030462084f309fa0324632423b802a31a462b823b16de138c16a8b15189a1204278423b802a315c6348567031a283c0608c4108de08ec632832d079213f4098824b21e6402c2408143189a1a7c1a48b14849700546348c65018231041e4846f0b0e162487e423b802a31a40c68a0f0192141c2c38c5f01da0254a91875722ea45b49108bfd03aa1b9463641dba64e099a064c01518d2032462f848d0ad631b462b823b0ca2217427540c9802a03046208c690ad6063424d8501141e042c064824b0062) (ReplayFast.packedGroup 6 0x9361c4957b0f8e55fc3d3917501fe120407f8c79105e20ac63a41c3849e03fe12983190aee0e74126916f0366070c190800b01fd0bce422876527ce3394a2b945f0c9a031c17991bf073615da235c1b7032230ea0dbc1b7032230dc3e88b64836f16540db8191176906de0c3871d0a8a52543ab875b22ea1f4c0db93a708d60dec04e869903221a4462183172802515ca2f8577187a031c09586cd03c6143c32b919c836f061c0c881b683f30e7418e81af831e16545e48bb5049e16549b4875722da51bc5e3418f8b2a501c9de85370052063c57381af1769063ea0381870a6e00a418e87311879059e18e8bd0805300a40c381f91916063c621825302ce06d20c7c029030e063c12941f984a616545e8831d0a9d00a66428253099a322c2ca8bd10c3a31fc27b81f90d2200a4302461d84a616545e894f70c0b0c7462144cd84a613340c88c42899b32142668b232ac20c743b28d5d17a113363169439099a20ca2a7c18f1885122e292958e88e715ac3bb43db863e0c6c5d242f9a9523f22165c2cb064220c2165c457063a11ca127c18d030d06de5848c39069230da0dac3190aed061e1ed81870322280a0c3ca1d063215dc509916f063a277c19089ed001626c20b7c38706ba061c0b7839e830f21ac45683870f4e1ea48ba8b1b0ace0b2a0b7c86b055e291c1538ad502de211418c85770a9e2c8a0b7c86b06ba1d648bc948b02de34ec94c943920c62b9c08080951632188434882e5036a06dc2a18481089e0f0c289852682cf00c40b3824f1a5a4b0c18e818705f22b9c03b8b2285f3063426a89ec849f1e9c8ba9561031a285a0b3c3872af60c740b387650f52558417c8b1f17960b7c5504167870e0c74abd8167163e35745e5416786ba1d640b7814d064204048bc943925321bd41c38d57063a55ecab0856322ea093c3d3839f0cd237dc5918d5d14da1d6437f8d9902ce2f145a58513091515de2bb8bf30c0a30322bbc1910aed181618e8ba7064229f42b485770b2a302c1ae83892af61b6c57c8b5706e606c46c591eb0c4202548ab86048c2719dc8a641cb8782416c1df416782ce072c6688bce8c0b06344fb45e18ffa17440119203084e0f022d3c1f31a4a35022c0d195068915862cd859284fb01a47a441a18ac212249e4827d108a211c39a87370341154e1ae836709bd0c9619287ff0ff6200c7814503a3ae0f8224ec12f0262304a23cc19100690dc614a8787053107060ce8dfa82bf0db47b140998382142a01ac03502be026435b86cf06e2140c27d92ed270d0dc60c5831f06e20df4398847882bf07541cc818b013200d4a59841309f604246a887570eb61b2436686cf10ae45d43aa852304a6354c09884fd018e057c14a8073283a0d3a138c23504e10eee870866721c50c4e2a280ae84fb380c9e4409981321c0c0f181e127ee0e6c0c58035032202bc13e83ab0776142c933823506da169c07180df01b60c4c38b88e904c61424012804108da223440443bb89fe07042a984fa84fb064405780990e064fdc13e849d0775154e2f0943887774fdc1dd8d510eae1d8441f87af0f46095224ec191015e078c0f080350736499c11a836d0b4e038c06f80db0e2e23a48cc82630c4200940208109111a2024390835f08da184a13ec19101324fdc0c5827c87770c7c219427d863e0dc204cc39b031600d404c83a503220cdc184830b03aa09f41dd442b89e61054285825523aa0e543a943bb82560dc42398d510eae45d4a2f837c84fb0e6c04c803504f90b4643182c5028109f61d2833706160644095864d063e102a13dcdf704a9070631684fe813307040de83a3013109961329587155d0996316862b149106f61cd93948133064405781c1031600d40de801304ca0264168827d03aa0c7c13d427d832202bc01a839b0316070414a80df04fa0b0e68e822484fb192413d90851fae1a7c76e427b886611941b88d7706c50706146826c813306f400980b70096099401a839b001a026414a880d03c609ec8d181c084f720340c580350072064405780ed08fe06fc8aa8774837f10cc23283712a1a11ca04cc1bd002609940c880af0c9a062c01a80e301be0a4c186812b1a3a0894939855302460ec41dd93550d6a06fc04c837111e6102a132c191015e19341cd818b006a08d42d38033001a46643028621018e50ec372883b055106f61cd818b006a06f41a382c30582047c00f852b01a60a543cc880d03c6099413d803311d109ee0c880af05a21274072808304f6024c215827c893b192434f871484f702bc13d427d89e61054a63827d095d09ee18f843306e235dc18f836284cb064405786e325e21604132827b01ca024c215865885a313fc2858835075509ee3ba8715086611943198362837b06f40c880af0c9a0e6c0c5803506120c2c0ea8293051a04ac3258353001a0094433840b05a21a44371827b01ca1dd41b8810910a5102e6fb84fa84f71a442c0840b09e61054a3f850a806b0e6c1b582bb03164b140c880af0fce040424e86ad285609ec0f0861d051a204434882dd0dc6214c3ba80e5006a012c91186c5001a1acc925461d893a1ab40f087e70e3250ac15d836b07361a4c44794710082012c317449d832202bc962818b026a1874182876f09e6105424e82549023078415d82e1286e204230ec7e7258a0aec1b5839b268a))))) (q (q (q (ReplayFast.packedGroup 6 0x34749a9877903e20c0405f824a811f175402283c5091e009412b887504b60bb444684c70495022e2ff92a307fa02240d480ed087a0862013c089008a519495183fd07fe009c2ff81a900de0754056815f01160a3414880d681171754022802525460ff404480ad02be0f1401381d50bfe06a403780ed0b1e097c3b68173011610a4059408b87fa51942ff81a901da0f140ea83ff00de052406281170116023c8be817882e70ff4076946500de09ac0b980c501161a4c8be833502f249ec90182e282f30cac0c94173816605ec08b84e10d45057e2ff81a9089a03b206bc0ed017e011406b824a817f01142ea802505b205cc0e3811f04b6237a056d2a301120ff42ff81a901da057c01285d5008a176ca3292a3017e0a4414683ff0bfe06a4037824b05b2071c12d88df015a047a0afc025008a176ca3292a3004e075405f834d02be05e497784dd0c7905e6951808907fa17fc0d480ec82bf01142ed94652546009c04481d5017e0a4414683fd0bfe06a403780d7804a03b48e3813f06a6007412d8178817f0ff4053408f803e02dc09f808d078a49ec1254089808a4a8c1fe85db01120a4c04780a78e12238c1bd83ba811f17fc79580bf272e0224145828f004a0114a3285d50bfe03dc295808f038e0974462408f857a0b649f64089804a0114a3292a304a602fc9cb815f087617542ed80270112035c82e83ff0bfe0934a24808f05b606c4053825d0c7e244c249853f06561c9446b42db804a0114a3292a3272e10ec26d905d07fe17fc0d48d1d0d5e0b6c23a859e85b7092c090818d0ebd094e2ff8f2a82bf175495180bf272e022406b83fd07fe17fc795905d0bfe036c093c81520d2113c27584270da1035e82e83ff0bfe3cac3678868811341742ff808902763caa044c04528ca02fc82e82ff01ae0bec0f89397004a4a8c1fe83ff00de176c00f808f111a022468e82db0ddd03de26e84e1089102260448e010ae60db499d85430325035e02285d5004a03d4187808f111a0b6409381c6817f0094022946525460ffc2ed815f017e12dc06b838d061d035e05f804528ca4a8c1fe83ff0baa17fc0d480d705260a3c14582d9038e14ac07b8573035e094c11840d780de0094022946502be02fc25b92a307fe176c06b838d8bfe01bc1f2809109b61bba05fd2a307fe17fc0d4824b004a01142ff81a925460ffc1d6815f07fa176c25e838d017e09321c6d46500de007c0998091091a4b5a05fd4650bfe01bc295829307ca03f427080bf0a7e185c384415f804a0114a3292a307fe17fc0d485410a9a12d40af852b051e0a2c12580fb03260d4c1b6836b1a39057e2ff81a925460ffc25a854109661534292824b20ba0114a3285ff0baa1b0417f81f103261a3c850802102be071a17fc28f05fe41721bdc8e30cd619c4873432b8bfe01bc427427780fa01e400f41f98a560a62024c0af06f6012405781f909061204189837b04ed0c963298a2e860f004c00c808285e700cc83341b7836e2842142cc532792319a129c6750cde40ac0aa913c846323940ae81511ffd06be0d7815d11f505664678231029e0564765424f82620ad2126c01d0032035a11dc0b50475092e0da83a8847747ac13042319f8a3e640a98ebc83f302bc38e88510e460c4c1bd91b7274e4814ab38de3123a4d7c008800f277203b20e1cfff202219bc81041b7821631820dac14d02aa054475f41b3868208d402341af9e120554765418f8a6a125444b801e830f0f24014417189f604241c6812f0b7e4b4a0b7c41f04cd059e34e87c08273108409c40cd819a115a09cc3250051046641e8392819b0c6422d40cb8ad2194c9f49263054621243c6832a809b0e841d18352806b15241b4875922f2128c0b894390a6a0a12014c029006a310c0148035027215dc1c780cd187a1af4065804d1875032e01a80290195033601480350232032e06680cb1881046601a8029187615a409c85770232061c0b387bd1881059e01a80291876146408c882b090206da09cc0350052146408c80cb18821c742ca80cd113e1d5c8ba945f02564e1c2358c3d09021b3c2878472819b00a401a818f0a31032e08c818706d200d4014892518724f248b98651108a03340658df70e7e18b42904035832200d42bb838d015e0c1c08c818704a61fbc2b49261027208ec3de87650a8e133c2ad40358232061c0578307049600d40d9856104a504660c680290316146207fc48d264d00a60b7802916fe0a9c63d83e302321ca48d0878f19162c8c11880a68053059c014816f18e603fc63d8349049d00a60b780ff035e322c240882b005106be1c3957b02cf05bc591816f02ce04540da416f81fe070c12681af02de07e459041af836a06bc0e1835b071253548de87a7073e0abc3a58136835f070c1ad85690db606bc1c480ff16e6051c0fc8b7c835f0bcc0d7824d03860d6c1c486f70ca251bc2b2870b108a212c36d8d570ed645cc6fb80c7019a032c0958521099a4e1c5bc44cd8a6e291c58f94af099914de31381371906133609c8576835f070c1ad86f707120bcca3788451aae159436d8651049a45cc6fb80cd019604ac29080ff073a0c6418e8577035e2f3c36784f916f90bce12681c306b600c458d80bd0ad20c6419d86db0aee2dd4313881b05e631e4a458bc6849b09340e18941071255ec07f81f918e1) (ReplayFast.packedGroup 6 0x1fe22a2c12f0ae914de35d85568a4b003c81a4149815e01d4154835f029202bc18c83210ade45bc219800b0c3d052605781488a470ae418c855c894b03942524041a3ce4a6a01dc8df023e010401d87048a4351bc3a7451d89f60c5c2ae451b844a08b402093f087770eec1c945198b9a2472288d3970f62099a283c4951bf9141614184b38cbe12ca27ecef7219a0d4c86b44e78e4a1c341aa44e5a54623e41f0447588ea139472882d919d113961a9808f19e111d623a8cec89c30e543f74383870e0e0a26ec94d13d109ae097826a89b7062c19844d18faa064a267c471063e1a9a266c23901b209b20a3c395028d0f6e7af81f0815b082c343408b815a022a0e3c1c707b513262a1933a839f073c9588392898707f4104903c8897112c33e44b587f65222259c01521e112c60978bf8894746f420a407780ee2d0a24bc32106322a0a216c5a1085a005c1f0449389ce1b7409c448b8692329223dc10b0fb911d672682c91cd111cea2e86b121d511ae2358f1288df402c80882ff1d9911ae17f910088cf1c74a5c446386b654ca22dc56b236a22bc6fe444d901e0c8418c89ac885b168c1db842c80bb017403a444586b60d6420a4441a58a064a214c35f22de0aa216fc4fb05be0df20ddc3730375104e34f86490eba43b21aac6490d3e43b2198c19306621724097841306aa37da198c4e508f20cc21a2c14d025e10a40578441088a16cc1a281790ab91116390862d09ea18843158579017a33443ab91752686110e2c085f0888304bc2b744398d1611da214c12f0b91108609a841f815e15bc30f812f0e9a0aa21e9d23311810eae05783d3083e13fc2d983ab19b21d5c8ba92610c45107e05783d30c760ff618b856e87a7156418b8506862704e42c583d307fa0c4c195913a882319d430943fd9e0e43f4885858705b244121fdc33526010fe680384c121910dde1fc8f82857f0ddc35c84c3097e40220b3c2bf02cd0f6e1ed8a7b062e29aa1fccf7b09823d3a1fac3f507f23e141768f7e87f3023c1808f7a87eb3e0c7be82fb1f110f4e78b8f1906023c1a1d4d17b2a72147a1c7c68d091615ac224952684f30124473417782ee3bcc18990bc82ef0bb41a98ef0817f043c76a80bf02ba411a0bacfa5073d043e05f904702aa056c7f18fa300be471405f904702b63e8c0aa8fe301ea09e420d904907ea100c82185dd071e1edc3ef83a9093649340bb817500be00e4087926f25821ee440587e5003e03ac0e882eb05760b842e884c72676413430a83d320a2179c2c886832536224c2d3438f87ea03ac0e88279071e115406f8f5487ef015422a83bb07190fd625d816884f302fc823827920860bb41f942818ad647ba13cc3f3017e411c047930f2091052e2458dfc817f02fc20880bf04f2412420c8ed502a2055c7f18fa30962052c28895768297074407686711bc6412a05fc279209202fc76a832b20860fd405f827920923b5416481d10656410c3bf8dbf050210e422084d102963e8c2c38954850302fc76a9383050102fe13c904901d602fc0e843f589ae3f8a05fc2fb208600e403180bf01050fce07581d087771f2c1dd43f1801e0f0a140c14b1f4509e6374905284eb0a0413a827904e63fda13acf4b04ea3d42140cff120060a047a643ef85760dcc19d8235088a4d0c1cd801b04c50fae9a983eb05c50fb6389834487d703e470c43e986d20d9c20a43e79aea18d42c9825487c7148ca89829e87a717d401141838682527c0c141cb8072072a1e8cf371e76130479243338a820cca1e7c37304d10f2e29580e08793430484881f520b10f1624692871a3d0eee1f3847a87530f9c282439f87ce0f4a1c9c3e707a10e3e1f39234871b0f9c1e740298c0600a21bdc46f00510d4e1fb8028869b13f4014432b87e600a2189c3f100510c061f7802885ff0fb401442fb87d600a2176c3e900510b6e1e5802885b30fec01442c987f200a2047c3f5005101be047806e85270dcc443428b8576546a000c1f7000109ae2b382c882d303ac0b4425f8a9a1c7a12dc5af0a95095e2e3844284a70c4caa742458b2a02ba0c4c3910311090615182448433024431841f1833a37aa0e3c321063a0c64534417b966e32e462d87c7194d05e63978d5082e7171c13f4019803216b20afc4670a3a118a0a4c4ff015e0c7428d40d7863a142a062d17523aa488427a40bfa546089a05dd2a1091a23aa05bc26d23f60c2419b88ee81671c7405740ad8bca130425f9004811f1fcc80e84c92271022e7fd85e50986431a044c54304ce425c227406fa01a43fc2619108808b03d442d813e804f01142ea802500de17fca3292a303520ff4044802720ba03b404783c50116095c43a80b904b600cc44682c1061654ec0c980a507c9022e047808b004a0114a3292a307fa02242ff81a901da009c82e8d1d015a062c357823f018902b60138d1d0baa01140478089004a4a8c1e283fd28ca17fc0d480ed20ba01bc93a848d015a007c059808d02f2064c932853e815b04ec08b408f804a0114a3292a307fa02242ff81a901da009c82e806f0bb602ec05e80b7089a34740538f530d5e023c24a83e4811f05e4977408b804a0114a3292a307fa02242ea85ff035203b4013905d07fe01bc010808b011e02ec05e80ab016e112c68e8241092e14fc3578178811f01142ea83c5011e)) (q (ReplayFast.packedGroup 6 0x405b80df1bd20db405c80e5120e0cec03e8145006e01341a38341047247b437186dd083e0fac20581f110e60d142f6929704ea0c6c2f8404d816e05140c583310002037c6f4836d01720394134804d074a0cfc20f8d8319ba0b34422832d27920a7a026c001016e03949878145004a062c19880df1bd202e419d86e90dba013420f82bd1aba4c5c3b284ed0a4102e605b80e5000202e41b68f57072e1b7413691fb028a098a05cc001016e039448380df00fa064c1bc881f044a1334134407d816e088c306800100fa03341b6818b06620394138841f08ee0e4203ec4cd10b2064c1b684ac800302dc690800100fa02e405f80d503163d5c23c8397258a0cdc22383090256192c2a780150cbe1b647ef907c81ab02dc00080bf00fa02bc06a84390ebd035605b8001017e01f406a813b0d9e038c295950681ab02fc05c80b7015e3ea406a83350736104c88b819281ab02dc00080bf0c1a148c07180df0e6502fe06680b9016e348406f818b096a0e8405f86912b0902fe198841f07423a1c08081cc817302e4057818b0e4902e636e80010c1202dc30680b904da064c1cb83090a460b04010827701be039448140b9868a02dc37486dd066234843718099017202bc05f817d05460ab403a839901e60aa205fc0b71a421b7437486e301320cc405c80bf068a035405181f70e42040408482e50a1507de05b8d210dba1ba43718099066202e41a2866904f503567f68fe0817f0cc4057856f09ea0acc4358575068a0e64079855c817302bc18a856f09ea18b43d586408133017c0a191c505ca0f141d5400181720cc400080b7015e026406a86e9017e02dc69081f70cea0fca0fbc585066202dc69080af03ee170c39595090c8a184430c841d27de0744151829f0cde451a0fbc331015e130c836843302b61c8206acd21015e03ac06a81d10cea19bc83d950920f9035605780bf841210cc23280a3848e09248ab4099815e02642e1872b0c22106c05b4099816e348405f8001015e028c1b181f71bca423437186dd21120b3c04c836b0a8a553471082e511be037c98b92b51eca0c541f640a3816e348405f80b9066202bc87690870dc61b740fb90e9014610cc232837d0b821a142f482f106d21cfc2cd864f0fb102e60c580018cfe02dc00086cd0b8e02e2000c0b701aa4c3c690870d017e02bc00083630e4a56aa06ac0af0b861cac05cc41b0c21000687690870146430c37486e321b243a425f8000816f02bc05b8193017203541268fd7269a3a0c273424d816e02e406a80af0e1e083c232886b08ad035605c80b701aa0c9a112c385050602bc38786010c42198c19185d30571035605b824d0736134495591a8817302dc0c9824d0c1a03541bc80b9099a09a42a580d5016e064c05c8379049a18342668269278202bc3928d83044a0c8c15c874d0ca6054478f4225815e1c943cb86810181066e057872509661e6c08240d5816e0354071c0af0ebd035612682250c12183c30680b70736096c0cd854701aa0d3c07180db103a186c2ec91e4849b02dc06641a5828614dc0b8c6e9046104a68178ecf0dd2057480f40b7815e062c12680b708f20d1409482a9049a02dc23c818b06620d14094855d02e21ba437183a3062e13ec09a82550c5a1c8408082d705c6092c485829482e347b40b8412983160cc4079c0af072a4aeca2f86430eca1dac8bc884b06be1ebc09440b783160cc40d280f30dba0c34095854d090a1ab42a7826d049a0c241d186e902121c8431082c3016e3f5a161c34b058612f401d851a85870d2c19882c3007611c22a7c4fb0e9a1a9a238c10908e21c84310867504d203a475e454d815e1532238c1090e42188433a815d04d203a47e240f3815e4b1419480f3037e146c00a865f1fba055c78f41a583160cc420f8471090a06941f38558890b0894107840a88e3107c19883450722107c6ae876508e2517c14f4471883e35743b2919528be015a1c8c331068a14742b4874d07221a9a205c4850a9e11c21d0c4b3002a0acc1a28317081509360c5833107320e5c1d080f3083e09342ab8559853e17c431292610ec61eba2abc33107ce06940ca82250a9f15841be454d85521d3430f424d81e6093423885f127820c5c353424d802a197c166824d27320d1481842a3815e05f4151861e8a974aaca694547815e4e7ca198619103a03321b1c0af086618ac31683632b121192159c4f5054617c2107c2b3041e02fa159c2150565083e0fb820f1dbd151636e86e31b390e463a98945072217c20fece2d217a15140fe908e8a8b42f41048215042e0744780843f21e9148e36494d68a431aec1f1d45f07c5141627d92610b6510e66678829295d0b9e31080030b861db414c80ed087e0b9a16fc7450c4210e2150d19500ad0306060832106f90306066805705420a7c0a480c110d60952060c0af018208d405e919110710a860a480cd06420df41508255063a13ec16f843706610a86150814882ef05dc77a82ff217d0b6677990cb05b205dca8090cc864f02bc3928504819b03342a282b90c861d1a066c149064e1d1c15782a7055a148c06687f90a422114425876b0a8e08d42a58859036204622a5c33110820dcc08c45479caa13d2193c7470cfe052429181190a42212c426876b0e7a0c9ca9992610ae90c9e193855306d206c419885711002) (q (ReplayFast.packedGroup 6 0x45ec000415f8ad600020a4c513000104fe2878000826b143400041298a82000208dc517000104662418000820f1204000410588fa0002081c58d000103ce2c5800081e3160c00040e38afe000206bc57d000103562a18000819b09e427740cb8e92104448b9128818b0394060c0010bf2150c4498813004102fe2fb81a8817300042b5868d0dba02ea05bd14522660bb488a40b19e3e19bc78740af83220002051c4530bc60eea043ce5b000101f614a88650535015e0c6800080774b340ae95b0803b1624000401580c63d22006c5870001002e14b827d052900260008589000b000409c846906250006004818b066200240058479000202bc00283fd09fd0016004800b08f2000400282890a39002e000800d053e1a9c00580b90661003600680af08510036004818b066200040028243001a00240c583311aa21d5c8ba916d016d003628a859309f5002e0c58009819a05240008005015e002415c8501032605841bc800b046a0e6c95d91bd0faa097c00681e3106618fc078400b820a0026000819b01820334000800529aa0b2a000c00900160c9c00280010362365c07280148013002400580050002007496282bb072e4dcc82b86df0dae1b243668d4d07b64adc997833b01d204e200ec18b00760cc2004c00b000a04ac0c5854d066235743b283e30076002400e800506e602bc15d888f037651c40dc4015801200141b980af04ce1c142e588dc80130074005800506e6000405e8009232206c41a080151b2e062c1d282770662236c91987110dae50ac20f40158012001405780cd0e4a10dc220400980160c9c00a812b03160cc400280bd0676002401dc00b000a107c6ae87650e36110a004c00b000a0dcc15d83971ebe3d8c2a680d91aba102c3b2878b001216fc14f8057054a062200ac18b000a00ec1a3834104723d7c33d80148077062c00280bd06760dcc13180250d5e0056005865f002a002c1988001083e0d142059003042e409200ec00b000a0dcc0008011002e00740b2823701520bcc8c8802500761abc0c581e9027e0cc432f8015083e0d1420590031fee0804812403b800a08dc054919100160c9a01bc0df210900a605887c28017001409a8037000b001401d847900160d141988029015e16fc35481850eca1dac8bc884b28720d7c9e482a88077064c005c00b015e00ec0c580748077062c2a9800b067a00a42db82b88053002c057802903161bec03a4029815e0014005802900ea0d7c23c83450c860aa2014c005001618b426f84f108f20d143218254800b038c01480af0076187c14f84db06ce18b4002403b8052062c19883650ef600ec2cd8056807702bc20f82a90a9a0e5c09880cb0d9e14f2014c62509e218d400584df015e13cc16a9195019e195427187650ed2062c3ac91790e720cc41f48d511a76418c66893670a161a440808103020e12bc85084f5075a0dec135815f010e0b6c393400b873a033406080290e1a1d74156800b01ad00a6057839d0e4a0d541ce80af0e4a05242a980c1019a1d7c014803b0c5a459427840298002439487886510cd6435423f862900520ce2026c66b21e100ee0578725234a46b487640018146062c03e803b075600040268549015e13fc19884fb0a0a046c1a18764809b02bc03e84ff0662142427084fa800300ec1a28331021201346a887210eae1d8441f862b22ea0004a2f82b0809b00ec05783fc80030cc4084803b0002013410f87210f5e1884ac48784814700ec08c807d8076033401d804d031601f4198842108ee0b7c04a888880fb0004026821f00760dac1e98221014656140b8807d020200ec0c58331017e1c84668862d018a1d5a05fc001009a087c1b580a32b0a553403e810100760f4c0be82a303160cc41b2803b015e15bc000804d043e088437482a910860bd4123875702d5028e03e81010076062c1a283310002013410f836b07a61a4474386e30c6e0a8c803407d8002013410f803b06d60f4c1108099039900ee0268001007601f410f82bb06d60b8437192c480fb00ec000804d043e064c1ba860f051500ee01d804d000207540cd403b809a062c1988397000207542f9860d033a0884057807d0dd21b7405184ff0552153430f8361019604ac0da84f30d8e0c2c1a3803a814701340c5833100020754051829f0d4e02e60bc832c81470cc40268001043e028ca8888450eca02de9f482a081470cc41f381950ac2095412084fa80fb013400081d5096601f4095804d03160ca400081d505460cc4000804d043e02bc32f80150856028c83e407d809a3d5c00081d50d8e197c00a86e1206205548a2404d800217cc026807d08f256340f68e5d031602dc00c87e10be63974ac68098816f4b1436e942a80fb013400085f30ee607ac6f991b503de0e64007806b00fa4d340c580b9016e47b437486dd09da1aec0d28843025219a4124827a817302bc2e1857b0c8902de00085f303de01f40358773015e00640df809926720aac1a2842a81331ba4125407d800217cc0f7800f1be607ac02680af06da04d493388e9294a02f40d3404d85960c9c0578725006e1c3400085f3032638a41ba867f02ce0aec1cd85c5038100de08a80cc800301f405c867f0316000405b80df1bd20db405c80e500fa00dc133826306820e9437486e31b060a4c04c84cf068a09d201bc18b0662) (ReplayFast.packedGroup 6 0x205494b802280cf00140af88f7091a004c0d281bb00620b4c2248161002e1b5c04380bf014d004e003815f00ae001401c804b002623dc041803100ca4794113406582be23dc01c81e903c6223c8e24013800a00e402b804b078604942d08022800f015c00280390026001c025c48d01f1001e002803900c2020c00381d5002647140ec8023a5ca066a009c00500720184041800703aa0764169815f034a035406980df003e00c424a86a30892109c97280870336008c0c883c30b4a0044146829100f9004600b80a6800f00140af8017000e06940728011091a4a8c274401182be00e41e193b70b42205497284e8800f001401c806100ae001c09280f90336139446c4007800a00e4030808302be123442a84e903ba4b92002c017000e03b401f8057000a0f0c3ca85a102720f84a34806d04950016002804b2a02019400b800701da00fc00883b700ce371c1a680130bda45548d3865f069e20348278143057e19d4235401380ce005c003834d000a012ca808065002603b401f8011076e371c0d880bd012a015c04b8069053217cc30881d5028604c4237406986de55843b287591a760a9c5c74013802e001c076803f002202f40094011802240d409c4013802e001c0768dc70362001404a8057015e01a40098067002e0014a80837b030d01a603a8b0d1146281a033c017000e03b46e381b1000a025402b80af00ce319c03a8a0b18a61cbc69d4067800a005c00380ed007e012c81a80bd2a0201941568077063a2bba032c01702ee0b62025c017000e03b40028dc7002704e492a80a6800b005c00380ed02be123405c8031000a11d49778010800f005c05780db000e01a4025801123ba0f540af803100260ee48f7806701220c3c44786a1004e071a009c00707aa0ba42d083c304c201a48ee84d30b523b5c00b80a7030a191411a81ad047500262f78022800f005c09c85c70012001c00983c3251e0292009c01701b604e400480070026033403280a50b8e050c1a887030be6075430840658252036c00b81390012001c00980cd0bde03a4032814324ee05041a8839b060a124414b84b9047a008a074c017001202960d782ed0aa100ae15a80b6802704e42e383c102e6004c947813306a60bb475d814f1d91001e00b81390b8e036c0af802b025205ac0d1848d0bde01940ce804b0a7e024400380a500260ee494884a7060a0862052c15f0252123429f809100ca223c2f0830f032100ae00b81390b8e036c90383c3019a09840af92070376171c1e184d30dba13b494887ed11e21c0a004c0db002e00247848ef5014a04e4074802b240d03a60748017014a02e409c40e9802e029409c80e902e6171c1e0928f0132002478b40e9802e029409c80091dea3c2406d802b805603362f680d5002e4aac22784270cb102960048ef5002e3c2476b802b8cde3c52004c009059200ac0348ed7002e477427e866f226d019e2fd80a48013036c015806900963b5c00b8e4f21964474334911b0b9a00240ac804304fe0f0c21d819307a9002600b911b1c9e036c034804b07aa06a407b80088057015c00b80cd05fe00ac84c8067035e055c0748fc48057036c00b80cd05fe03ac2ef81d10272171c02b81c90a524484015806501e6055c7e240f3824a05ac93b402b88de0564015937f0b82447a075c0170272033417f80db01d6005c06682ff09a647947268e4f0876064c07984490e86124409940f3802e038c89140eb802e479406a90cb2236113c334842728ee4472066c01721e6033423590bf02724aac337910281d3049406bd277008a05aa066d0bf002e19d4879401980c24c8a00bc119002e041c075800d01e605ccad9401783e2015c07580d7001a087c09480e9020e046495180cd24aa3a6c7d3848d002e003c0ca920d003214fc8f2847300060cec6e9822904c9033606b80f3043e04a408381190402088400180cd07c20f7400b80ff091a501437c853e844308941008220844b08048a6421f8232041c10f83bc8443454c33690ec843f469407985c70402046410f84052299087e8d280f30b8e080408c821f0cda1014876421fa34a03cc2e38201023210148a942018402199433990f08403453c33490e483ef51a412541f182320034075800483db0c8401e4183869a408a050c3350305002605080090dba07b40b5920683db02840f692f521660024947809883db028468f8008835744648658f831a524262050c0f3003a0284008413382660562050c0cd25c9002644e8008812f0d340d581868023004429291dc8023025c2cb8031091a057c09484750a7e10b41e0827f001e004204bd207077a025c1df85a1014204e20c3c34d030e43ca0f5c427074d06b619a8502802304a40ca8475002206b20f4c0d502ca465a07fc15f01fd078e0d182f70149009e1168027045d07361eb945281ff04a407f41cb920243320e0c1c10396447418090f68397023c17d9102838344dc88382ed224d00062838000837f132400041bb8fb600020dcc45b000106c6233800083530e3c00041a5839600020d1d5910001052e0a58000833737f40004195866600020c9c281000106461d4800081130224000418d8f3e00020c5c51f000106263f58000830b20ac000417d83460002064c0c90001027604e8000814b029400041718d1a00020b5c2b70001059e29d800082c3)))) (q (q (ReplayFast.packedGroup 6 0x2d469280370806191a01bc09f03e602f40b783af0c7e0f342ff8037053102d604f840d015304d493a801d0405027e006800480c7018c832409d842640cc105867703fd02660b18880809b435402690e4812f016c02c8ff081270fe486f406f80f20c944f0405d8262306a00acc59162e28441a48c4e8013017400a931f001a0024057860f002e02cc12281b127b6048c03780931f7a19d47e64093882e0c84086404b8096021a037c00d228200240ae841b1e39017600a931f001a0024057860f0c9a025c02b805d00de0c84132914102aa05740ad902f1e3a3f6403d804480bb0174049807480df003402b80090c1e005432f931f0c9a01ba04bc00d0012183c05780150cbe4c7c32686dd012e015c037c06f06420992037c06f013237dc09584ed02a205549878f128133026451e8cb509162d2204cc321157626fc52a809f156101be0378099195e28e46618c9f013e2d0a04cd5610eca0c848bc8acd287226fa04bc64d00ba01d402b809387d21cfc499406f9bee04ac098849709f21e9200ac0150cbd00ce212856708be1a6c3e44015801a17b404e803300de069c02b8015012602d4ad992230075024e11a800d0012183c05d4015846a17b404e800d001200cc0378097034e183c05d823500ae0034004860f0bda02d405480db002a52840918837013201b4a17888f07c9005606d80b501c61b8c36e823500ae0034004860b0c1e17b43b885db052a0cfca97922301f213ac00a406f8bda02740d3800d0012183c03f80e50bda099c049814500de196a019c00d0012106c019800d002e02fc060815f092605c2060c00d0012005c2f6809d00660ed409480570c16067406c86dd0dc6039c9a980210cbe09bc26a8143035e038c06094190f5a368a073c18b0252015c08f8163058a0084071941881b30034ad9800d001217b40948017020614cc32f860b033a131c06c881b209e1bb206cc00d002e015c0b380cd801a00ea05fc00d08020022019c00d001217b404e81a70c16183c248848f004208e405d80bf0065030624e846d026232bc5148147195902fe29a800d092202e424684ab0cbe092c0de81428177099c1e7948e8173039406f8232816f039403f80a58796077a04bc00d002e226405a8510804f009c09c401587ca00540fb409384ce4d0ca50406f84720f3a01ac00d02f9004688c90f50982404a006c06f003a00340a4801124721734065401180de0074006803502360042037c149258e095c00e806f0fc100d609f8149023600d2037c13f251e046c0a4879500dd01f64848f0880f3194432a89e880ef057c09a810280df0524269801d001a01bc115928f02860c143fe86ea80df135c99b801d002301dc008806f05fe3c6203bd12921fa0cac787406f85f60042034c04900e900f617182e506e6348201ac3df07ba16841f84007883200e491c93b7003a001a00cc15b1f95004688582c91e0d001e8d285c7044100160028007113a00e41e091a50021001e00c80e300121bc4003801901c6005c00280e520d200f401c93b70b9a14cc2988057015e002437980d90d4a1aac31c861906fe0bf441240078032038c0048017000a001c98a80df028601a40e0806f0d121b5414c803480df00243784069800a0064071801701ca41a40048068807b001401c800700120c1c04187f100c200f4034d4850de100f60028007262a002401c8017038207e401ac2b5049e060a018c155201100660028017000e4c5400480190382037c02b80af02fa00c4269821d053200f415a8387105e025c1a687651ed2278401a8b8e8063005c0be80d5000a001c98a800900320704018803901be0fd407280af002218842e6843b276e000c29f849100d2225c10d827700c20a6493f882680d3191430c809304ee007c0308299007a0c8441340118012004200cc009002e0014003803901be039406a801901060b4c0348815037e506400f91a5234e197c32c83c3018217d41fd95072332050c08b829d0ddd01a6002801905a600e4041803101ca10ec9db8449092209dc1e5865e80cf12c4633864318a501961b48df727ce0534ace405f825e27ea00cc00500c200e406f8007234a197c1e180190057413c1cd837080330014030805f00f2002406f80af062247f40e34013802e01bc15f86770115002600280090bda347c00b91cf04ae469c2524009800a001c0048fa901ce00e400c8017002600ac14c8065056a02bc03380b680cb001400380091f52005c03240678dba0c34033809712622d9a033cb5d06322daa015c0df0009004e00280df000a001c0048fa90025002600282571a3e0024296928700ce01a406a800701ce00e400c80170dc602bc06f8b2700560d3404b8f69169a0c745b34069800a00e400c80df0531019e2f680051a3e002429780d5002e473c9a8400980ce001468f81bb01ca00242e386dd000e095c24885b5091e12a429a803901be02bc00c830d05ca071c13b8093047e1efa033c0051a3e005c0728009102a001c12b84910b6a12a406f80af1a42088c0a2825d080e0b9c3208013004601961a681310385008e5b582af14c1004e002803900323da40aa82748013001412b8d1f250e1b8c0dd4007800a057c0038d1f04ae23dc24682d30062064c03280bb0a4e109c0044007800a00e400b800700260694072806709a60f0c9db82270b42) (q (ReplayFast.packedGroup 6 0x7cc0078051013e005c0e8806300f6037c072870504ce241c36e8067046a098c19a87a1284a222c37182d080cf07cc00b94470ad9018e00b936a80c302bc033801d0642018c155806100b9019e0f980171a4a081a031c00f00a202cc58a831f15ca0c6c57b82bb03e61b7437187c1066a1b1c1ba91fb082a01ac3fb82d1000e2c2a030c00f003a027c00b8ef3219601ec03f815b1f66015c06b922280a3005c028405d802e3ff40aa90ca80a717ac0ba401d801e005c00e8051800a3c3a027c09f002e05940b181df19d1003e0a88073002e003c0f988d1009e4184035805701e6005c10a886c809f005c10a8ffc801f05440398017009e003c00e81ae809f055c039801700ae013c00487f51f99013e02b815702ba01cc04f8017003a038c07881391f8a393c72685c70086192c09284b709560eb493d8017223e126c1638e4d2196013c36e9327224205ac88d8685028655dcaaf85bd0d2e0bac7c1909910321984029404f80922564129404da4f602441874031802e013400b80311e020574879404d803a43f2018c005003a013c01886ef002e01348794031802e43cc01890f9009b015c00b815502b640247df84b7024900c600b90f3013e0204026805120c200c2028c017009e43d42dc90bd013e423c938929b100e198469480df1ef5013e00b90f3013e01fc00286dd02aa056c8048fbf00ae012c7d4404d802e07f201dd3970a32099a002c00d00a2005c006803b224656a400b803b001a448c02b800500fe013a01dc017001a001403f805701be013401d805d02b6018a02ecfbd0cee3f4a028c41b0009013e0ad8fcd00773ea40b89222801300240ae804e801304e402b80052246437c3379145007656cc09283ad0011013e09c8eff1e1e02c433a92ab1e390136033814b00a2013c007804d1f023e347b685dd1a8a1eec3c18f44809b019c0a58051009a19dc864404d80ce052c028804f001e19dc22a80cb009a197c8e7805d0bea0c42028c067013e003c89d8f8f2216130422a8081015e439455a82af18a5013e02790e5019619bc684914e809f019c04f806105a6052c007806d00a23e047bc804f00b21774337839f1f261ecc04085f923c610d4a41816880a301b4033814b00ae020c33b8085001e014404f873b21920e344bc8a2907ee1ecc096809b0e59020e0338677012501b633b80e51e69019e04f800f0812103c0aa8063a24644ec33b90de809f3e342608f80801f003c00b901a801f018c0078d1f0199003e027800f201e0bb4033400f80da013c23491dd2a02003c0b8879480db013c814808f00cf0034811404f809e019c814404f875a095c7688401201e013c21780a3200e40c49558675205d018e031902880cf005c80d80638cee401a013c00d000a02043078026807313845e14027802e009a01bc06d24ed001e04f8007001a00dc08283b1027207cc43986fd084e019c01c810501aa057c03b80630d46173c03580d3003d00e60338007001a00dc04f810503e604e42e3860700723494045955f010608c2045c4bd042a082440b8eb4810708244214067800e003401b809f020a07cc09c85c70c0e00e4692820e807302f405a40139e1a3c2425f8f00800f07cc0098007013e0eb402b80af00720abc15582a516d22d9c0118ad313ba13dc2af804902fe01d201cc0df002e001c04f807b0132004c01b809d001a10bc01c804d014e038c03380831c1a10c422480fd0b69020e2178037002e004c003809f01be00e404e800d075a019c02680e3015e01ec04c81ed014e030c70f90c50892130424c80fd0105019e15a8f75218a0fdc86840398026197a003c09d007205240034039800a039401b81f3002e0ebc459815f0026037c03d80211a4a061401c8535092a205408e80b8807313a493f402182be02d40c780dc8027034c05781f3006e027406f803908320ebc0ef80210532019c95485fd002612540dc40138286004a041c083200219ac80140838cde19dc812406785320e6c29c4039807207cc002808302920184269927e8043005c03d809901a6077c1d78419006e0354054808b00ce00840f980d303be0e6c04b80d5006e10641d7801700f60264054809d018a10bc33c821101be05a410681f507923dac85684bf07ed019e06a803701a610641d781df00f602640548143209e02bc04e801380260c8403340a982be1254a0c83a7010d022e1d78017018a034c0ef808b02860e6c07d80a90611025e012948f1d163492045c0df083200dc054808b075e07cc04e826f002e10bc0558291015a349405e80b50bae072c05d8097073e0fdc3dd8783017d02ee05d90c0817f079c0e98f648177081483f40ab883200dc04581f3002e0ebc04e842f01560a5411a8d25015b043c108891507ee0f240fd907e8157005c06240a9875e005c06a80218bea00848e7842726a1027620d825702920012031c0770dba13b201bc09f075e027420080370152008421381f300c60eb41ff810501aa0ebc0ce83b1015649d499780d3017502ae0f980d5089e18842cc80631dca40cc076805704163cac0af80f70d4602b4090814f02a63ad2054c1f300c6027c20080370bfe4d8204ec09f017e0394054809f006e02fc072810501aa00fc1d7843d015602ec93a809c8177057ca2983d9033a1b2a05ac0d5004218fcad74037813e100404f810503e6) (ReplayFast.packedGroup 6 0x6da015c09f002e015c057801d075e0ec400f89f5025e00963218a10803f035499d844f111e049c369940a803b005c0159069003e00740578025005a00d403a402d821602bc66c87570eb645b43e982850053122427b84a0804b005c00f801d015e00949b88761107e00a2012c09f0056007c00e83ad015e00948ba802d162e316402491950aaa4d0c5b8402d803a007c00b802b20d2009406a844f0846121a012c0af002e1d5c66c80248057007c085801d015e025405e816d0eae45b40158b17072a4e44586402b803a007c085809502da1d8441f80e5015e1ebc03a80b3013e005c00484010195007e057801d013e0eb449a8c61003e2c3c02480bd00ea31440bc856117764d0c5b4401f803a027c1d680af18c2005c00f8c5b0f124f9c422917900531ebc012c18500e9008e0af809f01ca10f422581e100e1007e04f83ad003a02bc1288c60803b0c74190809f075a007400f802186b6005c013813d00224b0c3d4875926ce2af40c28ac0803f00741908049017a009c0b78ab90222299200ec09f075e0eb41d88017003602f4ac4808920d2109c0c4802702de071432f83cf014e0d1c37186dd0b6221ca00dc3872af60c840138a4d14aa042c03287dd0cd21c8200cc0bd29aa05ba009c1b70e422842008c56302620e0a007c057013e0eb4040800f00920c8455989b508f62ae2007c3211495000604f80170062003c027801d0002015c0088ef319d6006475780db007e3ac402881af00fa038c91180f524f6023400f806b1dc6234413980128033005c00e8011001e0254076801719d6015c0278051035e01f40718043009a488a009c5eb00b6073a008c09d00020074018809f002e04e4040807b01be039400891191f063cec2ee8055010a0e4c3da87bb0ea21e0c06881ab04de48744a34011802e007409c81550022404c0ad80131f8d004600e8017002201740ad801b1f65004601885dd002200740008017013e04e406f81550102056c10b80191e9e3e6402a83930f661ee48f1880b290620140e882dd202d006601885dd002200740008017013e04e406f81550102056c10b801b1e8e01540428fef07263ebc3da87b70f7241843a887e510160064068929b097e1d3435f401b802e007400981388023007400b813901ca0554792815b00263c82000c01d0022005c0d78001004600c406f801b02aa016404f801705de4264098805280370074008805d0002008c018809f002e3d3c7f9805508ba17ac3be90150f021ee41cf84bb057e00ac32f40118002008c00e80310022004c04f807b002e006c86590991f8a17ac02d80df01ca3e0c79d877d04e602140168781032e1ee40779487073d006e04f801702b63ecc7d785eb00b6037c7a3845d0efa3f243c087b9073e12ec25f814300320c0c1b8865e8027027c03f807b24ee015c022804a80230004011800f00a20074018809f002e04e4771805b0dba3c3400982f100a5000600e800f013e005c008806b0002020403e8057238a0c140794001802201ac00085f3003a003c04f8017288e07bc830801b2abe106c03e401b803a003c00b816b260e04ec02b801b1e12056c0928ebc803702dc04f40118002008c00e809f002e06bc040807b0ee6511c23c8011002e06bc06f81368023027c00b801d035e020402e8023001e014436e802880030074010805d0036027c00b813900f60204459802300ae02bc06f80e50052462c00880250336000429a80a48023007402e8017013e04e40408d2503a2008c018801107a20ddc2dd8247010a11644168415148a1b9c18e813c805313b415f8025949e0ab45494021802e007404f81390102006c69281d100f6008c018906100ae037c07280f3004216d40a180ef05d600940ad9119231217742dd8040804b027c00b8fc51f8e3f2c7a38f210bba16ec94d84bf00aa0214017859c8043027c00b801d02720204830807b0036015c07980e501be3494011803102d64c1c043849503be02e407092c9243a105c17c401b80ae090c04f8017003a04e404088b30046006c0e88021004a41843258029085e02f41d684171f8e3c8406f85bb11863d1a014c01d002e04e401480e5007500a600b8049003a04e40078051009e04a40b585b501fa038c07281da804b007400d802100ae027c00b8139010222cc0118025075a0ecc024809f00f6020406f80e50e0a099c05087070af6011a012c0170246105c7e281551f31008604f8017027201ec04088b306e60bcc15e9233022e0b8447680bd0366098a00dc04900ae027c00b801d02720204011800f009e075ca47801b09da0afc56289b91aba21149e48ac68037007400b809f1166175409c8081001e013c03d84350bf2075ca4780570d8203cca978f61014e02f400e8017013e22cc2ea86c102720204007804f00f610d42d5948f06e6009412c801b0f8a223414780210285008e007801d009e027c00b81f300c2008c09c8207291e01ec012802903ae4e742d580070e8100a600b81cb042e21c2011c06100c6008c01281f3003a003c0278017035e2344a47806b0be64e72011c00f00a2018c030804f013e005c03d807f087e051406f80e506e6019c03684d90052077c45380230dc600f2011c00f00a207cc36e80af00ae007400b80f50096017415f802280530124014406d8bda1972033c37305324aac8cc406380c2))) (q (ReplayFast.packedGroup 5 0x22003c007003202bc00e807506d2003c3108023004a1c8439f810b0f11009600c80af003a01d4007862100ae004a00ec00d0046015c00e4007803202bc02b80070fd2015c0578a110c86281a003c007002e0612010c3c708aa0002003c007003202bc03a800f0c42015c508802110661c02010c057015e00641ca916d2722281a003c019015e01d402b8a110046282434a89eb004e26bc0038a0725121fa43214019804a003c31080af00ae0c840138019137a11344df94ef071233d4abd8833094626a200cc02706320c7419080250032126c007862106b6042c9b487210eae2b34543916d004246f41ab8942804b006424d8024803f105400f8a38804b015c006801d848a02cc09180052b65006600c801d0dfe0124008831d0642009c09e401d8046006400786212ac21d948bc802528720072012c321005500660148019004a008c65b9289000e00ae0138ac0805302cc0128019048a035400b809f00ee0eb465b4025813e0eb400c80af004a00a465b804902f500a6014809f026a00ac18e8be680570d6c02b8123013e190c385831d036a02045384029863a2f6a012c057146601240f24023875a027a00cc09f075a006400ec0570642009c4db4019870e027c007862122ae1c84a1c8663012a20cc157814d22ea060436180c70f3a2aca007c00d015e015c04f83ad003a00645048023001e28c2011c01d00ae02bc04f83ad00322824ab0876b1096289c9e48a34803f015c9948a2880330064011800f803a015c0128a2f003a009402b800f003e208a007c569003a015c4f0865f00de1b6c153874d06b2003c0a88ef8804b007402b80250052007c494402980ae01e44f484dd019e0a1a012c09f003a0ebc1d680570ca21f1c6fb8415025602f404481eb28150066011801d00ae00940148a390ca21f1c6fb916f082a017c00c89e48053009401185672ac2122427b81310eca1d9c39b84cb078e000422887931c2219d473740258046007402b8029082a00940988a288053007404f83ad00ae012405e8089145a28a421195610912158c3c8402580460074012945f22ea1e9c497402580ae004451c4023803a02bc02b8a0700ae02bc00e809f075a159c01291750fae465491089dd13ea007c50587e9091213dc014882f1aa6132c3e9832f08b21f3200fc0d3013e0ebc1d88017003e223c07280db039a008a012c057015e007404f83ad0f9e00ac05e84150ef627740148a0b004a036c0728057015e027c1d78017025604bc0e689f500470674011402980ae02bc24484f7005204c424f810d0d22094c03a81a1142100ae3e78057015e007404f83ad0056282c3f480290c86) (q (ReplayFast.packedGroup 4 0x140c28001000e28f4511800f145900160008057000a002400884150092009c0894009800a000402b8a370092111400f40058002001c02b80051442131401389b8800b000400380572ac21d941909179004e4a644d94001800e00240988005015e00340008643189d00060028009001a001c09884bb015e015c16a842508da00041e3927508c2031c009801516e208d414c800b0c9a0e04019401388da00041e383950ca200ca006c007015e311462c839509c2560403a824517710026002801700120614006400f8ad219449e49173084a11b44248021071500360028007015e015c03a800d189e18ac0cc8013020204240c68038801b001c05784e10192311462393c926de3362004c007015e31246298c67069213840348b10800b001400b81850012009c0038319063a0c841ad8acd155e15a436d89410019002601383190642003c00d8d5d0f5234b400481150031006e1c3957b0642001400d80c914a900660038a7f028e2a22007c007064202bc43c84e1104100260038a6709c22972002c007015e00140598321063a0c640138009002255843b291750eb245e43d38463054e003469d9299012a20843f18a4907de2972006ca7714a62a1c08a8a6480130d6c0038ac715562b142b486db028d001600280cd001a001400b95b3006e) (ReplayFast.packedGroup 2 0x2001c02b80af00062814508800f140d000e000800700ae00140018a25098a009c4df400380ae000400380030642009c4d940038ad200141ae86db00ae000418c83870c56003cabd831d000627bc4f089f9033e1052002c057002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36823 : (runProg 6 (evenMask 217) (s36823,get4 s36823 0) p36823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36823 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R Z7337 u88 88),(R u1 Z3 1)⟩,⟨Z996,(R Z5137 u127 127),Z996,Z996⟩,⟨(R u98 Z1847 98),Z5663,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2628,Z6442,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z186 72),(R Z4186 u127 127),(R Z7570 u88 88),(R u72 Z186 72)⟩,⟨Z1167,(R Z5355 u103 103),Z1167,Z1167⟩,⟨(R u72 Z2071 72),Z5774,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6656,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z459,Z4451,Z7777,Z459⟩,⟨Z1404,Z5448,Z1404,Z1404⟩,⟨(R u12 Z2257 12),Z6022,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6848,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4631 u103 103),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1553,(R Z5551 u103 103),Z1553,Z1553⟩,⟨(R u80 Z2474 80),Z6214,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3505,(R Z7144 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3850,Z7379,(R u65 Z31 65)⟩,⟨Z1025,Z5159,Z1025,Z1025⟩,⟨Z1869,(R (R Z5686 u103 103) u127 127),Z1869,Z1869⟩,⟨Z2734,(R Z6482 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z268 u8 8),Z4306,(R Z7611 u64 64),(R Z268 u8 8)⟩,⟨Z1203,Z5376,Z1203,Z1203⟩,⟨(R (R Z2158 u34 34) u46 46),Z5809,(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,⟨Z2979,Z6692,Z2979,Z2979⟩⟩,⟨⟨(R Z507 u76 76),(R Z4510 u127 127),Z7801,(R Z507 u76 76)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5471,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6074,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3306,Z6909,Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4707 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1642 80),(R Z5580 u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2506 113),Z6264,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,Z7202,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7500 u64 64),(R u65 Z69 65)⟩,⟨Z1091,Z5314,Z1091,Z1091⟩,⟨(R u98 Z1961 98),Z5715,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2780,Z6590,Z2780,Z2780⟩⟩,⟨⟨Z291,Z4351,(R Z7654 u88 88),Z291⟩,⟨(R u93 Z1292 93),Z5401,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R Z5856 u127 127),Z2198,Z2198⟩,⟨(R Z3022 u60 60),Z6759,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4534,(R Z7826 u64 64),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1490 93),Z5497,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6118,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,(R Z7021 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z931,Z5088,Z931,Z931⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5606,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2531 49),(R Z6356 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3675,Z7261,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,Z7541,(R u65 Z117 65)⟩,⟨Z1141,Z5334,Z1141,Z1141⟩,⟨Z1999,(R Z5737 u127 127),Z1999,Z1999⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6622,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z386 72),Z4415,(R Z7673 u88 88),(R u72 Z386 72)⟩,⟨(R Z1355 u92 92),(R Z5430 u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2233,(R Z5982 u88 88),Z2233,Z2233⟩,⟨(R u124 Z3086 124),Z6809,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4582,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z5530,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),(R Z6168 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,Z7093,Z3458,Z3458⟩⟩,⟨⟨Z979,(R Z5107 u103 103),Z979,Z979⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5630 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2586 49),(R Z6400 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3733,Z7307,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,Z7362,(R u1 Z11 1)⟩,⟨(R u28 Z1000 28),Z5141,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1851,Z5667,Z1851,Z1851⟩,⟨(R u124 Z2663 124),(R Z6460 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4262,(R Z7575 u88 88),(R u65 Z221 65)⟩,⟨Z1173,(R Z5362 u127 127),Z1173,Z1173⟩,⟨(R u45 Z2084 45),(R Z5782 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6664,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4467 u127 127),Z7785,(R u12 Z471 12)⟩,⟨(R Z1408 u92 92),Z5454,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2270,Z6030,Z2270,Z2270⟩,⟨Z3195,Z6856,Z3195,Z3195⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4651,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1557 29),(R Z5559 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2480 80),Z6228,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3531,Z7152,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3856,(R Z7387 u64 64),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R Z5166 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5692 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2745 56),(R (R Z6490 u64 64) u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4322,Z7616,(R u72 Z276 72)⟩,⟨Z1212,(R Z5382 u103 103),Z1212,Z1212⟩,⟨(R u98 Z2170 98),(R Z5821 u103 103),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u124 Z2987 124),Z6704,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4515,(R Z7807 u64 64),(R Z511 u76 76)⟩,⟨(R u29 Z1472 29),Z5475,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z6082,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,Z6950,Z3318,Z3318⟩⟩,⟨⟨Z904,Z5074,Z904,Z904⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5589,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6272,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,Z7209,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R Z7506 u88 88),(R u1 Z89 1)⟩,⟨Z1108,Z5318,Z1108,Z1108⟩,⟨(R u98 Z1967 98),Z5719,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2784 u120 120),(R Z6598 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4367 u127 127),(R (R Z7659 u64 64) u88 88),(R u15 Z314 15)⟩,⟨(R u28 Z1309 28),Z5410,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2209,Z5939,Z2209,Z2209⟩,⟨(R u124 Z3029 124),Z6770,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4550 u127 127),Z7833,(R Z564 u79 79)⟩,⟨(R u93 Z1494 93),(R Z5508 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6134,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3372,Z7054,Z3372,Z3372⟩⟩,⟨⟨Z936,Z5092,Z936,Z936⟩,⟨Z1770,Z5610,Z1770,Z1770⟩,⟨(R u113 Z2552 113),Z6374,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3688,Z7268,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R Z7545 u64 64),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z5340,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,Z5745,Z2030,Z2030⟩,⟨(R u56 Z2844 56),Z6630,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4426,(R Z7679 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1359 u92 92),Z5434,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2237,Z5998,Z2237,Z2237⟩,⟨(R u124 Z3095 124),Z6813,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z688,(R Z4591 u103 103),Z688,Z688⟩,⟨(R u29 Z1510 29),Z5535,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6180,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3464,Z7100,Z3464,Z3464⟩⟩,⟨⟨Z983,(R Z5114 u127 127),Z983,Z983⟩,⟨Z1823,Z5638,Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z6416,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3739,Z7313,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7370,(R u65 Z20 65)⟩,⟨(R u28 Z1004 28),(R Z5147 u127 127),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u98 Z1855 98),Z5673,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2677 u120 120),(R Z6467 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4273,Z7599,(R u65 Z233 65)⟩,⟨Z1192,Z5366,Z1192,Z1192⟩,⟨(R u109 Z2116 109),(R Z5791 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z6676,Z2946,Z2946⟩⟩,⟨⟨Z478,Z4486,Z7791,Z478⟩,⟨Z1412,Z5458,Z1412,Z1412⟩,⟨(R u124 Z2276 124),Z6040,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3208,Z6863,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4671 u127 127),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5565 u103 103) u127 127),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2492 49),Z6240,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3555,Z7165,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7394 u64 64),(R u1 Z43 1)⟩,⟨Z1042,Z5172,Z1042,Z1042⟩,⟨Z1940,Z5700,Z1940,Z1940⟩,⟨Z2751,Z6574,Z2751,Z2751⟩⟩,⟨⟨Z283,Z4331,Z7623,Z283⟩,⟨Z1254,(R Z5389 u127 127),Z1254,Z1254⟩,⟨(R u98 Z2177 98),(R Z5830 u103 103),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2991,Z6740,Z2991,Z2991⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4522 u103 103),Z7813,(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1477 29),(R Z5482 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6092,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z6958 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z920,Z5078,Z920,Z920⟩,⟨(R u98 Z1751 98),Z5596,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2517 113),Z6280,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,Z7223,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4127,(R Z7510 u88 88),(R u1 Z99 1)⟩,⟨Z1118,Z5322,Z1118,Z1118⟩,⟨Z1978,(R Z5725 u103 103),Z1978,Z1978⟩,⟨(R u56 Z2795 56),Z6606,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4381,(R Z7663 u88 88),(R Z323 u8 8)⟩,⟨(R u28 Z1323 28),Z5419,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨Z3041,(R Z6778 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4559 u103 103),Z7844,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1498 93),Z5516,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6142,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3385,Z7064,Z3385,Z3385⟩⟩,⟨⟨Z960,Z5096,Z960,Z960⟩,⟨Z1788,(R Z5616 u127 127),Z1788,Z1788⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6380,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3708,(R Z7277 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z139,Z4162,Z7553,Z139⟩,⟨Z1151,Z5345,Z1151,Z1151⟩,⟨(R u56 Z2038 56),Z5759,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2852 56),Z6636,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4434,(R (R Z7684 u64 64) u88 88),(R u1 Z408 1)⟩,⟨(R u28 Z1369 28),Z5438,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6820 u88 88),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4614,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1530 93),(R Z5541 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6198,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3489,(R Z7111 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z988,Z5122,Z988,Z988⟩,⟨Z1827,(R Z5652 u127 127),Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6424,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3759,(R Z7320 u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,Z7375,(R u65 Z25 65)⟩,⟨Z1008,Z5152,Z1008,Z1008⟩,⟨(R u98 Z1859 98),(R Z5680 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2714 113),(R Z6474 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z264,(R Z4282 u103 103),Z7605,Z264⟩,⟨(R Z1197 u88 88),(R Z5372 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2133 u97 97),Z5797,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z2973 124),Z6683,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z502,Z4494,Z7797,Z502⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5464,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R Z2290 u76 76),(R Z6054 u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3235 u64 64),(R Z6873 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4691 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z5572,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2498 49),(R Z6248 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3582,Z7180,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3876,Z7494,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1077 93),(R Z5182 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1951 98),(R Z5709 u103 103),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2770,Z6582,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z287 72),Z4345,Z7628,(R u72 Z287 72)⟩,⟨Z1278,(R Z5395 u103 103),Z1278,Z1278⟩,⟨Z2185,(R Z5842 u127 127),Z2185,Z2185⟩,⟨Z3011,(R Z6752 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u15 Z531 15),Z4527,Z7821,(R u15 Z531 15)⟩,⟨(R u93 Z1486 93),Z5489,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z6100 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R Z7008 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z926,Z5082,Z926,Z926⟩,⟨(R u98 Z1756 98),(R Z5600 u103 103),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2524 49),(R Z6292 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3649,(R Z7235 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,Z7533,(R u1 Z103 1)⟩,⟨Z1128,Z5328,Z1128,Z1128⟩,⟨Z1990,(R (R Z5731 u103 103) u127 127),Z1990,Z1990⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6614,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z380 72),Z4398,(R Z7668 u88 88),(R u72 Z380 72)⟩,⟨Z1350,Z5424,Z1350,Z1350⟩,⟨Z2225,Z5974,Z2225,Z2225⟩,⟨(R u124 Z3080 124),Z6799,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4567,(R Z7850 u64 64),(R u12 Z580 12)⟩,⟨(R u29 Z1502 29),(R Z5524 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6154,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3452,Z7087,Z3452,Z3452⟩⟩,⟨⟨Z969,Z5102,Z969,Z969⟩,⟨Z1800,(R Z5624 u127 127),Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z6388,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3718,(R Z7286 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4170,Z7559,(R u72 Z173 72)⟩,⟨Z1158,(R Z5351 u127 127),Z1158,Z1158⟩,⟨(R u56 Z2047 56),(R Z5766 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6648,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4446,Z7773,(R u65 Z441 65)⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨Z2247,Z6014,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6825 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4625 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1534 93),Z5545,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6206,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3498,(R (R Z7117 u64 64) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z992,(R Z5130 u103 103),Z992,Z992⟩,⟨Z1837,Z5657,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6432,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3763,Z7330,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7339 u88 88),(R u1 Z4 1)⟩,⟨(R u28 Z997 28),Z5138,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u98 Z1848 98),(R Z5664 u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2647 56),Z6444,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4187 u127 127),(R Z7571 u88 88),(R Z191 u76 76)⟩,⟨Z1170,Z5357,Z1170,Z1170⟩,⟨(R u72 Z2074 72),Z5777,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2893,Z6658,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z460 12),Z4462,Z7778,(R u12 Z460 12)⟩,⟨Z1405,Z5449,Z1405,Z1405⟩,⟨(R u12 Z2260 12),Z6024,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3180 u64 64),Z6849,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4642 u103 103),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1554 29),Z5553,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2477 80),Z6218,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3506,Z7145,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3852,(R Z7382 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨Z1031,Z5163,Z1031,Z1031⟩,⟨Z1871,Z5687,Z1871,Z1871⟩,⟨(R u56 Z2736 56),(R Z6484 u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4310 u127 127),Z7612,(R Z269 u8 8)⟩,⟨(R u56 Z1205 56),Z5377,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2159 u46 46),(R Z5810 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z2983 124),Z6694,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4511 u127 127),(R Z7802 u64 64),(R Z508 u76 76)⟩,⟨(R (R u28 Z1435 28) u60 60),(R Z5472 u127 127),(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2313 109),Z6076,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3309 124),Z6918,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4730 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1648 80),(R Z5586 u127 127),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2507 113),Z6266,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3596,(R Z7203 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3881,(R Z7503 u88 88),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1095,Z5315,Z1095,Z1095⟩,⟨(R u98 Z1962 98),(R Z5716 u127 127),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2781 u120 120),Z6592,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z293,Z4362,(R Z7655 u88 88),Z293⟩,⟨(R u93 Z1293 93),Z5403,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(R Z5862 u127 127),Z2199,Z2199⟩,⟨(R Z3023 u60 60),(R Z6763 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4535,Z7828,(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1491 93),(R Z5498 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6120,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7029,Z3352,Z3352⟩⟩,⟨⟨Z932,Z5089,Z932,Z932⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5607 u127 127),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2549 113),Z6366,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3677,(R Z7264 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,Z7542,(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z5335,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2000,Z5738,Z2000,Z2000⟩,⟨(R (R Z2839 u103 103) u127 127),Z6624,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4418 u127 127),(R Z7674 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1356 u92 92),Z5431,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2234,(R Z5984 u88 88),Z2234,Z2234⟩,⟨(R u124 Z3089 124),Z6810,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4583,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5531 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6170,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3460,(R Z7094 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z980,Z5108,Z980,Z980⟩,⟨(R Z1815 u97 97),(R (R Z5631 u103 103) u127 127),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2587 49),(R Z6402 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3735,(R Z7308 u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,Z7363,(R u1 Z14 1)⟩,⟨Z1001,Z5142,Z1001,Z1001⟩,⟨Z1852,Z5670,Z1852,Z1852⟩,⟨(R u124 Z2668 124),(R Z6462 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4265,(R Z7576 u88 88),(R u65 Z226 65)⟩,⟨Z1186,Z5363,Z1186,Z1186⟩,⟨Z2107,(R Z5788 u127 127),Z2107,Z2107⟩,⟨(R u113 Z2928 113),Z6666,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4470,(R Z7786 u64 64),(R u12 Z472 12)⟩,⟨(R Z1409 u92 92),Z5455,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 Z2271 124),Z6034,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3205,Z6857,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4654,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1564 29),(R Z5560 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2481 80),(R Z6230 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3538,Z7154,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3857,Z7388,(R u1 Z38 1)⟩,⟨(R Z1039 u92 92),(R Z5167 u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1917 109),Z5693,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2748 56),(R (R Z6492 u64 64) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4326,(R Z7617 u64 64),(R u72 Z277 72)⟩,⟨(R u56 Z1214 56),Z5384,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u98 Z2171 98),(R (R Z5822 u103 103) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u124 Z2988 124),(R Z6708 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,Z4518,Z7808,Z512⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6084,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z6951,Z3319,Z3319⟩⟩,⟨⟨Z905,Z5075,Z905,Z905⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5590 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6274,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,Z7210,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R Z7507 u88 88),(R u1 Z90 1)⟩,⟨Z1111,(R Z5319 u103 103),Z1111,Z1111⟩,⟨(R u98 Z1968 98),Z5720,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2786 u120 120),(R Z6600 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z4370,(R Z7660 u88 88),(R u15 Z315 15)⟩,⟨(R u28 Z1311 28),(R Z5411 u127 127),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2211,Z5954,Z2211,Z2211⟩,⟨(R u124 Z3033 124),Z6771,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4551 u127 127),Z7835,(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),Z5511,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩,⟨⟨Z957,Z5093,Z957,Z957⟩,⟨Z1772,Z5611,Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z6376,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3689,Z7270,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,Z7546,(R u65 Z128 65)⟩,⟨Z1146,Z5341,Z1146,Z1146⟩,⟨Z2032,(R Z5746 u127 127),Z2032,Z2032⟩,⟨(R u56 Z2846 56),Z6632,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4429,(R Z7680 u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1360,(R Z5435 u103 103),Z1360,Z1360⟩,⟨Z2238,Z6000,Z2238,Z2238⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6814,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4595,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),Z5536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6182,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,Z7101,Z3465,Z3465⟩⟩,⟨⟨Z984,Z5116,Z984,Z984⟩,⟨Z1824,(R Z5642 u127 127),Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6418,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3741,Z7314,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7371,(R u65 Z21 65)⟩,⟨Z1005,(R Z5149 u103 103),Z1005,Z1005⟩,⟨(R u98 Z1856 98),Z5674,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2682 49),(R Z6468 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z4274,Z7600,Z244⟩,⟨Z1193,Z5367,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z5794 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,Z6678,Z2953,Z2953⟩⟩,⟨⟨Z491,Z4487,Z7792,Z491⟩,⟨(R u28 Z1414 28),Z5459,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u124 Z2280 124),Z6046,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3209,Z6864,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4675,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1568 29),Z5566,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),Z6242,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3559,(R Z7169 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R Z7489 u88 88),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z5176,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z5701 u127 127),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨Z2754,Z6576,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z284 72),Z4334,Z7625,(R u72 Z284 72)⟩,⟨(R u29 Z1255 29),(R Z5390 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z2179 98),(R (R Z5831 u103 103) u127 127),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2992,Z6748,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z522 12),(R Z4523 u103 103),(R Z7814 u64 64),(R u12 Z522 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5483 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),Z6094,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,(R Z6975 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z921,Z5079,Z921,Z921⟩,⟨(R u98 Z1752 98),(R Z5597 u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6284,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3644,(R Z7230 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R (R Z7511 u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1119,Z5325,Z1119,Z1119⟩,⟨Z1983,(R Z5726 u103 103),Z1983,Z1983⟩,⟨(R u56 Z2796 56),Z6608,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4382,(R Z7664 u88 88),(R u72 Z329 72)⟩,⟨Z1327,Z5420,Z1327,Z1327⟩,⟨Z2220,Z5964,Z2220,Z2220⟩,⟨Z3045,Z6793,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z574 12),Z4563,(R Z7845 u64 64),(R u12 Z574 12)⟩,⟨(R u93 Z1499 93),(R Z5520 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z6146,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3405,Z7082,Z3405,Z3405⟩⟩,⟨⟨Z962,Z5097,Z962,Z962⟩,⟨Z1789,(R Z5617 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6382,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3710,(R Z7282 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,Z4163,Z7554,Z141⟩,⟨Z1154,Z5346,Z1154,Z1154⟩,⟨Z2041,(R Z5760 u127 127),Z2041,Z2041⟩,⟨(R u56 Z2853 56),Z6638,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4438 u103 103),Z7769,(R Z429 u13 13)⟩,⟨(R u28 Z1370 28),Z5441,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z6821 u88 88),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4615,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1531 93),Z5542,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6200,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3491,(R Z7112 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z989,(R Z5126 u127 127),Z989,Z989⟩,⟨Z1828,Z5653,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6426,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3760,Z7324,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R Z7376 u64 64),(R u65 Z26 65)⟩,⟨(R u28 Z1009 28),Z5155,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u98 Z1860 98),(R Z5681 u103 103),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2719 113),(R Z6476 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z265,Z4293,Z7606,Z265⟩,⟨(R Z1198 u88 88),Z5373,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R Z5801 u127 127),Z2136,Z2136⟩,⟨(R u124 Z2975 124),Z6684,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z503,Z4495,Z7798,Z503⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z5465 u103 103),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u45 Z2302 45),(R Z6056 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3237,Z6876,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4702,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5575,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),Z6258,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3589,Z7181,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,Z7495,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R Z5186 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1956 98),Z5710,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2777,Z6584,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z288 72),Z4347,(R Z7629 u64 64),(R u72 Z288 72)⟩,⟨(R u93 Z1281 93),(R (R Z5396 u103 103) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z5846 u127 127),Z2189,Z2189⟩,⟨Z3012,Z6755,Z3012,Z3012⟩⟩,⟨⟨Z554,Z4529,(R Z7822 u64 64),Z554⟩,⟨(R u93 Z1487 93),Z5492,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6106,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,Z7009,Z3337,Z3337⟩⟩,⟨⟨Z927,Z5083,Z927,Z927⟩,⟨(R u98 Z1757 98),Z5601,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3651,(R Z7236 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4139,(R Z7538 u64 64),(R u1 Z104 1)⟩,⟨Z1138,Z5330,Z1138,Z1138⟩,⟨Z1993,Z5732,Z1993,Z1993⟩,⟨(R (R Z2835 u120 120) u127 127),Z6616,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4399,(R Z7669 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1351,Z5425,Z1351,Z1351⟩,⟨Z2229,Z5976,Z2229,Z2229⟩,⟨(R u124 Z3081 124),Z6800,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4569,(R Z7851 u64 64),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1503 29),Z5525,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6156,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3454,Z7088,Z3454,Z3454⟩⟩,⟨⟨Z970,Z5103,Z970,Z970⟩,⟨Z1811,(R Z5625 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z6390,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3719,Z7288,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4171,(R Z7560 u64 64),(R u72 Z174 72)⟩,⟨Z1160,Z5352,Z1160,Z1160⟩,⟨(R Z2052 u8 8),(R (R Z5767 u103 103) u127 127),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6650 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4447,Z7774,(R u65 Z446 65)⟩,⟨Z1400,Z5445,Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z6016,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6826 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4626 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1535 93),Z5546,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2469,Z6208,Z2469,Z2469⟩,⟨Z3500,Z7137,Z3500,Z3500⟩⟩,⟨⟨Z993,Z5132,Z993,Z993⟩,⟨Z1838,Z5658,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6434,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3764,(R Z7334 u88 88),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R Z7341 u88 88),(R u1 Z7 1)⟩,⟨(R u28 Z998 28),Z5139,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1849,Z5665,Z1849,Z1849⟩,⟨(R Z2652 u60 60),(R Z6448 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4254,(R Z7572 u88 88),(R u1 Z195 1)⟩,⟨Z1171,Z5358,Z1171,Z1171⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5778 u127 127),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,Z4463,(R Z7781 u64 64),Z465⟩,⟨Z1406,Z5452,Z1406,Z1406⟩,⟨(R Z2263 u60 60),(R Z6026 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6850,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4643 u103 103),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1555 29),Z5557,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2478,Z6222,Z2478,Z2478⟩,⟨Z3527,Z7146,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7384,Z35⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5164 u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 Z1873 45),Z5688,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2742,(R Z6486 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z270 u8 8),Z4314,Z7613,(R Z270 u8 8)⟩,⟨(R u56 Z1208 56),Z5380,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z5816 u127 127),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u124 Z2984 124),Z6696,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4513,Z7803,(R Z509 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5473 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6078,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6924,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z883,(R Z4731 u127 127),Z883,Z883⟩,⟨(R (R Z1654 u88 88) u92 92),Z5587,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2508 113),Z6268,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,Z7206,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3882,(R Z7504 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1101,Z5316,Z1101,Z1101⟩,⟨(R u98 Z1963 98),(R Z5717 u103 103),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2782 u120 120),Z6594,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z298,Z4363,(R Z7656 u88 88),Z298⟩,⟨(R u93 Z1299 93),Z5406,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R Z5868 u127 127),Z2205,Z2205⟩,⟨(R Z3024 u60 60),Z6765,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4546,(R Z7829 u64 64),(R Z562 u76 76)⟩,⟨(R u93 Z1492 93),Z5501,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R Z6122 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,Z7039,Z3357,Z3357⟩⟩,⟨⟨Z933,Z5090,Z933,Z933⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5608,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2550 113),Z6368,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3682,Z7265,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,Z7543,(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z5338,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2001,Z5741,Z2001,Z2001⟩,⟨(R u56 Z2841 56),(R Z6626 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4419 u127 127),(R (R Z7677 u64 64) u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1357 u92 92),Z5432,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2235,Z5994,Z2235,Z2235⟩,⟨(R u124 Z3090 124),Z6811,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4586 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5532,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2396 45),Z6172,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3462,(R Z7095 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z981,Z5109,Z981,Z981⟩,⟨(R (R Z1817 u97 97) u103 103),Z5633,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),(R Z6404 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3737,Z7311,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,Z7364,(R u1 Z18 1)⟩,⟨Z1002,Z5143,Z1002,Z1002⟩,⟨Z1853,(R Z5671 u127 127),Z1853,Z1853⟩,⟨(R u124 Z2669 124),(R Z6464 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4266,(R (R Z7577 u64 64) u88 88),(R u65 Z227 65)⟩,⟨Z1187,Z5364,Z1187,Z1187⟩,⟨(R u109 Z2110 109),(R Z5789 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z6668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4474,Z7789,(R u12 Z475 12)⟩,⟨(R Z1410 u92 92),(R Z5456 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2273,Z6036,Z2273,Z2273⟩,⟨Z3206,Z6861,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4655,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5561 u103 103),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2482,(R Z6232 u64 64),Z2482,Z2482⟩,⟨Z3540,(R Z7157 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7390,(R u1 Z40 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5170 u103 103),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5696,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u56 Z2749 56),Z6570,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z281,Z4329,Z7621,Z281⟩,⟨(R u56 Z1216 56),Z5385,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2174,(R Z5826 u103 103),Z2174,Z2174⟩,⟨Z2989,(R Z6712 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4519,Z7810,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1474 29),(R Z5480 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z6086,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z6952,Z3320,Z3320⟩⟩,⟨⟨Z906,Z5076,Z906,Z906⟩,⟨(R u98 Z1749 98),Z5592,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2514 113),Z6276,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R Z7215 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R Z7508 u88 88),(R u1 Z91 1)⟩,⟨Z1114,Z5320,Z1114,Z1114⟩,⟨(R u98 Z1969 98),Z5723,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2787,Z6602,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z318 15),Z4374,(R Z7661 u88 88),(R u15 Z318 15)⟩,⟨(R u28 Z1321 28),(R Z5417 u127 127),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2212,Z5956,Z2212,Z2212⟩,⟨(R u124 Z3034 124),Z6772,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4555,(R Z7836 u64 64),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1496 93),(R Z5513 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6138,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,(R Z7056 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z958,(R Z5094 u103 103),Z958,Z958⟩,⟨Z1786,Z5612,Z1786,Z1786⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6378,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3706,(R Z7271 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,Z7547,(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z5342,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2033 56),(R Z5752 u127 127),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2847 56),Z6634,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4430,(R (R Z7681 u64 64) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u28 Z1365 28),Z5436,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2239,Z6002,Z2239,Z2239⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6816,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z4599,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1528 93),Z5537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6184,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3467,(R Z7106 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z985,Z5117,Z985,Z985⟩,⟨Z1825,Z5645,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6420,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3756,Z7318,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7373,(R u65 Z22 65)⟩,⟨(R u28 Z1006 28),Z5150,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u98 Z1857 98),Z5675,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2708 113),(R Z6470 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4275,Z7601,Z247⟩,⟨(R Z1195 u88 88),Z5368,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5795 u103 103) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z6680,Z2965,Z2965⟩⟩,⟨⟨Z492,Z4490,(R Z7793 u64 64),Z492⟩,⟨(R u28 Z1415 28),Z5462,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u124 Z2282 124),Z6048,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3232 u64 64),Z6865,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4687,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5570,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2496 49),Z6244,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3575,Z7175,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,Z7492,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R Z5177 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z5707 u127 127),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2768,Z6578,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z285 72),(R Z4338 u103 103),(R Z7626 u64 64),(R u72 Z285 72)⟩,⟨(R u29 Z1266 29),(R Z5391 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u98 Z2180 98),(R (R Z5837 u103 103) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2997,Z6750,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z524 15),Z4525,(R Z7816 u64 64),(R u15 Z524 15)⟩,⟨(R u93 Z1484 93),(R (R Z5487 u103 103) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6096,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,(R (R Z6981 u64 64) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z923,(R Z5080 u103 103),Z923,Z923⟩,⟨(R u98 Z1753 98),Z5598,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2522,Z6286,Z2522,Z2522⟩,⟨Z3645,(R Z7231 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4131,Z7531,(R u1 Z101 1)⟩,⟨Z1121,(R Z5326 u127 127),Z1121,Z1121⟩,⟨Z1984,(R Z5727 u103 103),Z1984,Z1984⟩,⟨(R u56 Z2797 56),Z6610,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4389 u103 103),(R (R Z7666 u64 64) u88 88),(R u72 Z332 72)⟩,⟨Z1341,Z5421,Z1341,Z1341⟩,⟨Z2223,Z5966,Z2223,Z2223⟩,⟨(R Z3051 u127 127),(R Z6794 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4565,Z7846,(R u28 (R u12 Z575 12) 28)⟩,⟨Z1500,Z5521,Z1500,Z1500⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3434,(R Z7083 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z967,Z5100,Z967,Z967⟩,⟨Z1791,Z5620,Z1791,Z1791⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6384,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3715,Z7284,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4166,Z7555,(R u12 Z161 12)⟩,⟨Z1155,Z5347,Z1155,Z1155⟩,⟨(R u56 Z2042 56),(R Z5762 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2856 56),Z6640,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4439 u103 103),Z7770,(R u65 Z434 65)⟩,⟨Z1376,(R Z5442 u127 127),Z1376,Z1376⟩,⟨Z2243,Z6010,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6822 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4619 u127 127),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1532 93),(R Z5543 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6202,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3493,(R Z7114 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z990,Z5127,Z990,Z990⟩,⟨Z1835,Z5654,Z1835,Z1835⟩,⟨(R u113 Z2612 113),Z6428,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3761,Z7325,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,Z7377,(R u65 Z28 65)⟩,⟨Z1018,(R Z5156 u127 127),Z1018,Z1018⟩,⟨Z1863,(R Z5682 u103 103),Z1863,Z1863⟩,⟨(R u113 Z2720 113),(R Z6478 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z266,Z4294,Z7608,Z266⟩,⟨(R Z1199 u88 88),(R Z5374 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,Z5805,Z2152,Z2152⟩,⟨(R u124 Z2976 124),(R Z6686 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z504,Z4506,Z7799,Z504⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5466,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2303 45),Z6066,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3302 124),(R Z6877 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4703,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z5576 u127 127),Z1606,Z1606⟩,⟨(R u49 Z2503 49),Z6260,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3591,Z7183,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,Z7496,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R Z5192 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1957 98),Z5711,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2778,Z6586,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z289 72),Z4349,(R Z7652 u88 88),(R u72 Z289 72)⟩,⟨(R u93 Z1286 93),Z5397,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2191,(R Z5852 u127 127),Z2191,Z2191⟩,⟨Z3018,Z6756,Z3018,Z3018⟩⟩,⟨⟨Z558,Z4530,Z7823,Z558⟩,⟨(R u93 Z1488 93),(R Z5493 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6108,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7015 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z929,Z5086,Z929,Z929⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5602,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2527 49),Z6352,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3671,(R (R Z7237 u64 64) u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,Z7539,(R u65 Z115 65)⟩,⟨Z1139,Z5331,Z1139,Z1139⟩,⟨Z1996,Z5733,Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),Z6618,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z383 72),Z4402,(R Z7671 u88 88),(R u72 Z383 72)⟩,⟨Z1353,Z5426,Z1353,Z1353⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u124 Z3083 124),Z6801,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4570,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6162,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3455,Z7089,Z3455,Z3455⟩⟩,⟨⟨Z971,Z5104,Z971,Z971⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5626 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),Z6392,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3724,(R Z7289 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4182,(R Z7563 u64 64),(R u72 Z179 72)⟩,⟨Z1164,Z5353,Z1164,Z1164⟩,⟨Z2067,Z5769,Z2067,Z2067⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6652 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4449,(R Z7775 u64 64),(R u65 Z447 65)⟩,⟨Z1401,(R Z5446 u103 103),Z1401,Z1401⟩,⟨(R u12 Z2251 12),Z6018,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6827 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z722,(R Z4627 u103 103),Z722,Z722⟩,⟨(R u93 Z1536 93),Z5549,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2470 80),Z6210,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3501,Z7138,Z3501,Z3501⟩⟩,⟨⟨(R u28 Z994 28),Z5133,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u98 Z1845 98),Z5661,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2616 113),Z6436,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3765,(R Z7335 u88 88),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R (R Z7342 u64 64) u88 88),(R u1 Z8 1)⟩,⟨Z999,(R Z5140 u103 103),Z999,Z999⟩,⟨Z1850,Z5666,Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R Z6458 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4258,(R Z7573 u88 88),(R u1 Z201 1)⟩,⟨Z1172,Z5361,Z1172,Z1172⟩,⟨Z2083,Z5781,Z2083,Z2083⟩,⟨(R u49 Z2907 49),Z6662,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4466 u127 127),Z7783,(R u12 Z470 12)⟩,⟨(R Z1407 u92 92),(R Z5453 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2269,(R Z6028 u64 64),Z2269,Z2269⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6855 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4647 u103 103) u127 127),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5558 u127 127),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u80 Z2479 80),Z6224,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3528,Z7148,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,Z7386,(R u1 Z36 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5165 u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z5691,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R Z6488 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u72 Z275 72),Z4318,Z7614,(R u72 Z275 72)⟩,⟨(R u56 Z1210 56),(R Z5381 u127 127),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u98 Z2164 98),(R Z5817 u103 103),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u124 Z2985 124),(R Z6700 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z510,Z4514,Z7804,Z510⟩,⟨(R u29 Z1470 29),Z5474,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6080,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R Z6947 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z894,Z5073,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5588,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6270,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z7207,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R Z7505 u88 88),Z88⟩,⟨Z1107,Z5317,Z1107,Z1107⟩,⟨Z1966,Z5718,Z1966,Z1966⟩,⟨(R Z2783 u120 120),Z6596,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z300,(R Z4366 u127 127),(R Z7658 u88 88),Z300⟩,⟨Z1307,(R Z5407 u127 127),Z1307,Z1307⟩,⟨Z2206,(R Z5907 u88 88),Z2206,Z2206⟩,⟨(R u124 Z3028 124),(R Z6767 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4547,(R Z7831 u64 64),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1493 93),(R Z5502 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z6124 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z7045,Z3359,Z3359⟩⟩,⟨⟨Z934,Z5091,Z934,Z934⟩,⟨Z1765,(R Z5609 u103 103),Z1765,Z1765⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6372,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3684,Z7266,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,Z7544,(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),(R Z5339 u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2002,(R Z5742 u127 127),Z2002,Z2002⟩,⟨(R u56 Z2843 56),(R Z6628 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z392 72),Z4422,(R Z7678 u88 88),(R u72 Z392 72)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨(R u124 Z3092 124),Z6812,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z671,(R Z4587 u127 127),Z671,Z671⟩,⟨(R u29 Z1509 29),(R Z5534 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6178,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3463,Z7099,Z3463,Z3463⟩⟩,⟨⟨Z982,Z5110,Z982,Z982⟩,⟨Z1818,(R Z5637 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6414,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3738,Z7312,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R Z7369 u64 64),(R u65 Z19 65)⟩,⟨(R u28 Z1003 28),Z5146,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1854,(R Z5672 u103 103),Z1854,Z1854⟩,⟨(R u124 Z2674 124),(R Z6466 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4270,Z7597,(R u65 Z232 65)⟩,⟨Z1191,(R Z5365 u103 103),Z1191,Z1191⟩,⟨(R u109 Z2115 109),(R Z5790 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R Z6672 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z476,(R Z4481 u103 103),(R Z7790 u64 64),Z476⟩,⟨(R Z1411 u92 92),Z5457,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 Z2274 124),Z6038,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3207,(R Z6862 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 Z819 80),Z4667,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1566 29),(R Z5564 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6238,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3542,(R Z7162 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R Z7391 u64 64),(R u1 Z41 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5171 u103 103) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1924,(R Z5697 u127 127),Z1924,Z1924⟩,⟨(R u56 Z2750 56),Z6572,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z282,Z4330,(R Z7622 u64 64),Z282⟩,⟨(R u56 Z1219 56),Z5388,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u98 Z2176 98),(R (R Z5827 u103 103) u127 127),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2990,Z6723,Z2990,Z2990⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4521 u103 103),(R Z7811 u64 64),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1476 29),(R Z5481 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z6088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨Z907,Z5077,Z907,Z907⟩,⟨(R u98 Z1750 98),Z5593,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2515 113),Z6278,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,Z7219,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4126,(R Z7509 u88 88),(R u1 Z92 1)⟩,⟨Z1117,Z5321,Z1117,Z1117⟩,⟨Z1974,(R Z5724 u127 127),Z1974,Z1974⟩,⟨(R u56 Z2789 56),Z6604,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u15 Z320 15),Z4378,(R Z7662 u88 88),(R u15 Z320 15)⟩,⟨(R u28 Z1322 28),Z5418,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2215,Z5958,Z2215,Z2215⟩,⟨(R u124 Z3035 124),Z6774,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4558 u103 103),(R Z7839 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),Z5515,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6140,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨Z959,Z5095,Z959,Z959⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨(R u113 Z2555 113),Z6379,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3707,Z7272,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4159 u103 103),(R Z7551 u64 64),(R u65 Z130 65)⟩,⟨Z1148,Z5343,Z1148,Z1148⟩,⟨(R u56 Z2036 56),Z5756,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2850 56),Z6635,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z406,Z4431,(R Z7682 u88 88),Z406⟩,⟨(R u28 Z1368 28),Z5437,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2240,Z6004,Z2240,Z2240⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z6817 u64 64),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4603,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1529 93),Z5540,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R Z6186 u88 88),Z2435,Z2435⟩,⟨Z3488,(R Z7110 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z986,(R Z5119 u103 103),Z986,Z986⟩,⟨Z1826,(R Z5646 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6422,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3758,(R Z7319 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7374,(R u65 Z24 65)⟩,⟨(R u28 Z1007 28),Z5151,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u98 Z1858 98),(R Z5679 u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2713 113),(R Z6472 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z256,Z4278,(R Z7604 u64 64),Z256⟩,⟨(R Z1196 u88 88),Z5371,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),Z5796,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u60 60),Z6682,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z495,Z4491,(R Z7795 u64 64),Z495⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5463 u127 127),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u124 Z2285 124),Z6050,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3234 u64 64),(R Z6868 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4690 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5571 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),(R Z6246 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3581,(R Z7176 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,Z7493,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z5181,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1948 u46 46),Z5708,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2769,Z6580,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z286 72),Z4342,Z7627,(R u72 Z286 72)⟩,⟨(R u29 Z1267 29),(R Z5392 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u98 Z2182 98),Z5841,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2999,Z6751,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z525 15),Z4526,Z7819,(R u15 Z525 15)⟩,⟨(R u93 Z1485 93),Z5488,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z6098 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z7001,Z3333,Z3333⟩⟩,⟨⟨Z924,Z5081,Z924,Z924⟩,⟨(R u98 Z1755 98),Z5599,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2523 49),Z6288,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3647,(R Z7234 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,Z7532,(R u1 Z102 1)⟩,⟨Z1127,Z5327,Z1127,Z1127⟩,⟨Z1987,(R Z5730 u103 103),Z1987,Z1987⟩,⟨Z2807,Z6612,Z2807,Z2807⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4390 u103 103),(R Z7667 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1342,(R Z5423 u103 103),Z1342,Z1342⟩,⟨Z2224,Z5968,Z2224,Z2224⟩,⟨(R u124 Z3079 124),Z6798,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4566,(R Z7848 u64 64),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1501 29),Z5522,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3451,Z7086,Z3451,Z3451⟩⟩,⟨⟨Z968,(R Z5101 u127 127),Z968,Z968⟩,⟨Z1799,Z5623,Z1799,Z1799⟩,⟨Z2575,Z6386,Z2575,Z2575⟩,⟨Z3716,Z7285,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4167,(R Z7556 u64 64),(R Z164 u8 8)⟩,⟨Z1156,Z5350,Z1156,Z1156⟩,⟨(R u56 Z2044 56),(R Z5763 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2859 56),Z6644,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4442,Z7772,(R u65 Z440 65)⟩,⟨Z1380,Z5443,Z1380,Z1380⟩,⟨(R u12 Z2246 12),Z6012,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6823 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4623 u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1533 93),Z5544,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6204,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3495,(R Z7116 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u28 Z991 28),Z5128,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1836,(R Z5655 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2613 113),Z6430,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3762,Z7328,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,Z7378,(R u65 Z29 65)⟩,⟨Z1019,(R Z5157 u103 103),Z1019,Z1019⟩,⟨Z1864,(R Z5685 u103 103),Z1864,Z1864⟩,⟨Z2731,(R Z6480 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z267,Z4295,Z7610,Z267⟩,⟨Z1200,Z5375,Z1200,Z1200⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z5806 u127 127),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z2978,(R Z6688 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z506 u76 76),Z4507,Z7800,(R Z506 u76 76)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5467,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2306 45),Z6070,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3303 124),(R Z6880 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4706 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5579,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6262,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3593,(R Z7187 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3879,Z7499,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1088 93),Z5313,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨Z2779,Z6588,Z2779,Z2779⟩⟩,⟨⟨Z290,Z4350,(R Z7653 u88 88),Z290⟩,⟨(R u93 Z1287 93),Z5398,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,Z5855,Z2197,Z2197⟩,⟨(R Z3020 u60 60),Z6757,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4531,Z7825,(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6114,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,Z7017,Z3341,Z3341⟩⟩,⟨⟨Z930,(R Z5087 u127 127),Z930,Z930⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5603,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2529 49),(R Z6354 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3672,Z7257,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4143,Z7540,(R u65 Z116 65)⟩,⟨Z1140,(R Z5332 u103 103),Z1140,Z1140⟩,⟨Z1998,Z5736,Z1998,Z1998⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6620,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4403,(R (R Z7672 u64 64) u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1354 u92 92),Z5429,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2232,Z5980,Z2232,Z2232⟩,⟨(R u124 Z3084 124),(R Z6806 u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4571,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5527,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),Z6164,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3456,Z7091,Z3456,Z3456⟩⟩,⟨⟨Z972,Z5105,Z972,Z972⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5627 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2579 49),Z6396,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3729,(R Z7291 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4183,(R Z7569 u88 88),(R u72 Z180 72)⟩,⟨Z1165,Z5354,Z1165,Z1165⟩,⟨(R u72 Z2069 72),(R Z5773 u127 127),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6654,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z455,Z4450,Z7776,Z455⟩,⟨Z1403,Z5447,Z1403,Z1403⟩,⟨(R u12 Z2255 12),Z6020,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3158,(R (R Z6828 u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z741 15),(R Z4630 u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1552,(R Z5550 u127 127),Z1552,Z1552⟩,⟨(R u80 Z2471 80),Z6212,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3503,Z7139,Z3503,Z3503⟩⟩,⟨⟨Z995,Z5136,Z995,Z995⟩,⟨(R u98 Z1846 98),(R Z5662 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2617 113),Z6440,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3767,(R Z7336 u88 88),Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36823 ok36823)
