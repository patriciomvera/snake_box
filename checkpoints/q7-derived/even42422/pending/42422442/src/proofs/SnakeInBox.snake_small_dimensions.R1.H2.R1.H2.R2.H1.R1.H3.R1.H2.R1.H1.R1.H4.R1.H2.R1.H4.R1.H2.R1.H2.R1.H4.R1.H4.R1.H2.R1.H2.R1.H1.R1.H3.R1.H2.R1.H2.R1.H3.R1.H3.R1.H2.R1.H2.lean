import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s29182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86866519416862) (lf 7674737337554715590692) (lf 57349)) (node (lf 3825606693) (lf 6420241642551826022428) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453701) (lf 7822239241346715402292) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722499121) (lf 1130537657895387172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624254603) (lf 1008906383028650038) (lf 9003074054247129382960) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 123155772080156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269653364884) (lf 8265096208204882935862) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089087) (lf 1130537660042870852) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283283) (lf 117658683834454) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 117658348077086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305045) (lf 917580) (lf 15101305045) (lf 15101305045)) (node (lf 3473723) (lf 7231862345302922264590) (lf 3473723) (lf 3473723))) (node (node (lf 1286173) (lf 7822230218754297856024) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 7896161321232462676012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047274567) (lf 1098963530625744908) (lf 7047274567) (lf 7047274567)) (node (lf 3416479) (lf 8560027923010472411158) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 1144001175226966046) (lf 9076870031144286797860) (lf 1335435)) (node (lf 59926672416805) (lf 7822203199355556839452) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077641) (lf 1008905279020564532) (lf 15638077641) (lf 15638077641)) (node (lf 13724936101521842143284) (lf 1130533259983028262) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 774704907278172292) (lf 105564055928896) (lf 1071984262045827128) (lf 774704907278172292)) (node (lf 11879702701) (lf 9372080982320913285148) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553853078) (lf 12885524544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139654889996480) (lf 1130533264412213352) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 30238650343447) (lf 6715317487938654404632) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 1134993975838375966) (lf 4362543157) (lf 4362543157)) (node (lf 17114587351) (lf 14227996756) (lf 17114587351) (lf 17114587351)) (node (lf 3227975) (lf 7305793436785970806798) (lf 3227975) (lf 3227975))) (node (node (lf 8191210140077751713934) (lf 7896071238244798824472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 7379517380278345973806) (lf 12819292335) (lf 12819292335)) (node (lf 7584161865) (lf 1130534357884059662) (lf 7584161865) (lf 7584161865)) (node (lf 774708756306296856) (lf 936831191234314262) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 11074117765) (lf 963864884029186092) (lf 8560226090190170095654) (lf 11074117765)) (node (lf 130304007577741) (lf 7084369465202851627036) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1008905280094470196) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577880279) (lf 1062946279485440048) (lf 16577880279) (lf 16577880279))) (node (node (lf 11879440525) (lf 117658683621452) (lf 8781713136357328388164) (lf 11879440525)) (node (lf 31339638579237) (lf 7895990176750040891422) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054011318296) (lf 8265105220901695832128) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3162383) (lf 675616913677795340) (lf 3162383) (lf 3162383))) (node (node (lf 118209782161559) (lf 711652309108768792) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 7084369473998944649260) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 9371954912317672259668) (lf 1876163) (lf 1876163)) (node (lf 3359067) (lf 6494001592850987663380) (lf 3359067) (lf 3359067))) (node (node (lf 417827) (lf 116558433779736) (lf 417827) (lf 417827)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 1130537656821645332) (lf 68727060930605) (lf 68727060930605)) (node (lf 83570400452632) (lf 9076861016248450646038) (lf 83570400452632) (lf 83570400452632)))) (node (node (node (lf 11208351879) (lf 1008901984982138926) (lf 8707746005082144538672) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 9298023790048298139676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 900819988549009462) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 129752774836280) (lf 1040507) (lf 1040507))) (node (node (lf 14161207443) (lf 15033983072) (lf 9003074071839315427408) (lf 14161207443)) (node (lf 1098981675319574692) (lf 864777994974527518) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 13422690376) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 1044912086343680012) (lf 3309861) (lf 3309861))) (node (node (lf 1677910037) (lf 774702706307989528) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 8265042159511796252716) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 1130494775330652172) (lf 7852630117) (lf 7852630117)) (node (lf 3162479) (lf 7674737328758622568468) (lf 3162479) (lf 3162479))) (node (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 138550143057966) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503521126143666995246) (lf 792723704772952100) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 1008895937198424092) (lf 8781442902787499622436) (lf 1008895937198424092) (lf 1008895937198424092))))) (node (node (node (node (lf 155659) (lf 13087522846) (lf 9002902910864219226148) (lf 155659)) (node (lf 1400875) (lf 774704902915325980) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 7379562419573154644020) (lf 57729796874311) (lf 57729796874311)) (node (lf 13577312605488510795824) (lf 1130500274633703462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 900825483422752832) (lf 1044942872669356088) (lf 1155085)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 963870383332311094) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 1062958374113345606) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99516071190661) (lf 123156241973344) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 139648580960286) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803997) (lf 1008922871206674508) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 8707601871202370748430) (lf 3375425) (lf 3375425))) (node (node (lf 990878240020267148) (lf 9371756720948718764056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 747682759824424974) (lf 6912794663) (lf 6912794663)) (node (lf 3539325) (lf 6494001593950499291158) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7158066364012550996100) (lf 810742501865848876) (lf 7674638259462424887334) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 9297942725255005323292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128656485138570) (lf 117659824472116) (lf 128656485138570) (lf 128656485138570)) (node (lf 16980549845) (lf 1130538757541249062) (lf 16980549845) (lf 16980549845))) (node (node (lf 9961448981879698046982) (lf 13423370312) (lf 1108016358136594488) (lf 9961448981879698046982)) (node (lf 1466419) (lf 774706002426953758) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 1144019866924712000) (lf 5839167513) (lf 5839167513)) (node (lf 3293443) (lf 1130538761970434152) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 85772107743256) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 95669054717996) (lf 499763) (lf 499763)) (node (lf 794719) (lf 138552827412566) (lf 794719) (lf 794719)) (node (lf 3375437) (lf 8560226076996030562318) (lf 3375437) (lf 3375437))) (node (node (lf 4362330137) (lf 109961363914776) (lf 4362330137) (lf 4362330137)) (node (lf 17114325167) (lf 8264961095818015064110) (lf 17114325167) (lf 17114325167)) (node (lf 128108541542600) (lf 792718756500865044) (lf 128108541542600) (lf 128108541542600)) (node (lf 864780748853870616) (lf 1107967979624529942) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 13221798021) (lf 107213927350316) (lf 9076861025044543668262) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 7822239228152575868956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 7379562420672666271798) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 1098975076504469552) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027202703) (lf 138549404860492) (lf 8781587036667273412678) (lf 14027202703)) (node (lf 31339638464533) (lf 810734799445983262) (lf 31339638464533) (lf 31339638464533)) (node (lf 778267) (lf 1008911877164236864) (lf 778267) (lf 778267)) (node (lf 3293455) (lf 7305649320498383061004) (lf 3293455) (lf 3293455))) (node (node (lf 100615985488007) (lf 8264852997332330070040) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 7896026213243641315372) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1008923971792142422) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 7231916391796985692180) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9298059828740921819182) (lf 1630403) (lf 1630403)) (node (lf 110016382146554406048989228) (lf 85222217941014) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 734173611149213724) (lf 7305658340891777351716) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 13356032135) (lf 819754099167117364) (lf 7674737344151785357360) (lf 13356032135)) (node (lf 97318524510375) (lf 8265042150715703230492) (lf 97318524510375) (lf 97318524510375)) (node (lf 8929188018558074372242) (lf 963870381587398710) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056435) (lf 138005084799032) (lf 2056435) (lf 2056435))) (node (node (lf 29139004497941) (lf 1597552) (lf 9076870068527682142312) (lf 29139004497941)) (node (lf 1098981675319459988) (lf 864777997390446622) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1663131) (lf 8265096218100487585864) (lf 1663131) (lf 1663131)) (node (lf 3375405) (lf 8560226075896518934540) (lf 3375405) (lf 3375405))) (node (node (lf 3825410069) (lf 7084333434206809341976) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 11543347244) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 882790748511567884) (lf 15906709733) (lf 15906709733)) (node (lf 3375473) (lf 8560226080294565445652) (lf 3375473) (lf 3375473))) (node (node (lf 127005875364007) (lf 6346391615862070296604) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 954858786031042606) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1144045712696983726) (lf 882795697320525860) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 1134996726765027356) (lf 936838887815708708) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 1204357) (lf 1008895937332641822) (lf 8781587017975575740452) (lf 1204357)) (node (lf 11611234443) (lf 9297933718055750565916) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 8265006135112823734324) (lf 7047028805) (lf 7047028805)) (node (lf 16443662515) (lf 1130511269750145062) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797121270128132100) (lf 12885426211) (lf 1044943972181000248) (lf 9887797121270128132100)) (node (lf 4362477615) (lf 963856089681149980) (lf 4362477615) (lf 4362477615)) (node (lf 65426780905495) (lf 9371954895824997842998) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089213) (lf 1044949473161969744) (lf 2089213) (lf 2089213))) (node (node (lf 117108525670533) (lf 1144037461594194016) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 9298113863140357341214) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523620447) (lf 117655261069388) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 7674593210272011567118) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 1008900882047959084) (lf 8523341879) (lf 8523341879)) (node (lf 15638257831) (lf 137998239203342) (lf 15638257831) (lf 15638257831)) (node (lf 3441023) (lf 8781397859094644441110) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630618117) (lf 900827139401121836) (lf 9002803832771928522790) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 810733699934355484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 139650057355316) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443416757) (lf 1130511270421233712) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961448981879698046982) (lf 109964249923656) (lf 8781541999571487998020) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 8264916051025648255006) (lf 12282405043) (lf 12282405043)) (node (lf 6510256201) (lf 12885819456) (lf 6510256201) (lf 6510256201)) (node (lf 3514795) (lf 1130537662727225452) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301523) (lf 702645112269930520) (lf 87421443301523) (lf 87421443301523)) (node (lf 516139) (lf 7379508371979579588652) (lf 516139) (lf 516139)) (node (lf 123709958095056) (lf 139653010145376) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178833) (lf 6125057704176870785044) (lf 3178833) (lf 3178833))) (node (node (lf 6509797401) (lf 9371846792941266337816) (lf 6509797401) (lf 6509797401)) (node (lf 4362592313) (lf 864786791067549742) (lf 4362592313) (lf 4362592313)) (node (lf 15906726091) (lf 891797948303196180) (lf 15906726091) (lf 15906726091)) (node (lf 107212584878104) (lf 8781532967083465801750) (lf 107212584878104) (lf 107212584878104)))) (node (node (node (lf 4764852231) (lf 1144008871808360492) (lf 1044931877552980016) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 9371765730346996776988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513262256791060552) (lf 7896071254737473241142) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204310192311) (lf 107762541953080) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1712305) (lf 14228414548) (lf 9003056051943247773766) (lf 1712305)) (node (lf 93089501971846011145191444) (lf 9297969747952281223198) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810643) (lf 13422395464) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 792710503989641228) (lf 3391773) (lf 3391773))) (node (node (lf 6715326495144419672198) (lf 6420241640352802766872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 105564659515436) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 1135030259722092640) (lf 1925283) (lf 1925283)) (node (lf 3178857) (lf 882786895388934164) (lf 3178857) (lf 3178857))) (node (node (lf 88255274414894044026257412) (lf 9298113859841822457880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1008901980485681198) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135037413930598572) (lf 1130517865746268182) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 878297595318222876) (lf 8781397866791225835556) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 1253509) (lf 98966986162228) (lf 9002902917461288992816) (lf 1253509)) (node (lf 96218744414351) (lf 10469605404) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433429) (lf 1144014369366573110) (lf 7852433429) (lf 7852433429)) (node (lf 14020088513050675347516) (lf 936856485035114564) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 83418980840616371656237074) (lf 16913031292) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772698647) (lf 10603823134) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 9298167929425630068808) (lf 6510321741) (lf 6510321741)) (node (lf 3359023) (lf 6051207674188580175886) (lf 3359023) (lf 3359023))) (node (node (lf 10268893333) (lf 7822203197156533583896) (lf 10268893333) (lf 10268893333)) (node (lf 12953559197) (lf 94565516804140) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 936833944040112140) (lf 16443613413) (lf 16443613413)) (node (lf 3195253) (lf 9003074038853966594068) (lf 3195253) (lf 3195253))) (node (node (lf 1035927981061849222) (lf 7379409283991684235292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504384708614) (lf 9371909855430677545006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946281) (lf 936838892849070116) (lf 62129856946281) (lf 62129856946281)) (node (lf 783713201077731358) (lf 1098968476816965668) (lf 783713201077731358) (lf 783713201077731358))))) (node (node (node (node (lf 1204359) (lf 107212987826206) (lf 8781695104366632828964) (lf 1204359)) (node (lf 8633859947400709554314) (lf 7084333436405832597532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 900818889037381684) (lf 14027399367) (lf 14027399367)) (node (lf 68727329300565) (lf 1130517866820010022) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10537246853) (lf 954868679756505152) (lf 1044949469739221048) (lf 10537246853)) (node (lf 7583703085) (lf 9298167905236374257692) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568553951430) (lf 900825483691229248) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072801) (lf 1130534362313244752) (lf 2072801) (lf 2072801))) (node (node (lf 7822230220957885309074) (lf 1144052854756982908) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 9298122870339612098590) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523603999) (lf 1135030259721961548) (lf 8523603999) (lf 8523603999)) (node (lf 3260741) (lf 8560081961807954444302) (lf 3260741) (lf 3260741))) (node (node (lf 855771350710796430) (lf 7379562404179991855128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 98967723868206) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 1044920335231418382) (lf 16577781959) (lf 16577781959)) (node (lf 734172511369134104) (lf 8707655918795945803798) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 1220741) (lf 11543273516) (lf 1062940778772758566) (lf 1220741)) (node (lf 103915728511141) (lf 8264952078723155656732) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 9298113875234985246772) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298262528114529304756) (lf 1130517867491098672) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11745222791) (lf 622659) (lf 8781587035567761784900) (lf 11745222791)) (node (lf 16308953267) (lf 6715398556030482104350) (lf 16308953267) (lf 16308953267)) (node (lf 1549291054145634376) (lf 8265096213702441074752) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3244301) (lf 6051171644292049518604) (lf 3244301) (lf 3244301))) (node (node (lf 100615985504407) (lf 6420178589958019465240) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 963886876006727764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178841) (lf 7674584206371291693076) (lf 3178841) (lf 3178841))) (node (node (lf 1297089473536032792) (lf 1008889885857775640) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575601) (lf 8265006131814288850990) (lf 12953575601) (lf 12953575601)) (node (lf 9224444023324234301610) (lf 1130531059751780372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 963859940656201752) (lf 8781587010278994346006) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 1237127) (lf 900815593925050414) (lf 1107982273275691056) (lf 1237127)) (node (lf 61026184060943) (lf 7822284264148849655836) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 109963377180726) (lf 15101206729) (lf 15101206729)) (node (lf 2023657) (lf 114359611818040) (lf 2023657) (lf 2023657))) (node (node (lf 10134659219) (lf 14362001475) (lf 9076870049835984470086) (lf 10134659219)) (node (lf 134702322573477) (lf 819742001116659742) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 1135017065582264392) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 8560081960708442816524) (lf 3408159) (lf 3408159))) (node (node (lf 7896026205551489900678) (lf 774702703892070424) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575925) (lf 864785693971841068) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1130484879725854732) (lf 7315726437) (lf 7315726437)) (node (lf 3359083) (lf 1071938082557067284) (lf 3359083) (lf 3359083))) (node (node (lf 1026919682631049378) (lf 9298122867041077215256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 116559910174766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 1130534358420930582) (lf 1957999) (lf 1957999)) (node (lf 10940022812) (lf 7305703376888051138596) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 109961364422788) (lf 1144013269854871604) (lf 8781587024572645507120) (lf 109961364422788)) (node (lf 131403384938639) (lf 1134992876326453276) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 12214730806) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549869) (lf 1062957274601717828) (lf 16980549869) (lf 16980549869))) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 86868935409694) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 9372081006510169096264) (lf 8389369941) (lf 8389369941)) (node (lf 3359031) (lf 8781325797102559870990) (lf 3359031) (lf 3359031))) (node (node (lf 1286299) (lf 9297942723055982067736) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 123156845821996) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 1062934733606715404) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 738672806019235862) (lf 3187075) (lf 3187075))) (node (node (lf 7046750245) (lf 8264852999531353325596) (lf 7046750245) (lf 7046750245)) (node (lf 1035937878814244998) (lf 9372080992216517935150) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856913457) (lf 1062939679260966939) (lf 62129856913457) (lf 62129856913457)) (node (lf 819744752982736926) (lf 8560172045895129923620) (lf 819744752982736926) (lf 819744752982736926)))))) (node (node (node (node (node (lf 155653) (lf 107212987531294) (lf 8560181053094384680996) (lf 155653)) (node (lf 7046832165) (lf 6715389547731715719196) (lf 7046832165) (lf 7046832165)) (node (lf 4899528773) (lf 7896026217641687826484) (lf 4899528773) (lf 4899528773)) (node (lf 62129454063665) (lf 1130538757407031332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476787339) (lf 100066497790006) (lf 9076861030542101807152) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 10469900316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098995421161226388) (lf 954863184077553718) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529086) (lf 1130517868967493702) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86321931657349) (lf 117655261069379) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 123155906297886) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 16912449612) (lf 16980386013) (lf 16980386013)) (node (lf 3506491) (lf 7305649321597894688782) (lf 3506491) (lf 3506491))) (node (node (lf 1946329101) (lf 7896017195049270280216) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 8265096202707324796972) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 1130537656284774412) (lf 7047274535) (lf 7047274535)) (node (lf 3441021) (lf 8781388851895389683734) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597579) (lf 783720904101576748) (lf 792724797640802342) (lf 1597579)) (node (lf 59926672416781) (lf 7895990175650529263644) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747652) (lf 98963563315252) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662549) (lf 1071947981182058534) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171471) (lf 1135012670153392192) (lf 1071986461069115448) (lf 1171471)) (node (lf 12953460911) (lf 6420241643651337650206) (lf 12953460911) (lf 12953460911)) (node (lf 9076798001593970114710) (lf 954868679756578880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1071984265065775208) (lf 3162371) (lf 3162371))) (node (node (lf 47830836387863) (lf 7084252369413516525592) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 9372080983420424912926) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038111) (lf 139652204838996) (lf 14967038111) (lf 14967038111)) (node (lf 3260743) (lf 8560172033800502018062) (lf 3260743) (lf 3260743))) (node (node (lf 2080612377) (lf 8265006119719660945432) (lf 2080612377) (lf 2080612377)) (node (lf 12819292319) (lf 100067235512366) (lf 12819292319) (lf 12819292319)) (node (lf 13282160193960349040712) (lf 1130538755930636302) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 774702703288090648) (lf 1044917583901818902) (lf 774702703288090648) (lf 774702703288090648)))) (node (node (node (lf 13221601413) (lf 1008900885470511148) (lf 8707800042780114944038) (lf 13221601413)) (node (lf 130304812884133) (lf 7379517370382741323804) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 9298167918430513791028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880247) (lf 1062946277337956400) (lf 16577880247) (lf 16577880247))) (node (node (lf 14026924173) (lf 117653516156995) (lf 9076861041537218084932) (lf 14026924173)) (node (lf 64325255864371) (lf 8264925058224903012382) (lf 64325255864371) (lf 64325255864371)) (node (lf 778333) (lf 963875880890449984) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 6125057699778824273932) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 86871619387416) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 7379517379178834346028) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 1135023662652325972) (lf 1876131) (lf 1876131)) (node (lf 3391835) (lf 747678905762365460) (lf 3391835) (lf 3391835))) (node (node (lf 1351843) (lf 117657945423896) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7822320302841473335342) (lf 614467) (lf 614467)) (node (lf 62129722466349) (lf 1130493676490096662) (lf 62129722466349) (lf 62129722466349)) (node (lf 1134996726496591896) (lf 6494001601647080685604) (lf 1134996726496591896) (lf 1134996726496591896)))) (node (node (node (lf 13355835527) (lf 95668451278894) (lf 8781532981377116962864) (lf 13355835527)) (node (lf 91277957880799342247591950) (lf 9371810766343270563868) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 9298059833138968330294) (lf 16309215443) (lf 16309215443)) (node (lf 1007723) (lf 138004547862584) (lf 1007723) (lf 1007723))) (node (node (lf 7748434236364146507923) (lf 917539) (lf 9076861048134287851600) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 105563719991326) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056403) (lf 138551887888456) (lf 2056403) (lf 2056403)) (node (lf 3260711) (lf 1062926485121597452) (lf 3260711) (lf 3260711))) (node (node (lf 3825410071) (lf 9297933715856727310360) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 900814490990870572) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 792718755963994124) (lf 7315693637) (lf 7315693637)) (node (lf 3244399) (lf 8560181044298291658772) (lf 3244399) (lf 3244399))) (node (node (lf 3691372583) (lf 1134990677303492632) (lf 3691372583) (lf 3691372583)) (node (lf 8412670170696942895236) (lf 139649654702126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773485231) (lf 1130500274499485732) (lf 140203773485231) (lf 140203773485231)) (node (lf 1008913529384468508) (lf 9076590807967389319204) (lf 1008913529384468508) (lf 1008913529384468508))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954849988058832926) (lf 9076689887159191650340) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 105565196386356) (lf 7047028807) (lf 7047028807)) (node (lf 13577312604388730732592) (lf 91269867438118) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 42334217805837) (lf 900827140743299136) (lf 1062957271447273528) (lf 42334217805837)) (node (lf 3288719405) (lf 954848890426392604) (lf 3288719405) (lf 3288719405)) (node (lf 7986667591) (lf 9371909859828724056118) (lf 7986667591) (lf 7986667591)) (node (lf 17114783935) (lf 1130533262130511942) (lf 17114783935) (lf 17114783935))) (node (node (lf 117108257235077) (lf 123158389456992) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 7896161313535881281566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353181) (lf 116555749425228) (lf 16980353181) (lf 16980353181)) (node (lf 3408193) (lf 8781388847497343172622) (lf 3408193) (lf 3408193))) (node (node (lf 990895282651873428) (lf 7379517368183718068248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523358271) (lf 963864885774172204) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 1130494775464869902) (lf 16040927463) (lf 16040927463)) (node (lf 3359103) (lf 747680005273993238) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1089541) (lf 819749701120606252) (lf 8560081975002093977638) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 9371729701549977747484) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162635) (lf 123157382692916) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980549813) (lf 96767425577008) (lf 16980549813) (lf 16980549813))) (node (node (lf 1215988393071165446) (lf 963880284506996808) (lf 7674737355146901635140) (lf 1215988393071165446)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 6510272585) (lf 116561118134336) (lf 6510272585) (lf 6510272585)) (node (lf 3326211) (lf 1071986461069115419) (lf 3326211) (lf 3326211))) (node (node (lf 84023517438318590189256710) (lf 7822122132363240767512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499755) (lf 7895990184446622285868) (lf 499755) (lf 499755)) (node (lf 794705) (lf 139652339056726) (lf 794705) (lf 794705)) (node (lf 3391821) (lf 8781587005880947834894) (lf 3391821) (lf 3391821))) (node (node (lf 6509813785) (lf 7896107267041817853976) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 819750797209681966) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 1130500273425743892) (lf 7449976939) (lf 7449976939)) (node (lf 864774695835664408) (lf 7305793441184017317910) (lf 864774695835664408) (lf 864774695835664408)))) (node (node (node (lf 1105927) (lf 1135001675037114412) (lf 882802288551723056) (lf 1105927)) (node (lf 8707655931444491223180) (lf 7896026204447548293148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 864791189114060854) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 1130537658700693552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1450125) (lf 138551552344140) (lf 9002947965552190685254) (lf 1450125)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007691) (lf 9298167925027583557696) (lf 1007691) (lf 1007691)) (node (lf 3195157) (lf 7674584201973245181964) (lf 3195157) (lf 3195157))) (node (node (lf 118208171532423) (lf 711652311524687896) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 8264961094718503436332) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 9371954913417183887446) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 7305703368091958116372) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 11677564974) (lf 1663171) (lf 1663171)) (node (lf 139104127639725) (lf 137998776074262) (lf 139104127639725) (lf 139104127639725)) (node (lf 878288799225069596) (lf 7674593222366639472676) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 1253511) (lf 12080930868) (lf 8560181059691454447664) (lf 1253511)) (node (lf 105015240155303) (lf 900805694897848348) (lf 105015240155303) (lf 105015240155303)) (node (lf 1744981) (lf 1008906378532192310) (lf 1744981) (lf 1744981)) (node (lf 2056427) (lf 138005219033144) (lf 2056427) (lf 2056427))) (node (node (lf 46731190542357) (lf 16912449571) (lf 9076870070726705397868) (lf 46731190542357)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 954873079682203720) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391789) (lf 8707800028486463782924) (lf 3391789) (lf 3391789))) (node (node (lf 204821) (lf 7379481339386699038744) (lf 204821) (lf 204821)) (node (lf 8389107741) (lf 954857684640301100) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 1130511268005314572) (lf 16443580645) (lf 16443580645)) (node (lf 3408241) (lf 8781587009179482718228) (lf 3408241) (lf 3408241))) (node (node (lf 819750800901554310) (lf 6420178592157042720796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027664485213765386246) (lf 9298113871936450363438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 131407344877742) (lf 1130511269615927332) (lf 131407344877742) (lf 131407344877742)) (node (lf 774708756708950046) (lf 1044925280483213348) (lf 774708756708950046) (lf 774708756708950046))))) (node (node (node (node (lf 1335429) (lf 1008913529518686238) (lf 9002947946860493013028) (lf 1335429)) (node (lf 15772000427) (lf 9371720694350722990108) (lf 15772000427) (lf 15772000427)) (node (lf 7047094345) (lf 109963242962996) (lf 7047094345) (lf 7047094345)) (node (lf 16577880275) (lf 891803996086911014) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 12886237248) (lf 1062958370958917688) (lf 10537246859)) (node (lf 7583703087) (lf 9298122869240100470812) (lf 7583703087) (lf 7583703087)) (node (lf 135804116164759) (lf 1135007169977909302) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089185) (lf 1130531063778312272) (lf 2089185) (lf 2089185))) (node (node (lf 117110136348821) (lf 138549404860528) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 9371900839435329765406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 1135024762163740748) (lf 6510338079) (lf 6510338079)) (node (lf 3178821) (lf 7231916388498450808846) (lf 3178821) (lf 3178821))) (node (node (lf 2080563215) (lf 8264961083723387158552) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 9298167914032467279916) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 882790748645785614) (lf 16577847527) (lf 16577847527)) (node (lf 3473791) (lf 792716001547780118) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630683653) (lf 94568939356204) (lf 9076590809066900946982) (lf 4630683653)) (node (lf 97318390292645) (lf 98966515908636) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 7896161325630509187124) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664461493) (lf 891809493645049904) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671480971) (lf 1144024264971190339) (lf 9002902928456405270596) (lf 10671480971)) (node (lf 12148170899) (lf 774706004842872862) (lf 12148170899) (lf 12148170899)) (node (lf 6510256153) (lf 138551351017536) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 1108015261108060268) (lf 3547567) (lf 3547567))) (node (node (lf 100615582834835) (lf 9297861658262689251352) (lf 100615582834835) (lf 100615582834835)) (node (lf 417835) (lf 810742496027377708) (lf 417835) (lf 417835)) (node (lf 843877) (lf 16912449648) (lf 843877) (lf 843877)) (node (lf 3244369) (lf 738671706507608084) (lf 3244369) (lf 3244369))) (node (node (lf 6510092317) (lf 10201169944) (lf 6510092317) (lf 6510092317)) (node (lf 4362575929) (lf 105564793733166) (lf 4362575929) (lf 4362575929)) (node (lf 15906726059) (lf 1130512368053829652) (lf 15906726059) (lf 15906726059)) (node (lf 10939990040) (lf 7674737329858134196246) (lf 10939990040) (lf 10939990040)))) (node (node (node (lf 4764917767) (lf 810743601377476654) (lf 1062946276330897456) (lf 4764917767)) (node (lf 1433647) (lf 7379562406379015110684) (lf 1433647) (lf 1433647)) (node (lf 1513271052884082760) (lf 8265006136212335362102) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9372058511608756486326) (lf 138001863180344) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114361021612172) (lf 14227767363) (lf 9076843028238220197958) (lf 114361021612172)) (node (lf 93091568025198314593337364) (lf 819741998700740638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 954873077803089992) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 7231916387398939181068) (lf 3490077) (lf 3490077))) (node (node (lf 7895918115861830975622) (lf 6641602569237720039448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056347) (lf 7822284272944942678060) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 1144037459111051360) (lf 1990819) (lf 1990819)) (node (lf 3211625) (lf 936830091722686484) (lf 3211625) (lf 3211625))) (node (node (lf 99517413499013) (lf 9371900836136794882072) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 95665028431918) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 130307833233580) (lf 1130531059885998102) (lf 130307833233580) (lf 130307833233580)) (node (lf 864780749122306076) (lf 9076545771971115532324) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 1646725) (lf 98963563241524) (lf 9076689893756261417008) (lf 1646725)) (node (lf 131403384971431) (lf 963856087936237596) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 116560447045686) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050675216444) (lf 1130517868833275972) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 83418980840614172431630340) (lf 17046683683) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 954849988058906654) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 9371954905720602493000) (lf 8389402717) (lf 8389402717)) (node (lf 3457327) (lf 6124994650483552600078) (lf 3457327) (lf 3457327))) (node (node (lf 10268885140) (lf 7895990173451506008088) (lf 10268885140) (lf 10268885140)) (node (lf 16980123837) (lf 1135001672419475500) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 1130517865075179532) (lf 15906676933) (lf 15906676933)) (node (lf 3252619) (lf 9076861015148939018260) (lf 3252619) (lf 3252619))) (node (node (lf 8486322024707295297670) (lf 711654508132024348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 1008901981559586862) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129856946257) (lf 1130517866685792292) (lf 62129856946257) (lf 62129856946257)) (node (lf 878297595452440606) (lf 1107975676205924388) (lf 878297595452440606) (lf 878297595452440606))))) (node (node (node (node (lf 1335431) (lf 1134996726899245086) (lf 9076843009546522525732) (lf 1335431)) (node (lf 1417261) (lf 7379481341585722294300) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 9371846808334429126708) (lf 15638012103) (lf 15638012103)) (node (lf 68727329169461) (lf 1044926383417786406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11610988677) (lf 963875879145463872) (lf 1062963868517138488) (lf 11610988677)) (node (lf 62126769446957) (lf 9371954881531346681884) (lf 62126769446957) (lf 62126769446957)) (node (lf 999917328870719638) (lf 109964048269376) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072769) (lf 1130537660848177232) (lf 2072769) (lf 2072769))) (node (node (lf 7822230218758660702340) (lf 5829873772398985314328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 1008893185466564638) (lf 4362543159) (lf 4362543159)) (node (lf 15101321431) (lf 1144037459110920268) (lf 15101321431) (lf 15101321431)) (node (lf 3293509) (lf 8781442890692871716878) (lf 3293509) (lf 3293509))) (node (node (lf 999886538786652302) (lf 864774696439644184) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 7822230230848925761582) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 1130531059349127182) (lf 16577781927) (lf 16577781927)) (node (lf 878287699444989976) (lf 8781442895090918227990) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 1351813) (lf 13087637548) (lf 8560172046994641551398) (lf 1351813)) (node (lf 97318390243469) (lf 810733702350274588) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 9371900851529957670964) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 1044931880975925296) (lf 2023543) (lf 2023543))) (node (node (lf 11745353871) (lf 1597516) (lf 9002947964452679057476) (lf 11745353871)) (node (lf 16308920467) (lf 783713201681711134) (lf 16308920467) (lf 16308920467)) (node (lf 1549291054145634328) (lf 954868681635692608) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3260685) (lf 6051198665889813790732) (lf 3260685) (lf 3260685))) (node (node (lf 118208171548823) (lf 6641539518842936737816) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 9298122900026426048596) (lf 1892581) (lf 1892581)) (node (lf 3211609) (lf 8560027921910960783380) (lf 3211609) (lf 3211609))) (node (node (lf 303139) (lf 83570400526360) (lf 303139) (lf 303139)) (node (lf 12953559217) (lf 864786793483468846) (lf 12953559217) (lf 12953559217)) (node (lf 1941613) (lf 1062934734143586324) (lf 1941613) (lf 1941613)) (node (lf 1008895936929988632) (lf 8707908120375079010326) (lf 1008895936929988632) (lf 1008895936929988632)))) (node (node (node (lf 1368199) (lf 95668450983982) (lf 7305793455477668479024) (lf 1368199)) (node (lf 25841409253391) (lf 7896071240443822080028) (lf 25841409253391) (lf 25841409253391)) (node (lf 15034097864) (lf 7822320307239519846454) (lf 15034097864) (lf 15034097864)) (node (lf 2007273) (lf 138002668585016) (lf 2007273) (lf 2007273))) (node (node (lf 12013707411) (lf 14362894422) (lf 8707908152260916215888) (lf 12013707411)) (node (lf 134702322573461) (lf 9297978755151535980574) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 1144024264971223112) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 882782497342423052) (lf 3490079) (lf 3490079))) (node (node (lf 7896026205551422750854) (lf 94568200896536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 9298023798844391161900) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 738675560435449868) (lf 7852597349) (lf 7852597349)) (node (lf 3195245) (lf 7674728321559367811092) (lf 3195245) (lf 3195245))) (node (node (lf 1026915284114751620) (lf 9371909843336049639448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 117659421818926) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856929839) (lf 1130537656955863062) (lf 62129856929839) (lf 62129856929839)) (node (lf 10469531676) (lf 7674638258362913259556) (lf 10469531676) (lf 10469531676)))) (node (node (node (lf 1138699) (lf 864791194952532022) (lf 8707908134668730171440) (lf 1138699)) (node (lf 131404458745999) (lf 1144000075715411996) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470204565) (lf 138550679928886) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980484317) (lf 1130533261996294212) (lf 16980484317) (lf 16980484317))) (node (node (lf 117108257235091) (lf 963886881576763476) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 1134993975838081054) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 14227767372) (lf 8389369933) (lf 8389369933)) (node (lf 3424567) (lf 6125057700878335901710) (lf 3424567) (lf 3424567))) (node (node (lf 1302683) (lf 9371729699350954491928) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 11543642156) (lf 12684992669) (lf 12684992669)) (node (lf 15369543845) (lf 1130533258238197772) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 7231862349700968775702) (lf 3219847) (lf 3219847))) (node (node (lf 3825606695) (lf 711654510547943452) (lf 3825606695) (lf 3825606695)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856716849) (lf 1062939682415673380) (lf 62129856716849) (lf 62129856716849)) (node (lf 864780749256523806) (lf 8707745998485074772004) (lf 864780749256523806) (lf 864780749256523806)))))) (node (node (node (node (node (lf 155655) (lf 10940039198) (lf 8707755005684329529380) (lf 155655)) (node (lf 7046897701) (lf 7084324429206577840156) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577312605488510992464) (lf 792724804284579878) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624270987) (lf 1135007172595253302) (lf 891820483057057848) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 138548935098396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002017000365523092) (lf 9298113876334496874550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 1044943975603830854) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99516339658901) (lf 1135024764781297750) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418983) (lf 10604118046) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 17046683724) (lf 15101304989) (lf 15101304989)) (node (lf 3522875) (lf 7674584203072756809742) (lf 3522875) (lf 3522875))) (node (node (lf 85837127663780156267462668) (lf 8264952076524132401176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 954857686519414828) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 1130485979371716622) (lf 7449927751) (lf 7449927751)) (node (lf 3473789) (lf 9002749780780306956310) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1335443) (lf 783720897659125804) (lf 7231916401692590342182) (lf 1335443)) (node (lf 59926403915789) (lf 8264925057125391384604) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1135006070465986612) (lf 7181279307) (lf 7181279307)) (node (lf 16443662517) (lf 1130534359494672422) (lf 16443662517) (lf 16443662517))) (node (node (lf 25840603750411) (lf 109964249628744) (lf 1099008059235991608) (lf 25840603750411)) (node (lf 12953460909) (lf 6641602572536254922782) (lf 12953460909) (lf 12953460909)) (node (lf 6510272597) (lf 963875879145537600) (lf 6510272597) (lf 6510272597)) (node (lf 3260675) (lf 1130534363923857512) (lf 3260675) (lf 3260675))) (node (node (lf 47830433718279) (lf 7379400274593406222360) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825639449) (lf 7084333445201925619756) (lf 3825639449) (lf 3825639449)) (node (lf 17114587295) (lf 123159664394326) (lf 17114587295) (lf 17114587295)) (node (lf 3293511) (lf 7674737325460087685134) (lf 3293511) (lf 3293511))) (node (node (lf 4362330141) (lf 864774698855563288) (lf 4362330141) (lf 4362330141)) (node (lf 17114325175) (lf 7822239238048180518958) (lf 17114325175) (lf 17114325175)) (node (lf 15638257865) (lf 1130493676355878932) (lf 15638257865) (lf 15638257865)) (node (lf 810737553325326360) (lf 1062931982679736342) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 11074183301) (lf 94568939651116) (lf 8781587019075087368230) (lf 11074183301)) (node (lf 130303739076749) (lf 819740899189112860) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 9371954894725486215220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114783959) (lf 1130533260654116912) (lf 17114783959) (lf 17114783959))) (node (node (lf 1450127) (lf 10939662412) (lf 8560226107782356140102) (lf 1450127)) (node (lf 29140480991253) (lf 9297942726354516951070) (lf 29140480991253) (lf 29140480991253)) (node (lf 761931) (lf 9298122889031309770816) (lf 761931) (lf 761931)) (node (lf 3244303) (lf 738667308461096972) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 7822131139562495524888) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 100067101294636) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1144030862041284692) (lf 1925351) (lf 1925351)) (node (lf 3473755) (lf 8707610881700160389140) (lf 3473755) (lf 3473755))) (node (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 8265042160611307880494) (lf 680003) (lf 680003)) (node (lf 68726792429613) (lf 792718756635082774) (lf 68726792429613) (lf 68726792429613)) (node (lf 1144003925751349272) (lf 747687701855387684) (lf 1144003925751349272) (lf 1144003925751349272)))) (node (node (node (lf 11208417415) (lf 1135002774548742190) (lf 9002893910262034235440) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 900805692481929244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 9371846809433940754486) (lf 14430134419) (lf 14430134419)) (node (lf 2072827) (lf 130852286480440) (lf 2072827) (lf 2072827))) (node (node (lf 1220629) (lf 1335408) (lf 8781713156148537688168) (lf 1220629)) (node (lf 1098977826827436180) (lf 7896071241543333707806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 139651399532616) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 8560181039900245147660) (lf 3309863) (lf 3309863))) (node (node (lf 204823) (lf 9371720692151699734552) (lf 204823) (lf 204823)) (node (lf 8389107765) (lf 9298059827641410191404) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 1130500272888872972) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 8707754996888236507156) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120685952352403462) (lf 1143997876692451352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 7896161322331974303790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773452463) (lf 90170355810340) (lf 140203773452463) (lf 140203773452463)) (node (lf 89620667564060) (lf 882795691481956388) (lf 89620667564060) (lf 89620667564060))))) (node (node (node (node (lf 1106053) (lf 954870333990141982) (lf 8560226089090658467876) (lf 1106053)) (node (lf 7181033515) (lf 8264916049926136627228) (lf 7181033515) (lf 7181033515)) (node (lf 5436416069) (lf 7822284277342989189172) (lf 5436416069) (lf 5436416069)) (node (lf 7986913395) (lf 137999849816102) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887652997285959254020) (lf 105558217089088) (lf 1071964470836232248) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 9371900838335818137628) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839052823) (lf 1008906379606097974) (lf 5839052823) (lf 5839052823)) (node (lf 17114718399) (lf 1130534361642156102) (lf 17114718399) (lf 17114718399))) (node (node (lf 117110136316053) (lf 1135030262339436640) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 8265096195010743402526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 1135023662652096588) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 9002749776382260445198) (lf 3473729) (lf 3473729))) (node (node (lf 990895282651873420) (lf 819738700165857304) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 9298122878036193493036) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 1130500273023090702) (lf 16577798375) (lf 16577798375)) (node (lf 3383707) (lf 8560036930209727168534) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 8707655927592038826022) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 7084360458003596869660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 12080513076) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443547861) (lf 138000520904752) (lf 16443547861) (lf 16443547861))) (node (node (lf 1215997189164187654) (lf 1008916278633300040) (lf 8560181070686570725444) (lf 1215997189164187654)) (node (lf 3691405331) (lf 7822194193255813709854) (lf 3691405331) (lf 3691405331)) (node (lf 6510272537) (lf 117660629778496) (lf 6510272537) (lf 6510272537)) (node (lf 3416479) (lf 1130534364192292972) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546404981246148614) (lf 7895909108658213191704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499739) (lf 8264925065921484406828) (lf 499739) (lf 499739)) (node (lf 15101321425) (lf 15033303136) (lf 15101321425) (lf 15101321425)) (node (lf 3457357) (lf 9076861011850404134926) (lf 3457357) (lf 3457357))) (node (node (lf 6510092319) (lf 8265042148516679974936) (lf 6510092319) (lf 6510092319)) (node (lf 9371810785588483047582) (lf 9297978763947629002798) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 109412288176133265261412394) (lf 137998641856532) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 878307490654584856) (lf 7674728322658879438870) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 1543626759) (lf 1135014320024813612) (lf 891809487940681776) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 8264961085922410414108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 105565330604086) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 1107982275759226928) (lf 16577650871) (lf 16577650871))) (node (node (lf 1712269) (lf 139648916504652) (lf 8707908146763358076998) (lf 1712269)) (node (lf 64325255864341) (lf 8264952079822667284510) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608356753915930) (lf 1135012667536048192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3277077) (lf 8560027917512914272268) (lf 3277077) (lf 3277077))) (node (node (lf 118209782210711) (lf 9297870665461944008728) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056371) (lf 9371765739143089799212) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1135024762163953750) (lf 1990891) (lf 1990891)) (node (lf 3195235) (lf 8707655917696434176020) (lf 3195235) (lf 3195235))) (node (node (lf 3557138469) (lf 8265096191712208519192) (lf 3557138469) (lf 3557138469)) (node (lf 1728707) (lf 954858784151928878) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 1130511268676403222) (lf 139104127590573) (lf 139104127590573)) (node (lf 774708756574732316) (lf 8560036937906308562980) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 1646727) (lf 13087703092) (lf 8707755012281399296048) (lf 1646727)) (node (lf 97318524477583) (lf 9298059818845317169180) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852433477) (lf 100063074943030) (lf 7852433477) (lf 7852433477)) (node (lf 2072701) (lf 891820488761327684) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 16912769148) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796967) (lf 7896107270340352737310) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 9371900862525073948744) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 9076861010750892507148) (lf 3457325) (lf 3457325))) (node (node (lf 3825410069) (lf 783709903146827800) (lf 3825410069) (lf 3825410069)) (node (lf 12953559221) (lf 963864884029259820) (lf 12953559221) (lf 12953559221)) (node (lf 15638241477) (lf 891797947766325260) (lf 15638241477) (lf 15638241477)) (node (lf 3457393) (lf 8707908119275567382548) (lf 3457393) (lf 3457393))) (node (node (lf 1035927981531652258) (lf 6641539521041959993372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 9371900848231422787630) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139654017663150) (lf 891802896575283236) (lf 139654017663150) (lf 139654017663150)) (node (lf 774706001822973982) (lf 1062939679261130788) (lf 774706001822973982) (lf 774706001822973982))))) (node (node (node (node (lf 1597573) (lf 89620801781790) (lf 9076734923155465437220) (lf 1597573)) (node (lf 11745452171) (lf 6641611578635998052380) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 7822320306140008218676) (lf 13490512069) (lf 13490512069)) (node (lf 9224480056519836713138) (lf 1130512369261789222) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988683) (lf 12885450816) (lf 1071965570347876408) (lf 11610988683)) (node (lf 62126769446959) (lf 9371909845535072895004) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976533143) (lf 1144014369366868022) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089153) (lf 1062963871671484496) (lf 2089153) (lf 2089153))) (node (node (lf 6641530511650192507012) (lf 138551552344176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 8265105202209998159902) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604055) (lf 1144031961552699468) (lf 8523604055) (lf 8523604055)) (node (lf 3195205) (lf 7305703364793423233038) (lf 3195205) (lf 3195205))) (node (node (lf 86441664369572064459407374) (lf 819738702581776408) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 9371954890327439704108) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 1130511268139532302) (lf 16040911047) (lf 16040911047)) (node (lf 3506559) (lf 7305703369191469744150) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630814725) (lf 107213927055404) (lf 936839987327336486) (lf 4630814725)) (node (lf 130304007577771) (lf 7822230220953321111580) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 8265096207105371308084) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664330421) (lf 1130512369932877872) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11745222795) (lf 622627) (lf 8560226106682844512324) (lf 11745222795)) (node (lf 16308936883) (lf 9297933719155262193694) (lf 16308936883) (lf 16308936883)) (node (lf 5704851481) (lf 139650862661696) (lf 5704851481) (lf 5704851481)) (node (lf 3178765) (lf 1130538762238869612) (lf 3178765) (lf 3178765))) (node (node (lf 118207768879251) (lf 9371648634557661675544) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558540946620442) (lf 98967589650476) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942181) (lf 17046683760) (lf 942181) (lf 942181)) (node (lf 3342673) (lf 7231862348601457147924) (lf 3342673) (lf 3342673))) (node (node (lf 6510092313) (lf 954846689524023320) (lf 6510092313) (lf 6510092313)) (node (lf 4362543153) (lf 7822284274044454305838) (lf 4362543153) (lf 4362543153)) (node (lf 16040943819) (lf 1130517865612050452) (lf 16040943819) (lf 16040943819)) (node (lf 10201096216) (lf 8560181045397803286550) (lf 10201096216) (lf 10201096216)))) (node (node (node (lf 4765048839) (lf 819750800632234030) (lf 1071953475719856176) (lf 4765048839)) (node (lf 26941189316623) (lf 864776895462899740) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271053890756680) (lf 864791191529979958) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023669) (lf 108862053597240) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 14228676692) (lf 8781713137456840015942) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 7822239229252087496734) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056413) (lf 1008916274136842312) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 7305703363693911605260) (lf 3522845) (lf 3522845))) (node (node (lf 7896026205551489900690) (lf 6715389545532692463640) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9224227824150015983770) (lf 7896071249239915102252) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 9372081019704308629600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3228009) (lf 1044916484390191124) (lf 3228009) (lf 3228009))) (node (node (lf 125906229502117) (lf 8265105198911463276568) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1135002771931103278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 138554371817644) (lf 1062934734277804054) (lf 138554371817644) (lf 138554371817644)) (node (lf 878307490923020316) (lf 792723698129174564) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 13490135173) (lf 1135006073083625524) (lf 8560226095687728234544) (lf 13490135173)) (node (lf 131403384971407) (lf 1008892084881031196) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726246480931749908) (lf 117659958689846) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050138345532) (lf 1044942876092203076) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 83418980840616371656237060) (lf 17046986878) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424767508503) (lf 963857187447865374) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321693) (lf 1135017065582559304) (lf 6510321693) (lf 6510321693)) (node (lf 3391797) (lf 6493929531958414721038) (lf 3391797) (lf 3391797))) (node (node (lf 237595) (lf 8264925054926368129048) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 116559775957036) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 1044920335097200652) (lf 15906676901) (lf 15906676901)) (node (lf 3309943) (lf 6125057705276382412822) (lf 3309943) (lf 3309943))) (node (node (lf 3288653861) (lf 86871887822876) (lf 3288653861) (lf 3288653861)) (node (lf 127008023044231) (lf 9298167915131978907694) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856946225) (lf 1044925283906158628) (lf 62129856946225) (lf 62129856946225)) (node (lf 810737553727979550) (lf 7305793448880598712356) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 1597575) (lf 1134993975838007326) (lf 9003074047650059616292) (lf 1597575)) (node (lf 24741897609229) (lf 783712102170083356) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 12080218164) (lf 14027399365) (lf 14027399365)) (node (lf 13724936101522781667380) (lf 1130531060959739942) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 11611119757) (lf 1008911880586788928) (lf 1071971067906097208) (lf 11611119757)) (node (lf 7583834161) (lf 1134992876326748188) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951382) (lf 8265042170506912530496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980385985) (lf 1130538760359821392) (lf 16980385985) (lf 16980385985))) (node (node (lf 7822230220957885309060) (lf 6346382606463792283672) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 9298167906335885885470) (lf 35737953558553) (lf 35737953558553)) (node (lf 17114603743) (lf 117661971955796) (lf 17114603743) (lf 17114603743)) (node (lf 3162439) (lf 882783596854050830) (lf 3162439) (lf 3162439))) (node (node (lf 999903581552459926) (lf 105563317338136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 8264952088618760306734) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 1062934733740933134) (lf 15503777959) (lf 15503777959)) (node (lf 734173610880778264) (lf 9076590800270807924758) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 1613957) (lf 954857684640227372) (lf 8560181054193896308774) (lf 1613957)) (node (lf 130304007577765) (lf 9297969746852769595420) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 8265105214304626065460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826975031351) (lf 1130531061630828592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206178758790) (lf 116553870311491) (lf 8707908145663846449220) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549285556453179416) (lf 9298113881832055013440) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3293453) (lf 666609714423037964) (lf 3293453) (lf 3293453))) (node (node (lf 100615582834823) (lf 7084261376612771282968) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 810742498443296812) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 9371909876321398472788) (lf 1925349) (lf 1925349)) (node (lf 3277145) (lf 8707601874500905631764) (lf 3277145) (lf 3277145))) (node (node (lf 319523) (lf 1134990677303197720) (lf 319523) (lf 319523)) (node (lf 106115624304816) (lf 9371810776238875213870) (lf 106115624304816) (lf 106115624304816)) (node (lf 62129722712141) (lf 1130533258775068692) (lf 62129722712141) (lf 62129722712141)) (node (lf 1008913529116033048) (lf 8781695096670051434518) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 1630343) (lf 11678277678) (lf 7674728336952530599984) (lf 1630343)) (node (lf 61026049777679) (lf 8265006121918684200988) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 7896107283534492270646) (lf 5839167571) (lf 5839167571)) (node (lf 16510779624) (lf 127553751547960) (lf 16510779624) (lf 16510779624))) (node (node (lf 14161191059) (lf 15033720928) (lf 8781695128555888640080) (lf 14161191059)) (node (lf 134702322458773) (lf 9371765731446508404766) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 117661166649416) (lf 2056415) (lf 2056415)) (node (lf 3244321) (lf 891789696731381772) (lf 3244321) (lf 3244321))) (node (node (lf 1253401) (lf 7895981166252251250712) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 900814488574951468) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 1130493675819008012) (lf 7047258181) (lf 7047258181)) (node (lf 3244397) (lf 8707745989688981749780) (lf 3244397) (lf 3244397))) (node (node (lf 1026919682161262724) (lf 1008889886931681304) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276696404162) (lf 123156980039726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129856897071) (lf 747687708499165220) (lf 62129856897071) (lf 62129856897071)) (node (lf 13087506460) (lf 8560081973902582349860) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 1006739467) (lf 100066497495094) (lf 8781695110963702595632) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 116558702215196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653364932) (lf 139650191573046) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980484285) (lf 1071964473856475204) (lf 16980484285) (lf 16980484285))) (node (node (lf 99516339626131) (lf 116555749425219) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 1144001175227039774) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241755165) (lf 14362001484) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 6493992582353198022670) (lf 3359035) (lf 3359035))) (node (node (lf 1269907) (lf 810731500911099928) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 138550008840236) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1071941932861472780) (lf 1892455) (lf 1892455)) (node (lf 3375485) (lf 7305649325995941199894) (lf 3375485) (lf 3375485))) (node (node (lf 7046832167) (lf 9297870667660967264284) (lf 7046832167) (lf 7046832167)) (node (lf 1035945575395639430) (lf 7379517383576880857140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695761) (lf 1130533259848810532) (lf 62129722695761) (lf 62129722695761)) (node (lf 864777994370547742) (lf 9002893903664964468772) (lf 864777994370547742) (lf 864777994370547742)))))) (node (node (node (node (node (lf 548871) (lf 10603749406) (lf 8781541981979301953572) (lf 548871)) (node (lf 7046897713) (lf 7379472334386467536924) (lf 7046897713) (lf 7046897713)) (node (lf 5436416071) (lf 9371765743541136310324) (lf 5436416071) (lf 5436416071)) (node (lf 13577312605488510992432) (lf 792724802137096230) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7453250302387237781643) (lf 1144014371850010678) (lf 936856480001851448) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 139648446742556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653250196) (lf 8265105215404137693238) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544365527102) (lf 1130531063107223622) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117108525703317) (lf 1144031961552699459) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 138549069316126) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 963886874261880908) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 8560027918612425900046) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 810731503327019032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 9298113870836938735660) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 738675560569667598) (lf 7986798663) (lf 7986798663)) (node (lf 3506557) (lf 9076536757075279380502) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597587) (lf 878297596391964716) (lf 7305703377987562766374) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 783712104586002460) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 116560312827956) (lf 15772246155) (lf 15772246155)) (node (lf 139104664576181) (lf 1130537658029604902) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25840603750407) (lf 13422362691) (lf 1108015258624950328) (lf 25840603750407)) (node (lf 105564995961004) (lf 7084324430306089467934) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167561) (lf 1008911876090331200) (lf 5839167561) (lf 5839167561)) (node (lf 3285391) (lf 1130537662458789992) (lf 3285391) (lf 3285391))) (node (node (lf 47832447000599) (lf 702645109854011416) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 783720898263105580) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 14362214486) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 8560181040999756775438) (lf 3342663) (lf 3342663))) (node (node (lf 6509813789) (lf 9371810764144247308312) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 7896026214343152943150) (lf 12819226783) (lf 12819226783)) (node (lf 15638241481) (lf 1130494775867523092) (lf 15638241481) (lf 15638241481)) (node (lf 819744752580083736) (lf 1071939182068695062) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 13221666949) (lf 94565516730412) (lf 8707908129171172032550) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 100066027552796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1135006070466281524) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 1130534360165761072) (lf 17114783927) (lf 17114783927))) (node (node (lf 1712271) (lf 13087146060) (lf 8707800060372300988486) (lf 1712271)) (node (lf 64324987412517) (lf 9371729702649489375262) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 9371909865326282195008) (lf 761883) (lf 761883)) (node (lf 3260687) (lf 7231862344203410636812) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 7895918115857467949080) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 7822239236948668891180) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 9372081013107238862932) (lf 1990887) (lf 1990887)) (node (lf 3490139) (lf 792714902036152340) (lf 3490139) (lf 3490139))) (node (node (lf 1400995) (lf 10201464856) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 900815590502498350) (lf 1614019) (lf 1614019)) (node (lf 68726792233005) (lf 1130500273559961622) (lf 68726792233005) (lf 68726792233005)) (node (lf 1143997876692082712) (lf 7231871364596804927524) (lf 1143997876692082712) (lf 1143997876692082712)))) (node (node (node (lf 13355901063) (lf 1144009973803499566) (lf 9076680886557006659632) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 109961632350236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309182611) (lf 12214435894) (lf 16309182611) (lf 16309182611)) (node (lf 2089211) (lf 138004682096696) (lf 2089211) (lf 2089211))) (node (node (lf 29138736029715) (lf 917571) (lf 9076861061328427384936) (lf 29138736029715)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 7896161336625625464904) (lf 2056395) (lf 2056395)) (node (lf 3326247) (lf 8707754992490189996044) (lf 3326247) (lf 3326247))) (node (node (lf 3825410071) (lf 6715398552731947221016) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 9371846803936382615596) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 85221546852364) (lf 6778560549) (lf 6778560549)) (node (lf 3309935) (lf 8781541973183208931348) (lf 3309935) (lf 3309935))) (node (node (lf 100617059360903) (lf 9372080980121890029592) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 8265096203806836424750) (lf 1630279) (lf 1630279)) (node (lf 139654017663206) (lf 137999715598372) (lf 139654017663206) (lf 139654017663206)) (node (lf 107212853608476) (lf 891802890870915108) (lf 107212853608476) (lf 107212853608476))))) (node (node (node (node (lf 1138821) (lf 963859941058854942) (lf 8707800041680603316260) (lf 1138821)) (node (lf 11745468587) (lf 774704905331245084) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 7896071253637961613364) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443662547) (lf 882796796832153638) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474035109892) (lf 107215269232704) (lf 936857579513495608) (lf 9887797112474035109892)) (node (lf 62125695688749) (lf 8265105201110486532124) (lf 62125695688749) (lf 62125695688749)) (node (lf 7986667543) (lf 9298167919530025418806) (lf 7986667543) (lf 7986667543)) (node (lf 9408965512754617893054) (lf 1130537660177088582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99516339626117) (lf 1144037459110920227) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986125593821334) (lf 954849989938020382) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338135) (lf 1144030862041055308) (lf 6510338135) (lf 6510338135)) (node (lf 3522881) (lf 9076536752677232869390) (lf 3522881) (lf 3522881))) (node (node (lf 8117414155484147122316) (lf 100065759117336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 9371909854331165917228) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 85221681070094) (lf 15638257863) (lf 15638257863)) (node (lf 3408255) (lf 8707610882799672016918) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483134469) (lf 864785690951942188) (lf 8781442903887011250214) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 7379508363183486566428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551710789) (lf 138550545711156) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547829) (lf 882802294390292528) (lf 16443547829) (lf 16443547829))) (node (node (lf 1215997190170861574) (lf 1008916280780783688) (lf 8707755023276515573828) (lf 1215997190170861574)) (node (lf 7717969971) (lf 7895981169550786134046) (lf 7717969971) (lf 7717969971)) (node (lf 5839069209) (lf 123158187999296) (lf 5839069209) (lf 5839069209)) (node (lf 3482023) (lf 1099008061853302892) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279848181766) (lf 8264843990133075312664) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1007677) (lf 9297942734051098345516) (lf 1007677) (lf 1007677)) (node (lf 15101305041) (lf 138553498501216) (lf 15101305041) (lf 15101305041)) (node (lf 3490125) (lf 6051207677487115059220) (lf 3490125) (lf 3490125))) (node (node (lf 4362313753) (lf 900803495874592792) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 9371765740242601426990) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 882786895388696596) (lf 16040960235) (lf 16040960235)) (node (lf 83567984533528) (lf 8560172038198548529174) (lf 83567984533528) (lf 83567984533528)))) (node (node (node (lf 2617368583) (lf 1144008874291871788) (lf 936845484885475376) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 9297978754052024352796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 7822284278442500816950) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204310323415) (lf 1130538758212337712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14027202701) (lf 139646433067075) (lf 8781695123058330501190) (lf 14027202701)) (node (lf 64324987297813) (lf 810734801861902366) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827037) (lf 1144019866925006912) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 8781388846397831544844) (lf 3277079) (lf 3277079))) (node (node (lf 118209782145159) (lf 9371657641756916432920) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 864785691555921964) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 9372081014206750490710) (lf 1925315) (lf 1925315)) (node (lf 3309923) (lf 8781442893991406600212) (lf 3309923) (lf 3309923))) (node (node (lf 6778363941) (lf 954846691403137048) (lf 6778363941) (lf 6778363941)) (node (lf 1613893) (lf 963865983540887598) (lf 1613893) (lf 1613893)) (node (lf 138554371817700) (lf 1130512368188047382) (lf 138554371817700) (lf 138554371817700)) (node (lf 783715955829489692) (lf 8707610890496253411364) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 13490135175) (lf 1008905283517022260) (lf 8781541988576371720240) (lf 13490135175)) (node (lf 131403519221927) (lf 9371846795140289593372) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704818709) (lf 1135007169977614390) (lf 5704818709) (lf 5704818709)) (node (lf 14020088513050675347548) (lf 1130512371275055172) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 8265042151815214858270) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321749) (lf 1008916275210747976) (lf 6510321749) (lf 6510321749)) (node (lf 3506477) (lf 6051198666989325418510) (lf 3506477) (lf 3506477))) (node (node (lf 466969) (lf 95667712540696) (lf 466969) (lf 466969)) (node (lf 12953559213) (lf 1008900880974053420) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 1130512367516958732) (lf 15638241445) (lf 15638241445)) (node (lf 3482023) (lf 8781695095570539806740) (lf 3482023) (lf 3482023))) (node (node (lf 1035923583015338118) (lf 7084261378811794538524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 9298122879135705120814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139654017630382) (lf 1130512369127571492) (lf 139654017630382) (lf 139654017630382)) (node (lf 783715955963707422) (lf 1071946878650089508) (lf 783715955963707422) (lf 783715955963707422))))) (node (node (node (node (lf 1138823) (lf 86868935335966) (lf 8707908128071660404772) (lf 1138823)) (node (lf 15772016811) (lf 6715398554930970476572) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 8265042163909842763828) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007157) (lf 936839992360697894) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 13087801408) (lf 1107994367903711288) (lf 95118293049483)) (node (lf 4362477613) (lf 1008892085954936860) (lf 4362477613) (lf 4362477613)) (node (lf 135804116066455) (lf 9372080996614564446262) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114603713) (lf 1130533262801600592) (lf 17114603713) (lf 17114603713))) (node (node (lf 7822122132367603810436) (lf 139648916504688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825655861) (lf 963857189192777758) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 123152819290188) (lf 6376054815) (lf 6376054815)) (node (lf 3227973) (lf 7674638246268285353998) (lf 3227973) (lf 3227973))) (node (node (lf 105014031999119) (lf 9371765728147973521432) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 7379508373079091216430) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 1130512367651176462) (lf 16040911015) (lf 16040911015)) (node (lf 3539327) (lf 8560081966206000955414) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1155205) (lf 11544059948) (lf 1044926379994841126) (lf 1155205)) (node (lf 130303739125925) (lf 7896017197248293535772) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 954862084565925940) (lf 44535388872717) (lf 44535388872717)) (node (lf 134705544077493) (lf 936845489918836784) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480967) (lf 1335372) (lf 8707800059272789360708) (lf 10671480967)) (node (lf 12282388627) (lf 9371720695450234617886) (lf 12282388627) (lf 12282388627)) (node (lf 6510157849) (lf 7896161332227578953792) (lf 6510157849) (lf 6510157849)) (node (lf 3195149) (lf 1130538762775740532) (lf 3195149) (lf 3195149))) (node (node (lf 87421443301511) (lf 6346391613663047041048) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 7822230229749414133804) (lf 1564861) (lf 1564861)) (node (lf 942183) (lf 139654889193596) (lf 942183) (lf 942183)) (node (lf 3424597) (lf 7305649324896429572116) (lf 3424597) (lf 3424597))) (node (node (lf 1297089471254331416) (lf 963853888912982040) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 11806208975238779568176) (lf 7896071250339426730030) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040943787) (lf 1044920335634071572) (lf 16040943787) (lf 16040943787)) (node (lf 13087473688) (lf 8781541974282720559126) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 1171591) (lf 864786796906020910) (lf 1098975073886732336) (lf 1171591)) (node (lf 61026184060967) (lf 105563585773596) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396716473473078755400) (lf 9371810780636921724982) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896681) (lf 138001997414456) (lf 16577896681) (lf 16577896681))) (node (node (lf 1543675923) (lf 14362632278) (lf 9076861042636729712710) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 8264961087021922041886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810587) (lf 109958679593032) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 7674638245168773726220) (lf 3359007) (lf 3359007))) (node (node (lf 7896026202252887867526) (lf 7084324427007554584600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 8265006130714777223212) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 698139315498287116) (lf 1876069) (lf 1876069)) (node (lf 3309929) (lf 1062930883168108564) (lf 3309929) (lf 3309929))) (node (node (lf 810742502000967812) (lf 963853890657894424) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 1144009971320061998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138554371768492) (lf 1130533258909286422) (lf 138554371768492) (lf 138554371768492)) (node (lf 107212853313564) (lf 7231916400593078714404) (lf 107212853313564) (lf 107212853313564)))) (node (node (node (lf 1646745) (lf 1144013272338382900) (lf 8707800048277673082928) (lf 1646745)) (node (lf 105015105872015) (lf 85769423781916) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470319301) (lf 123157516910646) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852565098911132447113276) (lf 1130531062973005892) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86321931657363) (lf 17046683715) (lf 86321931657363) (lf 86321931657363)) (node (lf 30239992635415) (lf 1008893184392658974) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820749) (lf 1144024264971518024) (lf 6241820749) (lf 6241820749)) (node (lf 3424565) (lf 675618013189423118) (lf 3424565) (lf 3424565))) (node (node (lf 253979) (lf 783709905562746904) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 117659287601196) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 1130531059214909452) (lf 16443547845) (lf 16443547845)) (node (lf 3449251) (lf 6493992586751244533782) (lf 3449251) (lf 3449251))) (node (node (lf 3825524773) (lf 7895918118056491204636) (lf 3825524773) (lf 3825524773)) (node (lf 963880284776317062) (lf 9371954891426951331886) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129856913489) (lf 1130531060825522212) (lf 62129856913489) (lf 62129856913489)) (node (lf 810734798842003486) (lf 7674728330355460833316) (lf 810734798842003486) (lf 810734798842003486))))) (node (node (node (node (lf 1204363) (lf 1144003926154002462) (lf 9076861023945032040484) (lf 1204363)) (node (lf 26941055082509) (lf 95667980976156) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 954862082686812212) (lf 15638012101) (lf 15638012101)) (node (lf 13724904574675183108148) (lf 1062940781927301158) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 95118293049477) (lf 1008913531800387648) (lf 1062977062656868408) (lf 95118293049477)) (node (lf 106114751783085) (lf 1144000075715706908) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108003719927611542) (lf 900825486107148352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1843393) (lf 1062977065811017832) (lf 1843393) (lf 1843393))) (node (node (lf 1237015) (lf 6420169582758764707864) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 9371954882630858309662) (lf 3825655833) (lf 3825655833)) (node (lf 15101321375) (lf 123159530176596) (lf 15101321375) (lf 15101321375)) (node (lf 3211591) (lf 1044913185855307790) (lf 3211591) (lf 3211591))) (node (node (lf 999903581552459918) (lf 7822284261949826400280) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 7084369475098456277038) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 1071941932995690510) (lf 1908841) (lf 1908841)) (node (lf 878288798956634136) (lf 891795194289520662) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 10000375941) (lf 963864889196724268) (lf 8781541983078813581350) (lf 10000375941)) (node (lf 130304812916909) (lf 9371756723147742019612) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 963869283820683316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13798700558169410289718) (lf 1062946276330831899) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1171597) (lf 116561319460940) (lf 8781695121958818873412) (lf 1171597)) (node (lf 1482805) (lf 7822203200455068467230) (lf 1482805) (lf 1482805)) (node (lf 1549291054145536024) (lf 9371900858127027437632) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3326221) (lf 6051207673089068548108) (lf 3326221) (lf 3326221))) (node (node (lf 118207768879239) (lf 7379409281792660979736) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 9298167936022699835476) (lf 1990885) (lf 1990885)) (node (lf 3293529) (lf 9076536755975767752724) (lf 3293529) (lf 3293529))) (node (node (lf 352291) (lf 1143997876692156440) (lf 352291) (lf 352291)) (node (lf 565315) (lf 900815588086579246) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 1130534358286712852) (lf 68727060930637) (lf 68727060930637)) (node (lf 89620399128600) (lf 9076843001849941131286) (lf 89620399128600) (lf 89620399128600)))) (node (node (node (lf 10134610055) (lf 13087653934) (lf 8560172052492199690288) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 864776897878818844) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150867) (lf 8265042165009354391606) (lf 14430150867) (lf 14430150867)) (node (lf 1024123) (lf 138004279394360) (lf 1024123) (lf 1024123))) (node (node (lf 12013723795) (lf 15033172035) (lf 8781713142954398154832) (lf 12013723795)) (node (lf 846776247694688404) (lf 7379562407478526738462) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826971) (lf 123158724870216) (lf 1826971) (lf 1826971)) (node (lf 3277089) (lf 936825693676175372) (lf 3277089) (lf 3277089))) (node (node (lf 31337759301653) (lf 8264916047727113371672) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389140541) (lf 109962706092076) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 747682759690207244) (lf 7047258149) (lf 7047258149)) (node (lf 3309933) (lf 8781532965983954173972) (lf 3309933) (lf 3309933))) (node (node (lf 8412526040113556504708) (lf 9298167903037351002136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954873085387358340) (lf 11677859886) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826572574767) (lf 1130494776941264932) (lf 69826572574767) (lf 69826572574767)) (node (lf 954870333855924252) (lf 8707655926492527198244) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 9597722763) (lf 12215148598) (lf 8781713125362212110384) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 117658213859356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 7896161326730020814902) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9335178535360133824700) (lf 1130534361507938372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117108525670547) (lf 1144030862041055299) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 116558836432926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 15033172044) (lf 8389369885) (lf 8389369885)) (node (lf 3391803) (lf 738668407972724750) (lf 3391803) (lf 3391803))) (node (node (lf 1269899) (lf 98966247473176) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 139649520484396) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 1130534357749841932) (lf 7449944167) (lf 7449944167)) (node (lf 3391869) (lf 7674584207470803320854) (lf 3391869) (lf 3391869))) (node (node (lf 7046897703) (lf 9371657643955939688476) (lf 7046897703) (lf 7046897703)) (node (lf 1646665) (lf 100067638165556) (lf 1646665) (lf 1646665)) (node (lf 62129722695729) (lf 1071946881670430756) (lf 62129722695729) (lf 62129722695729)) (node (lf 878307491057238046) (lf 9076680879959936892964) (lf 878307491057238046) (lf 878307491057238046)))))))
set_option maxRecDepth 524288 in
private def p29182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c7f483e91f9622ac32c90149157162402a848b05e622ac8f743e9878207142c881f105d60c1c80a858709160fa4455c7250e921dd431f860d23fd057e7f4900107823dfc0298167091a057c7e5858905e22bb20afc8ab20023dfc0af848d1fd2059c2d28df1038a07c40f7812b0742275c90d8fdb240e3c140cc8193128d486e1da82991342001c4ae48ab80ee057e7bf8fe9115605740af8f39007201e2455cf7f200222ac7e58fe905e2162402983c1091a2bb61f787230eca1b3c09781fb1fb626ae06291f291573dfc80081c50b2207c4455812b135522ae2c881c503e240040958f7f091a22ac2c881c503e207bc1d0807102e62bb405a802901b619641864aed9efe37c4782819903262bb2095c64d093d002602883c1091a064c1f7812b0e4200243b986c501510f8e1e383e2a433097490bc3ed015a477439052158a120622909c53d0bd5484627084db0931483e1de920d867609f2905c3c700860f82904c5ab0b91481e1369178a40b15242a580288dcb1b9439252038b0a0fb2900c48907f91d363bd874d0a7147fe32d9012a3fb19341fe51fb8b5e174a8fcc5af0bd547de17581f0a3eb085c1aa51f383263c128f8c1c503e147be1e0858709160fba8f6cfdb04de07ba8f5c3ab23d314940ce51e7a2861c7a372c7490dc947968c78750a33b0efc2b2846d07b112861e484152339127e24f84d90941478e0349158a3c3117c24e51d788de0f622f7c3c70bdd04ae1e083ef0256475c39149ab891a26aa8efc05900f10c462cc805d07f50c3e1878341062147763b986c4a3b700440068150a3b300340a951d78eca1b3a174c06307f10b96174833905c9475628091d38a3614c28a0c0692281474609d85230939473e0838509090105661af835906b62cfa0aac159003205528e6c1c30082075a8e5c0d90229175e28085308bab175c29e85d4a3931e14376c76f0dd9471e32a9012a38b195424051c3841609920cfc33d066e147c0cf41f387460e9c0f951c187420c228dfc0d902a546f629d853d0bd146de2b985d6a20f099433091069ea705bc0b58f528dd746dc37551bb81b2046a8dcd07720f217c483a5199866a46643be51b78f021e3a88ec17b223a13aa8d6c0ff235946d61e3850107c946ce3cb8705866a1c4438251b185fe46be3c886fb8eee1bea8d6c50921d906360bc818c8d1b1a341cd85e8a357147c29851a98e3e1dc63bd8770a34f071c1088028a34b0e6c1de51a38b120fb61e083eca3430ac41aa519f838a165c2aa4731a31e1cc26e0ce690592370239bc7830eee1cda87ec65f21f9467601e83e2a3371554334861309d546663c686fca32f0e1c1db519586be19c28c9c4f30cdd0f5e1df83d6a3230f041f4518f8ef21c724f8ca5313e206a449246718cbe19c2337c65f0cdd463632f83650ce1183e334860ea3170efc2ae840f07ad46262f5820f06a9183e30784eaa30f036408b5109833a0eac1d385ec898b0e8c884444586d2171c33a419d82f60672220c441098a1112314c6650a0e18a433f411d89f616fc87e41198232004408e51858012000c21b808ea307011c1ef516980ce460a003c29f22510006003800122d1460e1e484970b320ff28c0c3a90d1d45fe2b785a8a2fb07140f7517b838a16740f7447988ee11e42755179838a16440f742b985720d528bbc6310cb9105e1e484170b1e0fea39ec2b106151a9e353873d097945960bc91648d1f199c3475175838a07aa89bc3c7038601240144005800a000489b46cb8ef61b2a3b0c7790ec1367e6d08d9f09d545ce2bd804907c11c6e3a4871aa26f03cc89b84bca2e3105c8b7c58f22c545b606d8354a2d705fc043426984d609a41aa5169897a44e41ec51678eca1cf28b2c4eb067e063a1fbc3c907ed458e1e483f8a2b30f248ac42d985b215e43088638a2c30cec141515f8aea174a8aec01f02a1456e2d785e6a2b316741fc51578b3607c28aac0d902a1454e2f8906ea2a30dec0c5514f822203fc014410b81f6042c014418b8a12062a8a6c3c907f9452e1e4859d07f945260e2859d03e5451e38b86b98ee61ae28a2c509020e121a366c7650d991d763b9875ca26f44dc36551438ef61c528a0c59d03e144fe3ae87730e2d44f63c086eaa26705e4899513b897a44e638a91378ef61cea899c50b226544d638a877b0ea544ce1bf818ca26307347ee512f8b5e17423b6c76d0c1144b637b87770f051e2e107827e8a8f151c2a685e68eff14ec29e85e68d5b1dfc2e086ad0ed6182a3b6c78b0f1a1da2357c6af0ed944661b39118a25743d43be512986de0ef2194c32905fd449e1a48286a24b071c0e48354a247083c126510b8cbe442a368c7810da1448688883b6a23f0d7c1ad8b64a23b03840ce46f58f021bd287dd0fb0c15446e2e0822ca23313fc2e08674a22f0ac4889511586be0d745365113841e0dd41aa5111a1f21c2a887c377020a43b2886c18d03120ddc08d510b89fe19ca884c17b027206722f7c57707c517b62f685450bdd1c3e3cb83b70d671acc38751078d0e44163c986f38ede1bca378c78d0de1440e06c8028a20305ec0cf50ff88be120287ec6090cea43ee3b590f98f021dfa36bc78d0dad43de3ca86db8e961b6a87ac78d0f1543ce19c830aa1e30db41de50ef8f161e3438446b18d621b4a0c5c179020e062a876c1790315) (ReplayFast.packedGroup 6 0x622798c48b1fc51e363c08fdd03f63f323c0c1ff040e3f0a3bdc26f0ef3165c8be4777881a101c7fa47738a561d3c534876f03fe3cec0c18ecc8edf3cc40c18ec28d9b0bac0aa400b8d9a002a3b2c9a3129206944974759926206cc4d2474f8826101c801474b8b3a0fea3a4c58f07f5047632f811c8e8f05e488641f382f607ca3a2c36922351d0e2c585a88dfb17d437e44458cbe111233bc65f0ced07460dd81d0830b05d40c243d3877e0f4a1eac3bf07a906560bb819483cb06f40f243ef87820fba341c6610d051a2633086888d0b1984342472f8cbe4462339c65f0ce50fc61e083f08ceb197c33a46878cc21a1a388c41122ad1b5638886d48e031d2c38047078e961cba355c7070d551afe38386be8d531d2435447258e921c92364c7490d911af63a486bc8e5b1dbc39646f78eee1bda37fc7810dfd1a963c086a48e571e0439545ad8f1a16b23a0c78d0e811be63c686f88dbf1d9436f47338ee61cca36ec7730db91ade3bd86b68d471de435145ad8eb216b229cc74f0a7113363a284cc8e831d0426647018e8e133237fc74309990cd638083348d4b1bfc19a400b8d4a002a351c6a300151aa6354800a8d571aac0054f058a9a1742765c179242937ce02892029be314148d5431187920c42174c3c905d11c7602a91a28e2b0f1c8c140078736001a30ac59122fd038e0be80e2885319a430a4219838e08620f6c1c503d90f2e1e58428830f05e40c3418982f206220c7c179031d077e0e181de83bb070c0ee41d9838607620edc1c303b50f7e1e383de87cb0f1c1f245b98cd616e21fdc3c907f50af60e482bc88d30f3423441d78386075a0cdc17b033506860bd81a0833305ec0cc467f8cca19fa33ec36b22150f861e383e087bb0f1c1ee44978b32125a1fec069229109b61e3917283df014402a8efa83d70d241a1830a810f00a42a481ee8097117c24c4009810e400400480511e0a012c7f4820704d902a60988028810f07ac04380a900b245649134087a3ee3f2c2ce8715015201641e48039038a03640148fe922d20ff424a8ecb02e237c40258df3040e1c748a081ef1fb64044181814d042a460406582a304d2021c26985310cfa26944ee81ad129519f602585f1201e19f43504ecb809609448fe471d838a02a402c804b040e47b238ad1f71f96167402584151fee0ffc1e480a900b23ce423791570e2a1dec39d91d68d9f02cc014426d818a3f6a054cf7f0152014c8009227009a3c142ce920104a3016c0e2826d03dd02a6913805b001202a42ce900c8497092c19d82508d87193432e412fa33a44e426040b18be2168a054c04b1fd21c74004805d0b3a458c0549201038a00242ce805d03de09b4782826b04a645041758f7f1fd2059c1e480750d864054186848f056e00a403d8193025e1b3c3b286c701611b0e0e280090b3a01748f991408153002402e80a91fee00f420a8078815348040e280090b3a01740f7826d1e0a09ac12991411efe3fa40b38df101960a8c0cc8ecb032601f401880a9127a1b0c190877b12761c54158919d238e0c32900c04b1fd247f61038fdaa3e70f248fe51d7a40212f28abc03323ad445e02e89ab8b2a458a381c5af0b9d1b9e2b9920a8da70e8488b41f18da60cd43a58702801300240f5c16f1fd1035e38386e68013012c7f4871d1fd200249118fda8013016c0e2804b200216041e0840b01ae00240b88f7f091a0fbc39187650d9e07ac2cd81f103de0bac13691f3025d07ae02590010816035c00481711efe12342c083c107de1c8c3b286cf1fd2405417a89ab025d00268fb8fcb00b6071402590010816035c2c083c11fd2455c7bf848d07de1c8c3b286cf24463f6c0628f050012064c129812f05d607aa8abc05b0072012c2cf807922ae108c32e83c70aee11ec1f246c58e421dcc36280aaa457060c04752298a424602913cfcb23ef012c0ff8fe881af40040258fe901ae1c760ff8fca81af012c2058f390b020f040e2805b0e3a40542cd92271efe12341f787230eca1b3c8fb80d6a44f3ce438e90152027016c8ab471d8096102c24591ef0e3a1de439c84bd08d611c423790131fee15dc912c3c7007a0f92911c2070095488602d8078a2af0714183915683e707140f98198a3af0efc2ae91d6a40f0f04903521f80d2452a90ec48d19b90f661df83d8a43716041f65207891a0fba0b0c08109d504b62d884ea81af035c0b0812ca01b0ffc8b144978792019c24b83fa8dcb163c1fc404b8dca40342c7804b07fe0fe61e4805d07f11d6e3bd875a8dcb40041e0804b07fe40347f484031fee15b490380c51e0a01442d4857d0b22162c2c68fcb202240540de825d09160bcc0f286e507e1481e8068fe91fb6486c2c89206a437012c2018ff7201a0ffc8ff520783f63f2a8ffc56d0b5147ee0c881528d831de436047638ee61d8a37ec2230ac610ec904415f8f1a1bf419a404b82be01740254aed82ca00224b5c93f15da25aa025c04b02bd2bb61d38198809740041e0804b1fd2016402d80571efe3f2c78282f10b12059c24683ef0e461d943678193025d22ae2b491fa87d70f041f543e9877e0fa20afd00d02be1dd61e4858f08360fe239fc1c5228118fe326830e890f05c403c415f82be4032241c48309a2121a1f4c46f006612f439d873f0ef61d2438a877507b214d431f415fa002)) (q (ReplayFast.packedGroup 6 0x3f3c2b9803d0a560f9423584c102de3f12355c02d0d553cee0048f7d03264802766c33b031937b623583e484831b04135842307fe00241208feb20061c7439087230e66459c01e852b02de1144260846b07ca15cc065901708723b32120c26b0d82108c6f682408e6b15642fe85a28483002413583ff0a56013c01e873503fe3f9c38e87210e464774399916708aa17dc2fe8fef1fda15cc2d785d307ca09042358ec5098201f40b280ab1ef2064402c91be8e6b09ac1ff83110e6937b6360826b02ba0ffc004852b0e6a07fc0b88fe71ef21c7424692448e6b002429581ff1fce3ccc38e872322ce130425f847109163fc432a8ff28d8309ac1ff8009082a1b047e680cb0a563f1c76191c724651b06135841500ba0ffc00486c11e0e3c042c1855d01963ae44c591430ea6168c2fb896b1e151afe228808f0d7e1cd2360c04f037a09ac20a805d07fe00248ab91fb22d23fac0658ecd0d823e040b382f123ee491a360c437006201f41df8ded0d8211ac23786b51e76023c01c8181230d37b61df807d086e1b046f6516983fe032c2959168a3f701dc13551699d8a468c91951579ff207fc7f24ded8e260f524b5c59522991b0636086a3015603548fd47778a0211fa3b9c16705ea123c4c8455787561494880431182d605bc799426b862209ac3bb877312d50c462ab805b0eee09ac3b98079007a00dc01c874b001237b4188498b806245a22abc7730aae1ddc135896b9bda3bc22abc26b0ee61ddc2ab8ded2491155e3bb826b0ee6155c6f68f748aaf1dcc1358777131648544b580510012032c38e871f0e42450c8ee85571bdb26a466e8127024631649208aea8aaf3afc03e80ad04ba3e0c3a185570ada3dec018915692d73df46f68fc9032605944b5498b93163bec78381ff1dfd262e3b987772496490c135924c92d724fc4b5819903c60e8c4c5524b84d61ddc925924d82ca26a2925c0cb24461ddc3b98f7d1eea3afc028871d00fa1c848ee80ab23ef47f48f981ff23ed491e4a19241131d489e2c18589200548062958165138a3e144a14777801248043bb521d83320e8c1d39174a3cf0dc4876474f873a0662135d22304d63c0c3b98ef1091a1d3c66e426ba48e1d3c1358773019648748f3922700123de47bb852b076a442c66f521d84d61dcc3a79223019647b490e92499ef23dd40fd8f76a48f488c3a7826b0ee6032c923921d2281491e7bc8f81040e3dda922c72322ce12fa921cf751f0207f47bb52418746066291fc2b301c51d3e004874f0eed48d65ed812917451d3e13580370e9d479e02d859103e5443615b80e28f1b1e347f58fc503fa3f522f7c6c507d90c4675f8f7d1ef617bc03e8031086e014404786b50d72463c38b910c84d709ac3b980090eee48fc75c8f011de20c447818053091a479c78380090eee48d28f3c0310b0245a48f383eea47f002413587770ee648fc295819319be3e14575523f80123afc7bd843719a148f626d8530a477016c3bd5239891a123c8055237886e48ce018916908a2460e39987168eef1ddc02e8749230509ae3b9826b240200249198f07246b1dcc7789215243a3c0a919cef102ba0c447818053091a16041f7872322ce48c629584be86233bc402e83110e963c3c77d82fb091e0c3c62e426b84d648be2b6922d807a0f82913c19315d517be2f78ebea237069464d4f858a3e066a797cec903063cda2f7c1831e5d09ae0049223240200f43b9817308f617bc02d80d30ef609ac57591fd223601442c0819307da3e147c1918f0ab617dc3a885a28bdf1dcc91192010bde33742468f811ef207fc7ba45efa0063f9c0ff8fc888f711ec2f7522380ba0fda90ac05d0e91480e29281a0a40300f43a7d00f0012480402e874ea40300241fb874e84d7066413583a322e947fe6f68def09d547f60c98f80a3ef064c7ba51f383263de28ebc2f105e63e1a8abc43707ad44361eb85338a660fb23b9d1d700b21dcc008815702a60e8c8ab80092202147c886515780b2455c3a48773007a1ddc00451ed9f923f9c0fd8fd8a2af475c02c87730022055c0a983a3001200f401b9157007226a488084cf0a3e062466f81b114cd45068a08fe6a3af01c43b9515780b2455a8e3cec3086e3f1a8d1cfe5086e3b128abc3f722ae400c2078ff4a307104c2068ff88ee70164004877307ee460c7f3840719ba122c32c8ff2a30701641fb8773001201e40b8874f1dfe3fac7f38f330a5601442c083ed0e3e1c848a187330e2211547f285fd202a3fb28b9c73108a9406630185fb203145a621b918aa2af10242008ff8a02b15cc1f0501187420c2a3b9c05900120fdc03c817120221dcc886869f202945262c585a90d261dfa80accdd193640541da90131e623f628a0cfd92233081c801477380b20fdc03c8171202200240658773221a196c34f82e519360c846095015a02a326a3b9c3f700121dcc809877b19ba446c245901b2232408288dd003200e44662fb8ce0a21b14ac66f477380121dcc80a910b8d3e326a80ac3210636304c62c82e50562195416f833706151dce3b98189030e133c19b83712202337c64d81ad15d54046004874f0eee403e2b683e0a01b16448ff5001812600a27fbc78f21f21cba7f4c0d9237e055c7edc3a31f97147c8804f7f9352326c0d781b50646299c66f8c130a0a0ddc0c64f398a0a) (ReplayFast.packedGroup 6 0x3f042c381930d761b7c0db44bf818a3cb413580d121c6032c776804d1ee605ac0c1852b005a06e486b805907d6161c35d9167214e07fc25f90e709121d222c3c04d1ee6032c77680c51e5a03448718773218609b4917901f03f2439a0dcc07d009e1c7438f87210d6e477436e808d015a06e410d8253075e0a9a25cc23b03b51156029848d08a31a9c39143d58076075a135c26b07fe104c20390e70dca435a026c0c51e5a00e40268fc102e212e486b805100b2034406590e31dda14ac203807d23be0f54824923b21d637cc39091dd0e6602b422a82530bee45e487343d580fa101c028817100b200e438e84510e421c8c21b91dd22ce430c055841f0322439c8df848903f2407c2bd83d48973016406880cb21c63bb4295807907d7438c1ff84150836430c91b90e6809b0134135c0d121c5013613590e7018a3cb40c980cb1dda01f402690d707d301743ba404d809a101c24686c507d509ae0628f2d0326013420980cb1dda01f413590d70b0217ba135c11f018a017413590492476487487585f7160909ae0ff90a68483036436791be811f09e43bc405380a6481a03dc07b09723c0c8fd808f04823bc2047d1fb00f612e4781808f04d600248098f0f0b0e016c1ff852b09161b1c7838591083e47c47808eff05d605bc4ea83e91fd23bba363d0131e1e122c29585870d8e48ec77e82071dfd1b1e78585f722e646421f7c48d1ef10f0630185f71fc10c4615882de83e7166c8be40d7842e1552057c19309222c0203dc08f00b609ac06b83e7001201ec1e784230b2245f412983ff0a560c4432c80af03e63e1a188c48d0d8e0fba0f9c0510b0e45a4576816f1ef102be02880af1fe605bc1e08f3f02e23aea057c051091645a40ae83111fd2349203dc26b011e035c004807b00a2016c1ff852b03e6164420f917d1fca094c0b791691ffe404c39c8f7b015e1234363c6c722ce3afa0f9c0090a5601447f5816f0e4e45a480d90131f0247f40f9848d16011c9e2be859b07da455c80d407b81ae00241f3808f04d60ffc2cf8423007a0f1c028858107da1c84399807b0c0626e203dc58100a20fb4390873300f61c662fb89b88a6715142e7407b80a20fb439191670e42477402d81c50a6645f412980af015a064403d807d00521c643b7877b15da3dda38cc05b0a6647c48098133237e0c4438c8f3124611c6602d877b01963b3a299c5970b363fbc810816f0a56122c25f40d789723f9c8fd808f00b6035c25c90030b2205bc2998f7d03e6064c4a38659247114ce06b826b097205bc8fd808f2006016c20f853281af035c2cf84b9051245021f7c04d07dd035e047805b01ae09ac047805b23f61c6490f9003083e3cec299816f1fcd1c66047805b0ef6002425c90070bee3f9c0b789c68d5744d42d144b9a43e023a06bd14b1fb1023e06b8efb011e3bf40fd8efe87ab37b425c40d787aa00248fd808f04d6035c7e186ab1f9a19647e28fd302de122c4e146ab80a20ffc2c0860307da1c84260c7331371035e004808f07aa47ec13583ff0d56107c38c80510b121c7439091dd0e4e035c12a84c103f647cc05749b98a5611523b7c1931f051ce60c98f7a8e331c7439380d70e4247747eb852b08a210d47ef871904823dda38cc58900a21304129825d1fc21b362c591f88d5709ac1ff83d50e3a1c9c06b872123ba162402891fb0d56095405784c103fa47f2260c4c1015d1aae0478fdd03fe3f5232bd183131514ce004852b1d763fd4004852b1e6e11bc4e289c10a02175c26c847e87ab09ac04783d5083647b2260c1910d9a07921f7c193015d0f56047878c848312340b289c2811f09ac120841b011e3bec78181ef0b1209ac20d8f0307fe00241ea8ef1091a3afc8fb83ee87ab0024135852b083e3c0420d8f0307fe14cc0658eb9006210dc7f8805907aa11bc7778fe913710f56260913907a9114638e873108a114ce0ae81711dde00cc23784c10e761ce48a1918f233a47bc78686571e1d023e13582410836023c7e4805100120ffc2998f75091a0fac8fb8ebe8a6709ac0478241083e3f1c004852b00ee0ffc02c80cb1d86471c03e80311e5e1dbc35f43c1806611bc260873b0e72450c8c7853307b1023e120808f001209ac0de804f07fe1c74393872123ba1ccc3919167078201dc20f806d01961aac38c848d1d7f14ac0b284be8d571c7439191670e421ccc29584510d5605bc8d146ab8d563aee7f489c48ee700cc03e843724551c6675f852b086e1142355c52b08a2130421b846f1d750f061e0841f07fe14ac38c806d01963b1c03e80ab0322064c7bd91bf02a63cd406a86aa8e33057426084bf091a122c7bd8fff02e23cd423886571ff9023e02781bd04d6090420f841b07fe00247fa807300ee01b4065852b1d9201f40188437011e3cbc7be81650e323c243b9471980620efc38987170e321a8c35c9167098203548c2846b0302045a3b9cfe71efa402c18787729e5f3fa467f4f09a33a195c804408f9d9200c479b8f2f08de023c8a383d48d830e941aa42418d8209ac21182411df63c1c781922703de3c228fbd1670e453c26004803d04d60ffc7845169a3de455e24592449e1314ac1f68723231e459c3a887351e1215cc1f2846b09823fc60b78efe848309ac360842307fe00241208fcd1f9201442c083ed0e46463c8b387510e6a))) (q (q (ReplayFast.packedGroup 6 0x336427984f919d12d865b08b6716ca13cc1499134940f1a5434d9147140e0a3c8a0836906ce29b28abc105030d44d61c985190bbe44d45b08b6516ba16fc89cc44d0ed944d62ef8cd90b820da489c4cd999e233642e19134a29715d40ed51418bbe0e4c8a08a6919e244ee27f913aa283177c1c99140940f2d840d38a06a28f29bc0d38cf2a283069c53684f32277170489cd0490ce944d62269020a0370e6c80d46d586ce3cc430d86d50f12402a881c4fb0ce943ee10589d4a1ef2d9c2e18cdaa0430a3c64e4bc5a35e1a224d7c1290d1243dc0ca492595d60b54492869b0d3e1a545e28cef035626ba5e2c9a903562d846788cf305320da42e083970a3243ac5e2820b0bbe1a1c3c78793227a1bcc81050eb86e2439e1cd82a30779438e0af86e90451435e0329174924b2bac34f8924935b15d40ec4925a1ae24940d389aca1af068c0d58a68a187198432f8cf8a14f078c12f42c5858a0612841c0e5030d4126105877d0f0a1bc437690218d5e098411481f90c0d407e2bc85750cfd406e15190f0a01b082c147822ca017171c27d8676a01313ec222500786fe062a7f2c1e723813f361c5868498bf0d9430d867285ab0b5457544ed8bbe047216ac2d509da326a60bc37b013a061c07b81031e02134c0358029234e1a74062916a915b026c4564bbf864224fe14e83b6915f177c34348ad812a00a2445c2b105c513b60d284ed05aa3f9445747838e021e1a276c2d5127e266427646f7a24219ca276c37b035a0e240d2888b1f9a26b40c69133030e45442768cf101ca041408180f719d2305c30d832106be19cc3c486b30f061bdc4568ced05ae0edc15581cb0512317c5df829117893ff61558fef8c3633b27f4c3b7222219d27f2c99914cd3c1e783843c9f8346bc3424f81821a1202676c3651f0219ca66ac57707c12f2628290ec93330dec4cc4bc388c2038a5dfc20f0742091c04a8029172f079c05c827c9333141478048af9f82294c0d68a689117222c0d688ae85ab0dbc15282d5073e0ef234ec09d030e401c12642d5972e266416a869f19e50b5634e8cf9054a0dbc0d384f314de062c04e8ced030e03940828c1b06ca186c33987830dee0ef41a18399048e31940e582ab05a92e867ff82468d3b1a7467981a71fd629ba337d0fb0cdd2e5e4cc869f1fde0a94003836f077a1a6c1a1839919aa2e845e28bc9034e13cc50d818b013a2f0c5df8187048e16fc072810503962e5c15583650c363fa433a4cd58d3614641cb85df0d0e1e3c87c8cd5034e3ff47f285bb013a161a7f2c36f0d3633541de834320163f94804500b86de0ef41a183412326185c7f99009813a061c2c39007848e040c7ffc57503b93ff62ef8a6d14ca11342df82930ed933561b783bd068233c466a84fb0b7e19d4337836b06ca185c5348c171fe704141714ff188be126a7f7c9990d3e0dbc7f78cf519de0a940d383bd14d60d0c1cc818b013a09341238c6119d6061c2dd81cb01ca041460c82ab06ca186c7f4918c9fdf33bc0d38a6b1fd702748994fe98f061bdc16a4fe599e2069c53681051fa702740c34fcd813a29a27e4c10d05c53f1e0308028993b177c3b64999935224fe0ae81a9035624fc34f8cde927f24fc4cc850519392b7e03391548edb1db434349f187320ef24ccc9991e0224fa4ccc36f06f624fe4f88999035e069449f49999332068c56f4fc58a3e13127e0c1a7034a32727c3d1c904510cd615581e3066a3e0e37982609eeb198431e82ab1ee93cbe1d38f2e9f0344b41694f7d868609227bdc08903093de6895867c9eef044c8764a9d8b8e2a727bad1b30d113dce1cd82829e7f14148f34f3b8c7a1a1279bc4d908f93cd6155815e9e630d8427b808b01de0612797c0bb1f953cb689586849e1f02ec1414f0d8efe1d0a785c59103d93c262cc83f89e0f1c1c3c34f03879613aa780c09d03193bfe1238efb8426173a778c04503ad3bbe2b781d89ddb14140c64ecf80ce0fda763c171237d3b0e0b6846f006644ec1ec4ebf8ade3aee01d81da9d73106c90a4eb580be440a6f6c0db05792bb603189aa811f018404749d582be1ba4116477b8082076a3bcc57903b10f8e2bd83e28eeb148c88046118c220af23b9c0450af20b740ee476f80860f7a24ac49522991d262bd804907c916de1cc90f0843316dc10c43e380920f8a39cd13507ad11ee023847a8e4f0ac418647238b1e16a238ec57903b91c6615883a106191afe267849c8d7714ec8b1404d809a420c35f86ba8dbf0dd489146cf826a038a35fceb31d6a1afc80f86b72092013436790828d6f00ec02d86b68dbb15bc0ed46bb8d76439a367c1fb214d1b1e26c85308d7f013435f90828d8b11bc1ec46bf8402429a35dc207214d1ade2c8856f0d4f47c48be81dd0da6076a2f7c57b03b9161e1b783bd04d70d0c12641b7a3661a0a026c0d121c601341ff81b72092104c20690e7201a430a026c1b7209248ec875805b018a3cb402690d700a237cc39091dd0e66032c776807d01a2438c056825322f209aa25fc59107d710842d4426b8e32439a0dcc57b03b5013602680cb1dd9013606890e30a5601347b98183018a3cb487181b7209200b403e808900b61afc21b90c3007a10541ef874b1d96475453441b7809a3dcc0628f2d04d6034406590e31dda05ac0c1852b005a06e486b84bf07d6) (ReplayFast.packedGroup 6 0x5e40bd879b0f3e06943d6407582fa05e426b84e502fe01d401483c70a8238bc1028de103ba1a8c6d4847f030611bc3ef46a3879238cc1e38e2f09be05c43b9810d1b8a471c724848d08da23ea33ccde103f23812239c3ff0822405471743eb83a6091a046cd63005605f40bf808d08e600a41e38e2f07d638dc21b83c71c5e153c2b484d709ca173c33c8e4908fa11b445f43eb811a0744015856907d5121640881a5113911ce0e28e05038637840fb8e2a83a305f40bf9204837715a42d4408d807a00ac71780391b52358c26b84e508de11fc0468e37086e10340398cd2811b15a426f84e5084216a42c7858d1c66393424c84030916339a015c82700560234073c03d1c5d02360158d631c82209c046822500763782046c02b1ac6390421d8827067a0d3c1268179141200e40c18da88057209c19e834f049a11cc6bc803d1cf200ec711848500e63a240158d9d018e3a5421b840116b900ae744803b1bf6159c0dd80391b760efc015817900fa01440c1808d00e21ad435e891d0d461b8407381d08ebf05ec1134485904e121403989aa890b11cc413803b1bf60d3c1a281f50406387c74f859122fa106c174828288e7209c19e834f049a35f4039803908e6088c6ab843b090a1d7c4d58db09aaf00f473e82011ca1024603e80908ebf100c5ae448582f247b2239c03d007600e47118d5b040635d432d8d571ab635a419e84d7069613946c082e7090a11ca38dc75f0e360f5a6bec33d069e093441383451afa0a0c01e803b1c46031c7388b6888e711cc1678b369cfb00f401d8de89afb39f46be8d5b040607d46ba91791abd35f6413833d069e093473e8e23007a47cc6be8de8a3e700f410181f516d210ec73a91791c1d47b60c18a089cfb00ec4134d7d88762da2413c33d069e093490391ed067a0d3c126817d068a05fc90e8e23242a209c141827f038a00a48f98e7d1afa17d44244e7d887639f28f9c3c71af239e421b80c71d29209e711882702fe05ec05e817d02fe36240e291fc9cfb0f1c42485f51cf9388e71191f31af1388e10f82231bf536266c4825904aa388a6c4c4e909be135c2728d8904ae367a915c17f02f602f290ec33d069e0934720922b1ac547b619e834f049a47b47208d63243a48ae6f0822502fa05fc90a8439087638dc71783c70052150c913c41d07c1487619e834f049a481e0be817f243947b68f6833d069e09340be817f240e08841118d5b243b076c0e185410051481e19e834f049a481a90ac17d02fe20cc41a80289ce339c421c84351ad139c66b8843b1ce1481e0be817f106e47f641d8028a3f7107c8fbd1f7040607f46ee51f79bea07d470d51ed867a0d3c126817d02fe35e48f68029038637ec10f8836a3db0cf41a7824d23ee387c8f681f51bf547de0be817f038a00a42a091f71af247ec0ed8dfaa3f70f1c73c85410b2e087c41a84371d2a080c1f58e9ea3ef47dc110883523fa47ec900c2031ae947ee26b8221106a0cf48fd51fd84420f1c19e84d70876080c73a91fb909216fc426865b0cfd47de2a083c723ee088c41a843b03b637a28fbc1db1ab5209e0be817f104e208c01451f38442356a8f6c54103b51146245845123dd471e1e683c9093546be2b9857108f9468e284808500fe13ac19f818ca33b44cc01f8444a32705140a58028a30b1444330817509ea1bfa319c2150505189e31386330aa905361d18523029a06728b9c3a3027206628b4c5230276066a8abc52302760672118c3a302920662115c231065608aa896c7bd223706b43cf50c38f3a06b43dd42d58112028c069422795d6089c0d482d513511e0e32f8782a01716c41e54cf7851e177c83f4227844e326a16ac22715d60b5467b44458a16111267bccf719353fce08282e499ef06b466f4c6186b60a3463042d7a25a0b5a492c54d0c710a16285892485030a141a1828099eb041c7654cef86ee455a16ac22715d6446c16a4cd985163186105822c85ab089c64d82d514cd1e0e3c186749833194466c4bc7820e11fa16ac2d515d60e244ea8699223e304c5af8cd119c2338c14d85c309f62d8e33a8789140f1acc19083b693ab14148874925820a11161bf90ec844f0b545758925140e1a7c11342ef873609fa113d16906e205dc0c58227077a27c434a869b07060e6c6308b6319de33ac67a8cf721862f1c28984ef06d2082c1458cd70baa11142e3877d20a643d40af82ef0d09089e5b182890316089c0449133030e04148c28c1904160d840e68ceb19ea335c2e3861b045247248054227a2e643b42858177230a0e4c113836919e9089e8c2820b21da142c0c38289044e306467a8cd70132197c2e389d505523fcc16f862f03b5089e8c2820b0512062c0e682270dda1e146758cf519ae186c8055173820a33bc60c918506c2082c8b9518585462f1a8b9c2890316073411386ed0f0a33ac277869b18be33d28b4ccef034e29aa8a3c59b03d9450607b846501c526be28c83970c7a26ba89ac06122e944c6147820b0b86022c11650f78416078c1304ce98bbe306a66cc1410619306e1cb85190d0d2d8614c9130940f249457582d50d3e281c5b08a67034e337a5b0c37121ce2f02503c6950d36281c1b8818b16c20a3c1058cd919e633e487b8cdb09e60da422287850dda08b41148089039a061c0828c1a99b30a3c1c98519226a)) (q (ReplayFast.packedGroup 6 0x35c473c802b0fae3a540be84df09ae13940bf84191d1235d4757847d08da00cc073806f02e200a46ea91c7111d00ce3eb8e95005635d46b88e7908323a242c0855d03860ffc0be833d069605fc6dd80330d8a1c4c8c780531baa0164014854105c607726bac02b0fae3a5420c8e891ae239e42ae83ff1cc21dcc6dd8ec303fe122c2468e1f1d66404c6ea4d718fae3a5420e802b805635c402b8d9c9ae300ac6b880591ba935c60518d751c3e35c473c802b001a1f5c74a834f067a0d140bd80cd01a2390413e824d04aa06e40c98e23154535d602d802a9ae305ec113802b00ba100c744402b8fae3a5406680d1005535b60be817f038a01a401447d78fae35b46bc834f067a05e40bf80370196092405047d79ada35e405f8d6d1af205fc020817902fa35d4050823b1c82070c0148d711c3e0d3c1a28d9d04fa1f5a6bacd6d1af205fc0208179014208ec7208d751ae2387c6be80bf1b3935f61a783450146095413e806d178135d66ba805d080e3a226bacd6d1af201040e1817d02fe44dc01483c91cf210047444d7180b605fc0be81c31ada35e4020802902f620240bc87dd014208ec2a081d103ba47c40d285b7112d35b66b6805d1d1235c473c805d1d1205ec0368227245e102474f4d71886e10040368cd09adb05f40bc817f1ae239e421b88b71ad935c6044834f02fa0cf40bc817f10b244dc3ec88b7049e022c41b4d6d917629c40148039030636ea6b4c17902f6358c52b89f5035224a26b1cd6315c6068c4ce4d63835e06944a14d5fa3060f5a6adc1a715c1355e0fc800899cf13fc1b5867499a7201444981ad11b926ae0be817f02f6089c0398077135600a25ddc07d0b0a014490c49ab82f205ec3ec89ab0f52068c3fd49ab835e430a3efc17b0fbe225c0d7912c91f701a48bd48bf8dda1c3242dc5690e8503ce17d8ba68017002c07941ef8c8a126203ac02b03de195c03a47d18fa2069c3f948278bf222c23d8c82708221ec2413ce6d081639d23d8c4031d091a8e2a085430051195e2b9803d244d01d632b807510b61a8c01d87b10cae01d4413817b00e6089a413c411104d223e24688fa8d471ec403a817f02fa00a41e481ef00560d3c19e834502f6031c4d5888f08b201dc12388bf077a1a8c0d181af03622b9a4d5c20702f6089c72a84051ca1223e2a785410ba51ec644788590f61223e32b807510b7070c0e291f68f63195c6ba81ef00ea00ac3d880c710b6223c45fc34f02fa05e41a2817f0aea00ec0ee81d100521f9c149829d0fa21f5413e85b723e1223e6fa82011cb9216e0be817f030636dc01c80290792150474280390b5e39d40be817909ae139442d8117022a11f431a85ce90b705ec03b8403044d1ec632b80750f62223c32b8ea300ea0d3c1a282831b32096442d488f818e07ba42dc6571aea01d41a7833d22fa074401d82471bea087c59447b19c3607ec72e465783de01d4015834f067a15a421085a90a8a162c2c881d10076031c1238d890ba20d3c1a2827f16520a6414b869b177507be0f78657011e034a32bc7b10cae3a4403a82071cb1195e0f781c5005605f40bf86570aea00ec0ee81d1005247c42db86e182f205ec3ee8809034a225a32bc07503de1ec432b81c510b20d3c19e824716d2209c21b86e0904f39d41018de88caf086c3af885b038a21644138657081e35d410f8df48caf071442c88270cae1b869008d5a8caf087c21b8df51bfe195c370485b9ae2087c0044827911e35a2401c1410c9a0c323d8c1ef038a05f40bf87b100e601dc01488030fbe225c0d786a290070cf41a283bc8fbf05e43ee47b183de16440dd802a8d7b193424c41ef90060d3c3d8807500560d1413e81ef1b121b348fb41ef8fbe0d141a7827d067a1ec4123817903de208c3e7808b10b507be03a81ef0f62216435e83ff23ee13a426f84d709ca45bc413485982fa05fc1e3803d00511af603a87df069e07bc19e87b1048e13a426f84d709ca47dc35e841b104f209c70946bda3ee13a426f84d709ca45bc35e882783ea47fa3efc7b1117e01d20f7c7b100ea22fc1a2834f100609f4413833d0f62091c3ef807519a621644d5843719ce07bc10f807316b907be6ee81ef1b0e162403e8255242d339e0be817f116e00a242cc345069e09f4669817d02fe00f40e880290aa221642f58d8890b347ec42c4cd382fa05fc20089ab007a074401485510bd6362442e49ab9bd2364c707821f04aa2ca245fcd5f03ea356a413c82710070cf41a787b1048e00ac03a83452456200c13f488f843e37a2413c33d069e1ec4123802b00ea0d1413e885f1b12200e45591f68faf095442f47b18fbe05fc0be9137038600ec014882700ea05ec3d88d690802089c03b817909be135c0bd85310a561ef63de87e30346204a3d8c17f02fa070c01d8029226e1ec470781fb1ca11ec60bc817b086e10043eb8803114a01dc0d187b0904f0f2419e8179068a05ec6b68e6d086e1f5c40181a5077a223a3efce1700ea07ec72c475f8076481a370c5fb08a51af670b8e0f1bba10dc10f8b5c8d6b2d5c50281a7154d11ce2c585e681cf05f40bc8045022d02362d7919e80eb023471d8e2b00ea070c35a4075811a38ec6b180e71c560cf41a283bd00e9039e0468e3b00561d7c20880e708e501d60b7817d02fe01d4351802900761ad61028de08d47) (ReplayFast.packedGroup 6 0x480e0e381c504fd181e3578606a403472433851ff8a421a3a768d0531faa0894768518d85be46340ed51fda39208ba344c5750ba1189631e868883d30ac4317862503d147d633591f4a3f715142e851f78292050c01451f3a3da019413e51ed850609f48e3c59723e108660418218a347119427541138c621424089477ba31a1dec16f518d85be15e4171518387460c2a8c0c5151a4919de8e486769af30ac46bc420985c20d540e582090451044e08990fea2f70b842ba890a8e0f00e408b44438e0e110a8a5d14b0ce900b61ca86f1005909961ca85df04c945661ce9100a297130c3435147873a43c289fc2052055396672c830ca26f0e4c1ca8b1ea25b40840f9830c8e7310ec39c510388da4092861c75d0ea9410e02b805b04f93f9609e8fe49bab0f943a48043048d19062cb85e888c7118c32086251ba9408615883089f8f067402f91009f031df47bbd0f50fa90bb602c8150836f0bb40db4f3b83c60c7c8114f018692091a72cc59b1cb13b1e3c787d4836f0e34179825b036d3b0e158864706153ace02c81569d5f016c0f94ea3850609f42cb8e9f80b647c26d8c3a91b613a5628a88ae87fb451c1fe917500ca127a12fc25f06660bf2748c3270636264a078c0f1191d3a26328868e9d0b0d741ad8a0c9cfb18c473cc10d05c9192e1ba864b05bd39d62f291809b6317942f18db09ce316ec1164e6d8b161552732c343049d03d60f080a304bd03c60f18bf4800703d400180f09cc307246db4e5d8876421a72cc06122f93956335821306a939461ba81d50c5e0b82016c02d04c102a609b80a89c9b170410582289c9304c45e14e4188be473a71dc17d0566444a71bc62f0cb938ce0e9810905c938be0e582de9c4714942624e1fa27e172270dc0fd021e00a270bc1b90905384e1c383891585383e0ab819c9c1714ec9094e0580ca45f26ffc31b18ed37ee0f1831b2045035e1a4833b069e035a6fac34906760b826f4c5430a820d2419d821505c60b840228de581f200a26f0c19d223a055a6eec993190e048c56b4dd5856a10a2485c2e105c601140ed49099212242c2aa4dc98b822dba6e2c4fb09fe29d26ddc645245136de15980289b630dd48899125056a155206bd12501ae0d526d4c389070a2b5a6cec0410db936661c383851751364e32582e69aaf355c8214d8f803e055a6c4c05b22e9361e0e9824a9b0314941d5868e9afb17942aa47df8a121f7a6bcc3a306a935d63768c60850f0e9c14344b9808212e242fc37710bd35c62df91029adb043424141e98aaa190c0f4830a8c970d2412746438c86192c2aa4d6986ee43b26b3c3952041305e2648c1698bf05e48d14c198aee0f72457c395115d02c62bf80b0978f0e9460c466388be2f1a2d6c6630b591e0610287808faf14643eb47d587221f524d5c4f918bd12562ca849492470164763489f86f63c0242fc5091eed2166890918c902717d42c282590b56178216dc3710315036e16d80da837301240dc474b883e48ba034c0690e951f8e1ce91568dcf09b437382468fbf43b40c6807f229d1f5e1cb86848fab145479d44c9813a33ba17cc647061900b687a86870d06132417c815e801701f4016800a8edb0e2c2ef82950ed91ec63188f808ebf04e41d183088dcb4404113461184fe0a0c03f8fc6899b0eac901432f865e0cb426640db81b61842058c55901611b8620f86e487b300d42b383d88d9b016406c817102ad1b162ca85e68d47149c35044e9834a329a272c1b3035a246a1a5c1a712450d1602086c480670124019406f80de00aa073c1ab03462a02037c17b01ce089c03781d1038a016c42c91590f6107462c881ba80df05ec0738227068a01bc35187d70fbe19e40e88e13080e100c70b86571c1d074626f806f0d460d143eb87df01ce19e40bd822709d2135c27281f723fe101c20180090cae37a2073c34500de1a8c26f84d703a21f5c3ef84210a6201dc03680e683a301bc02d83ff03a2137c26b80d106950d16037817b068a071402d88590d9a1b84113875f01a2108a3afc3c900e635b2370ce5d00b6071442c84111ca1074602d833d21ce01cc0e8917c8d9b016c19e84df09ae15a42c891790b520ffc2108e590a6214ac47090e713550d161a28d8f00ae1d7a1a2c06f0d461f5c72e86e100b2028c705834f02f20d140658d670d9a22ac1438e6504ba2ca450f808b17951b360be817f05420a943668e6504ba35a442f885d00e200a2370c06f0d461f5c72e856909be135c6e4819301a21b843a188ab07fe01b4152834a8dc3028c705834f068a05ec1438e6504ba2af2037c06f00d60d1419e83bd1ad11b162ba824503b501be1a2833d077a137c26b8075006e01bc03c83ff019a0d2e298817913561f54409406f80ea00dc1a581d10d8a05f40bf86e100520714447806e8dc30d1419e83bd0dc11f563ea81a5035a1f8a3eac7d5034e227a447c0770b51204e0bc817b0ffe1f2c0d988128fbf37d40fb8e1a8faf1f5c10281ff1bb91f5e6f281f91c151d7e05f80c500e91c8e12e923515791b16122875e81cf0ffc03980e70696174c15287df13551a8e01d80328cf315a4391434b82fa05fc35140e782fa05fc2a78551005101be8fb86791c7500ce11e914a80571f5c74a802b006637ec2108e9f040603447204033807600cc74f802b0fae108474a40338386)))) (q (q (q (ReplayFast.packedGroup 6 0x17c42e452e5a5ba38c235dc4110d754b861e4835109ce0cfc0e180cd00f203448b5824d00520acc0eb46bb87fe017435d924307fe017401d83c903864abc0ee8e1d25c24b8e2068e92a5c306f415f807902ba0efc1a884e7018e03346cd8d7722d6013c014928f01aa36e4005c46f0015490e0e1856f24851b1633386c4a55f19ac33483c9255d46462459190a5bf19a4333859b060e194a921c66b0cd20f2492143d788760f5a96ec66b0cca08f4344476585f612443b252db8816395a5d3c411082639ca3b2c257174d0d2e1a5876525b34b640d481a314b94b6657381af13f12eae1a8834704fe0d341858e9d1c72386472d8e9905e617e412b8baaa5af192424c4409a5ae10242078e6ea5af3a0c2028e72a5ab102c2088e6ea5a7106417452d19c32015474152cf8cd619a40e183c70af61552740c56108da10d41e94d5f8aba156c7404457886a158c6af8456a437014490d52cd8aee46ba6d8c371030d1cee3338db08a6f067411344bd88aa123429b84bd0c3e1dc439d52cb86ea444c72a85ea890f016401c84868e3708ec0dc46fd887600c438d86fca593415c236904aa58f1e3c87c8ce6a58b069458b467180ba01e224bc671188101a619b8339092e01a418452c386e249c2960c4e109a611f295fcb850b8e342a95ec51b1fe14386870846d216d49fe93f8c40a57701a4326873e825f11b4097485986b20a6c2e08858a35f140487f412da35e173c335812ca4970aac9254fc985623f22954c62b25514ae614d83b6a4070c541db51b3839a00228c0c661041646cc457406180c245e20cac397032907660eb81d9001a14ec8f84517871e145a724c5112301371607d8e48885313cc6e242bb857610a224ac06709290cf61a7806f0b760cf4126504985264122308d2030c211e0e1af87828d3b0dec34e424180be090295bc391173d1f2e10181f520811e6e3cd87cb03621e7a3cdc1a703561e6a080c63107b6040424052b587160e1c1c28bae8fff06ac3ff5287836a1e7272ec1ad250d04ae0a0812a9c2f04343188e171cf91f263e48e5c810f071404342b381f20aca959c065237d4ac61d68354a55f16742aa52ada0261262023c04707bd4aae29d83faa5530de433f52a786820cdc17052a581ba045a94fc1c3253d4a8e285867ea34b0db48d24d7982f635e2950ce1b21d94a7e0e3824885671194159529da01228a294dc221043e3baa7e0c26d07ba1c542bb82e48ad715ac2b782e086030e447e08300a5334a644cf84ad196d4a6625984a51341274694c89d1095a34ea94cc4b3094a2762023c049008d189e1bc86270cfd4a5e08b918c8d9f15d475d42b385661b3a949c26d25254a560dc929388fe0b7423e4101820200a272ec7fb034e1f4a3e4c1ad03661f226f2ce5d2135356e01f8de493df0e9434744e589ca356c52a44e5835a06cc4f9434b89ca0d2c272893d036227ba272c1b509c90d2e0d5834aa52315cc1ee528f8072379403c5021826640826c9c35d06b60d7c50846c18cce0ac4360404786ea010c0238d92a51b04ec24d528b80be0184810528986ee05e46dbd1251b6e0d52943c1ab0f514a161458aa689df13cc27884ef1a192a8e14b8aa29b1f005c6c746238a12227a28bc51702520652310c6230c413d5680686eb115d3b8677081831ea9181e3038792866b0e4414c83610cc20cd27ffc24d008a3ffa87bc2990bbe43da941c5c121c54a060c982fca277177c1b3913aa4ff0c944ee527d9562068c4af527b8b86022c1155279915e49de8958d70a4eb44ac33a49258ae224942e752738556497a903c1cd18210c1609e81e7061d09a618282689bbb481c6ee512f8ad244ba331c5090cc549c6284818ca4df142423f4f43813e040c0c34f339e863d540fc8f32a4db05d40bb89f88e1f1c3c3ea526b86be0c544d59269a222465a933d10504c549963188fc8a4c73e04397526182524902929c77d0e5d18961c88624972303a49294671839a2e4210ec361043a0b2c1608670866b177c105833485a70d64169519b86be19d22ccc5992335497e10583610d49485e222919d0235372689e86a5058e08a268ccdc91a322e4c2e18d509b93485c2df8dc8a42f485c5c85207a40e271292ec37d06a9496e2ba85cea4b3191c3474f35871a3cd2233c31518ed10a62338428a3630e44312863d024e46c25e2c391178a0c0292bc47f090218b41f052558a9615442f340ed8c3613e40768cec8c4b1454312525381da2a22928c3651ae1493e1ce83bca49b34c45ee85df1a59492e0939240a4930adc1865247870a0e2c64852458a2e352a744c3a51d11490e2c7855484eb0784051827c843309d410c4f75871a177c28a8f74a4830e4431e91b10fa919c638287890ce139668b981391cb21d7a91bc57504cd48d60f3827ca4670adc1aa52318ade0772133c03b03b9098e133833104c548be32681410c7e23ec24f522b8ade092a7f7c4ff01de3fba914c45f23a117be02485eea44f489c602832118a5489e18b831b1821188631685548c3b010401f82de8a6b188429a861c9afb0d6c11444cd8bc635f20a4c149099945ee1bc917b0cfd4876171804505c1141e1bc86350a0e19fa90cd18d00760b7a3bdc1050ef633ba748ce9118a60c7c4d152178b8e345a90ac56923f606ea909c56f0ad60b92903c12702422c52902c0650501) (ReplayFast.packedGroup 6 0x59e2398e8c8123002c26e83470832128a02bc08f03863a0c9218e9301223a5c2ba92dd255e015a048c0911ce6023c74192431d2615740058e5b02ce3a640588753228609446b9823b04df081c71c41679cb6023c741924305ee3a4a048c08f1d06490c749800b012235cc0b38e971ce6157413742f7840e07fc71c923b1c31059e33586650d1102460478e8324860f5c749408f82ce023c0488e9305ee35cc1ebce5b040e032c71c42f782ce0f5c04780911d260bdc74b855d001609be335866704a2450c3a98e5b03fe081c70c8e39016209bc74c42f7a5ba0bda1f3ce1f04a10bde71c82071cb502462b782f70ade023c1eb816707ce002c335866903863a5c04885550b1a164474e8e1925a211546b98d9d047638e40fd8e5a88ab158c12883138e26463c8f74091811e059c74b83d70ade024425c8d73087622ea048c0150dba023c0b3809106a20cfc1268e5b1c7200741a8834703f6386405f828322f10246335858b0cce179a047c66b0cce0244239809107ae12f421a84370cce1c947508d7b011e1dfc25c408f811e19ac1a883470cce179c2f6859704f9023e04780bf1aca07f46b040af9b3636340fe8d8a812302bc1eb800b0cd619a40e187251d5a10d422a8ea50ade02447238601118e0c4c66b40918ade1c9475684350ac6002c25c8d7f0062094438b86b90ade12e46bf84e709ba13542718ebf043603140488d9e88ab0f5c05787251d5a10d42fe8d00815f059c1eb83e7015e002c22a87251d4217dc2118ce08e4b19ac332925a897b059c1f3800b08463342057c66b0cd2070c2b780af0aaa22ec21a84370cd619942e788e91af617ec25c8e44815f15bc005866b0cca16442e78455015e12e46bd84370b4a3342057c351068e09fc0574455886a17cc68040af9c4202bc72243d78cd619941eb8e770ade11542e78e7a88ab0f5c73b81671ce619ac33384bd0be6115225ec167097a39cc6808439017e35aa25ec3d71cee15bc0b38e730016365439287210e6612f42298e31097235aa392c0510cd6199c1f68df30afa179c73f44bd8cd6199c3b1881308ab11cc73f43d782ce39cc005858108aa365490d87250eae0f5c71892dd0e6a39ea229c43908a5115606283e39c620f5e1038e5284a300c41eb416787c6002c01d81670af21dcc38e81db057e094425e855d08aa36b40ff82071b4e36ac96e923b047636f46df8d59016200c439c44bd80160f8c01d81670ee615e438e82bf04a2076c5d385bb0379115600583e30076059c3b9871d057e09442c087110e26463c22a8655232239aa22ac00b07c600ec0b387730e3a0afc128846f040e001432a845484a339dc6dc8e5f08de001432a8ea8800b05b4245800508a1059e01d83e300160cfc26a834d09c611f41288e771d4e059c6e984bd05c607740eb8575037912f601d833f09aa05c48c380cd0319059e72f846d0aca0f9c19f84dd068e138c08f848d0eca059c24d85890b0a12f470e8ea5064248ec1de8cb684a30944734820701a2392a128c2511572383410380d11c112ae60ff81fd01a238b222ac0d11c9d0006245800108a109466af825107c61972128c5810016166c809845500a6372c1038dc7247609446ec8df31b0911562c0800b0e4a1d5c2d18ab9158e2e9c2368454974f394c73d820725c92b1e2c085f10bfe11542368e7f247638c255cd0131b96081c55c8dc70be248ec6ec445582ca115255ccdc725ba375a3b2c16708a91c8e3a980b08d7738440ff8e528c8319ac333826f84de19022cccce50bbe3382251c0c70dc90f8e2b782f706a73afc0dec351067e06f2189c5a50aa90bde33586650b9d06f606680d10499002e1a983ff00162e9a057c5fb04ae2f7a02bce3903fa3862005c00b00ae016402d835306a20cfc0de80cd01a20f8c0578405034206e432b824c834338440fe8e30815f0d4c005805700b601640de80cd01a20f8c1a8801d067e02bc6e98ebf049a195c2018dcc815f0f8c1a384dd034219ac33484e303860bdc70e8d8b0ade15542c684a3015e38a217bc3e3068e0d4413e866b0cd213741a684e303860bdc6cd8d8d0ade15542c6858b0626128c6d187651b410bde33586690386064c17b825504ba38f4723856f1cd90bde1a3835104fa13740d089390b3238f40b182f68b3307ec06a82f78cce0d1c26e81a1158e19ac334834d09c6070c2b785550b1a0c4c2518ab915821c8c17b91b087c70d1c1a8827d09ba06846cb8e151b9e38d412a81931272058c72b41bd80d6002a06ace1d03f6397a005c35307fe002c1e385410a924b542d48e87080639da027ce871cee1004749400b86a2139c00583e3019a031c8b5400b80760ffc03c815d06a60d4419f8347069a138c0e1802901aa2eac1f180cd018e166415f928f01c604cc90c91ed049a362432b86bb1c2a35bc6cb8e6f1b6606f402783bf00151aee2018e111c6207ec72943e387fe00ec03c835309aa138c35d85ef0f620f8a5d5c35307fe03445d3c26d0d771aec20684031d051aee73784071ce50d4e1ff86bb25ce0d4c068826d174d0d4e1ff803b00ba01e41e4835109ce070c1a980cd018e45ac01485990566488a2ccc351067e075c0ee857504990d4e1ff86bb25ce2e9c1ff86bb25ce0f2433584e706a6137426a81c30af64b3c95785990b2a104c5d552e7a48609b473b45c98b56)) (q (ReplayFast.packedGroup 6 0x11ce1bc82e285f30ac41d282f888af0d7c37b445586ca44844d544538a464a32184c2b107320c22228c3a51d850f9e2888fcc87c702ec2f541ef8d321a4c47481ef037a116445441ef91e207bc4cc8df1117623e4404883b072e0da480487890d3e1acc44b8bbf035221b44ea87b683df07bc03b869f0fba225c0d787b687af146c24c43d387a6231c2e3884887a716fc2e08834879f146c24d41ef915206f60f7869f037907be0f783ff08b50d4e1ce877485ef417c0fd903a84df41b47ec82251da906f60de889683df0f240f7826f0806104420690c4837b0d4c0de83cf08160d4c1ff85490a820f1c06882f70b520ed482f42f787fe15242a085a905ed0f3e1a983c9078e0f3c84283c9078e03441da905a879f0d4c0dec3ff037a09ba1a9c353081a104420183ff079206f406890c486a7100c20883ff0a9215041e48353076a16a483543538822100c1ff85490a820f242d4909085ef0f1c17b84030816422217bc3c9078e4244208908484df0f241e3826f215a104c855426f8816101c85a4251874e455a11dc79b0f7907be1ff81bd8a9215042d440d58a4203520d0c6550931059e1d3910082030a8c2db40d587920f340f740af9176113447440918a7615142e9408f830e0d2a02bc6351f9100ce1b485c109e619d2018c20300160814827400ba132080483a400585263272001c031015e015c0478e5b00624b3c2be85ef057e002c26e8347069a138c0018e93248616342c88e831d3a12641858765000a37443668db48007015c0478e5b00624b3c00580910ee636d40b680031d3216542cb85931d064b442288e9c8007023c02b8e5b04de023c02b8e5b01221dcc6da816d006217bc15f800b0e3600cc6b98e9701621d4c36581830005024602b808f1cb600c496785ef057e002c74d855b01aa3a6408080b1040e024474b4101811e015c01892cf0bde0afc74d855b1cb61d4c3b8861f0c1a3a742cd81ff1c3103562ca85970b263a0c96880d51d3902be235874880af00c420e8056812300cc71c408f811e02bc01892cf0122166c0d08033020102460b3808f0b3e024401841a19c4207fc73141678e9200c2080c1011c5a07fc704410183fa081c70640d58c1a47bc8d4861e811f00c402b841f015e3a840198e3d01aa3a1c967857b078e19ac33484dd09c6397c0fd8e1d233e166c7528ea9093217ec04740d580620f3c20a92e6815f00c40dc85bb06a20cfc057824d0bde0f1c26a84e303860254136806d02021d22057c0310e921c6c13685ef078e0d4427384d509c6070c062806d22d60402048d1770bdd023e2458d2680af09b4018c057011e00c49218e6f01221c9425e8e8a8123023c0189243012238d402b860107ad0246018808f24863afc10d8e6f0ade015c005866b0cce070c96e84b91d1635bc2b1843504a21c5c3ae80910be6059a048c66b0cd24824746858b118e1552018c057011e002c0488e6f1d0e1c9474585fd015e00c46b740af8196023c74382f71c69024604880af01aa068433586c51d5906861e4866b0cd2070c2ba92dd255e15542ca83d281ab070c06a8e7b0aea4b7495781a081ab002c2bf80570bee15742d184c10ea902be04881c31d4215d496e92af01aa38f2048c3c900ae19ac33484d509c6070c04880af1cee3a9421a85950aaa15e4753847d08da111c26e84d50a620d4a057c0af1cfe1aec91d83e2815f02bc02e81c3255e15e439f859d0d864532057c057086a17f41e4800b0cd619a426a84e3038608ec1e985950aaa15e405781bd1c4d02be2c181fd015e392a1e9ce2503fa391a11dc0570bfa002c11d80cb1afe00c6018852b08ad08ee02b84350bfa15641e4866b0cd2070c2ca85550af208ec22a8e268477160c0e186690cd60f242ca85550af2015c005823b0d56462a11dc00b00621aac00583d308da1722057c7350ea6450c740409180ae17cc00580910ab208ec1f384350dfa02bc05f84a30af211cc6c140af851217641a88347050623ec5e98259015d0f9e14485f30bb20d441a383e7017e0a0c47d81fd1c210f9e14485bb06a20cfc1268d6b0872088c5b8423b812215fc02b85f30b56002c11d85790a6a0f9c05887510eaa1d8439985e11b2a03042298d6a8bc31784129825d11f638421f3c00b00ae08ec2bc8535012215fc1f3800b00ae11cc8a1898b0b93032c6c1447388e63a0229ac5f309aa138c7188e4b086a06f211dc0910076015c2f981db094608ec71884bd886a3402251c03b03b6086c2ac80570016128c6b584390162430c2e444a38076076c10d857f0ab2015c00584350b921d6c1f3c7530e69024601d80570be616ac0058e770ac610d40488e3d0946076c25c821b07ce35da251c5791d4e015c73b84350be6115626a84e303790d4e2958d08812339dc26a84e3012215e475381bd88fa11b46854091851217641a381c3255e3aec70e878b04ae2f4a02bc08f00ae11542dd81bd06a6024474341bd837a015c04780911d1a395c10381ff1c6a190470a41bd80ae06f422a85f10ab2023c00584d509c602447378e3501621d4c8a1877104a21c446b78db304761dcc8e692951d1e0afc236853507a6171c5c24473a2861c8a0dec05708aa16ec239803b00ba106406381bd25c24aac0ed4473811e115400585591cde1bf40668d6e88ab023c04883d78e4a3a2a17bc2071cad) (ReplayFast.packedGroup 6 0xd1c271804f006a196c32c81d10bc2121c24e8eb9069a135429b840701a203ca26ace8f0596395a1a6c00309ba0d1c6f78537080e034400441d1809e1d2c1a6804f006a19641a3865b03a20c2c001833f05c219ac26e84d50cca199c271847d0bce305461b8c3b18020e4430e85bb0ad219e42e884990d4e30cc606863d063639aa353c69f186a113c2888005053e2e6a30ec4e309aa11f4001834d067e0b84332861d09cd179e2f386a708da39a40fb8e268d4f394c0fb8e108c3b30dc61c85bf183d139e0018e631bfa07dc71041d180060d3419f82e106a2139c26e834709aa1994271859101963a7c0e885a9049e0c342b6848708fa17848b2812f1cf635ec2cc846d1d61166659b8a350116307a097c12f0aba2ccc2df8b3c8abb171c2e08c22825f309459f85c3188d03ce72d82cb1d3500d60278003067e0d3401a865b05c100d6027855d0e960d1c19f83bd0cb20164332865b01e6199c35084e309aa11f430e80350b3204bc1da8e688b330ed4729412f88da3054201916f076a395a01ac527000638b46f18e4b1c6205bc01a812f03ee100c2cc8e088c3b138c26a847d068e0cfc1de8c0d068e0cfc1de8c0909ba138c8b78499094e303a2aec6650cb603cc1a3833f077a137426a866709c6196424e86a10a621d2c23e861d0aba302460784a7181915762ae86a68c3b138c26e849d069a0d1c1868e2d1b8e187472746a7987e000c1a8833f05361a9c1248b388abb138c32d84d508fa000c1a8833f0d4e092435a80cd0ab91ad659884a7166d1a9e33586650ad2173a344c03900b203640ab91d5023503ce15f865b0bc200e426a84e30cb203cc0b880d902361d2c23e40f38cca196c1a3833f077a137426a8667069a138c186849d1d721a84298847b09c6137424e834d068e0c34344833f077a000c07986a71b86377c91c83b523ae3142079c4e309ba12741a68347061a372c06380f28d4f138c26e849d0596376c7138eb7076a0bc42478c508d13000c7168de30596392a30ec2f5091e300a2f0c0030bc2379c70082cd1b4917866e082cb059e36b22aec0030aba378c6b282251c8911ee2c88e9e81e70d441a3827d1cd636447168e0d091e0954079404f809e000c6fb8e5f040238f2027c4dd068e11ec2f080c5244203448f1803d009e1b922f0c0031bee397c0fb8e1c88f7034474980031bee397c19f84dd09aa0d3423d817105be36e48768531059214ac51c8183019635da23dc34709ba14dc0ce8dd301a23a4c0018df71cbe0cfc26a834d25c639dc29881730a5611ec1708ea705962b340c980c51b3500c6018927d141916668f18e348813122c66e404f8812013a2aec0030b3215746fe45998442087c6bd455d844635722adcd2b17b6177c693454f8b322f022a0c0dd223a0cdc87644e9802a0e8410782b10da638ec0bf833d0c3a00a4945923481ab035435a8a0d034a2ac2272c1cd0455114e00a809920010f2694c83c887c700542ba808c879b00448ec43c99972330425489a28477139457b84e914e907be50685c3152d035606a81a7035a281206ac9e903662a9a018c03113d206c449b4031834e06ac48e401d86b22efa00ac1ef11c200740188014803b00741e688db0792035425288d4837b02ec8b940d588a60072057c20f05420a0a013c3a71e1d008e2918166803b07bc00e88e0802b005444b401d802a1edc0da8896802b07bc47080d5003a02bc1f180150ab900760f788e1037a17842ad86a7015e0a9401383e3003a008c05e823b05263c6a11dc5df11f1009e0f788e1004e069c3ee81bd815e153c2a08688804f028c0de823b015e0a941b78027003a0d4c3a789f102ad08ee05781ef11c208ec3cf8623096620320dec5e1037a158a355c36f054a493a353c0af054a0dbc353924f0fe51a9e05781ef11c2153c2a081910fa21a2604e8feb0b9e02bc15285868c83173c12545e1873a02bc2e4c2a52251159e1cc8726810f14444574015815e001c013801d002a008c043455d87360a7c3c54549813a091a057c0af079315740f783c911c102be2a480d1015d15260f780af08b60dc44f880af0a92150400e80150842076c8f884058f1a1014100820303ea40da202c5e103ee44fa1e9c39523010f263db81b10fb90f1e1b889f0815f07bc47080af0b9202bc2a485410b52153c2a085d307a602bc1f183c9078e431c86f90b721b610142b3882720ed159e2a08027003a005401182a3010e076c6ab43d3815e06f441888a50b8622c2057c3c70792108c2a785410ba602bc1ff83c9078e3afc004869b07a6431c85b865b0cb2159c84d90e1009a05bc0004635844a087c83b461f8b86359a057c1ef015e23822f3c0031bd611b470045e1a04607e482845c991761124454459d83f641020b3c0bb02cd164e93a8c1a87a70f4c48a884d0b86232a2c1c39b241d0f8e2a7854907c6179a2bec37107790f8e0f788e101ab15f41d585250aba009c00e80d507c636043238e0e8aff02ec2ab43e38afa153c2a483e30aad15f62ae86950afa446c3d6457d836a1ffa2b1c077044d15760de80771151156e40c81a70fcd00c60d68808801700c4005455980061a9a29ac63b02730e8c09c8726898318c46b64453820e13021e6c3c9079a114a260c3c7079a49ba25ec37f031d12e61b6888a89470eac8ab44419ae216fc3c2872d0881))) (q (q (ReplayFast.packedGroup 6 0xd743d6838b08ae0bec7e287eb102a0a74890872e85f71f641d780210f4a06943d6838b05f6115e27f835d038e07240e1837505c20b7c30b80e50ce6115c3c382890d623dec12342fb87160d741d78775076e0bec797829d10291dd6384870b21ea43e467387750faa20fc39789008f5b13fc1d7802106ba07240e1881f1f8a3cbc95a8867122e0a548cb84570e16185c87c82e10e5e0dd442747a58fb206bc3d9479d835e06943ce87a18a3e06723adc7a1035e1f3238bc7170eb606bc2e087e48eeb1dd441547998bae140479b47238eba1c8c3cc467f8aa2150c1bf85d30cfd03b615580ec8ee309747f0473b84ba096481446bb838a071c1d38770897b198410585df00590e0e28584bc85f70bec41188570536218a17dc2fb105a0a5442242fb851a0a3c45042f187060bc435d8f9285e30bec1789022870741641788f9c804b00941c18337038a07240e182e10cb610121c1c02507360e641cf839d0d361e941c1884b123221d440d888510ca14441b0817705560f4c48943838d3600941cd839f073a15442a585430d1a17441c187eb102a207c3f7828f0e750e0e01287a507360e7c2898383109e20a4411884506ca22bc3c790f90e3735c441943838aa2150c34d85d10a96009434687a507360e7c1c1887710a61c6c67b8870870705dc012839b07320e7c1c187ad06d2197c443891710ce0aac01987b7841646623d6c5510a8617442a580250d1a0e6c1cc87ad11061dd467b88548f5b144c0bb802507362174155836907a623923d2c69b0eae00941cd8399073e0e742a8854b0a86154c421891110222204430886f121a05dc28c82ab06ca0f4c48441f183e23cc23cfc51907a50096012833f07791e6e3c6884b108a16fc41942cd88b2175a012c69b077a0dc4012879b0a96150c34f888f05991e6e0e281c3080900961de8371004a070c0e284050aa2152c2a185530b521a7c03b87170f3617043f281b112111e6e3f481b112191e363c689130b8623223c6c5c70b8223123bac8850b82220a3b8c0bb04f90096037912506e20db401242cd8f9a210c0d887a085933fb4829821f1dc5009601285510a8607140e185d11fda40e40fa9052804b07140e184050aa2152c2a185d10cb6223c0098025022a1dc40e181690f4a0b24166901c8ee3070c3b2816f0f491d967ab8f7105963cf23b1d02903f241d2242c7c9090a1f823aec75d036a06c43e9475d8fc206bc44e47578d3e00823aac1c5003600940e481532306055a010c0210eae224c0d486990d261d5443a87f513320d7c6f888290eba21c23aac69306b223943aa88ec8ec343bc8cb4755933220dc3aa875d888e0a6c45b88f5100a047479785df10b91d5e3ab80208eb7228c0d787e88eaf1f640d78892804300843d947559be220123a9c5510a860dec3a8c5cf253d1cee2ef85c120fd1cd60e281c920210086010869f11250086010869911d9008639a802110091ce62a58543038a070c4478404804323947978fc50d264ad428f817b06be1544010829d0e7214042eb8459079600d4275845f10d61cec1db87090e1643d487c8d7110fa23343ea88c08e770c5443f47399e5e3f1495a835f0e720edc5df8fc5063621a239cc70b21f223444d5886a8e6b1cd4190886a8e6b06941c487350e720d7c1db870b21f235c445b473986be0edc38590f90fca26643994735853a1f9414b899910891cce422900911891c960a0863e882b105424c472383661eea08bc013004a07240e182e105be18c408b471b90ea170443847178f7e17043e14283938e11344d9408d8506023413e4713898209b473e46f7802e003437b4711874e02ec0cc46fd851a465a37bc51f015202dc0cd46e581660052369d1011f8e1602365c465028a12721f1c20f07c51b1610780af05420f8e13e912307c6091a361c3d10879090e28f8fcb002a067211bc23704860d5217ac51d0bd90bc617a82f120651aee7ce82f31f111ae68808639866e0632307c20f0f160cdc12444798c1e11e431c404b8a36012a35ac5b101020f2a00ac0151d691a9e00a92a08c4f00543134679802a3982335c0151b6d19a600a92888c8700546ad4621802a4a3a30ec0151c35184600a86208bcf00548fb40a9802a02a20f4c01503d1133600a84cc8bc3005439d40d7802a035a2c0c0150fbd157e00a8610811b00540464555802a190a29bc0152325042e00a810a89c700548a744d5802a22b2204c015182d090600a8240869b00548d340b1802a1552014c0150051014e8b185450795013e01e83de806b005429b84d5009e071401a859f0cd619a426e84e3081219742cd90132576155424d834d0ae616042f0855f1b96399c731805323ca02c22f0c6670efd10260e284dd09c615dc32a92af093210241a6c003069a395a204c55f081239aa2afc2050abe33722d1c1f3061a45d22afc0030912122c2468e0325be370a29bc4d5009e00d429b85e10abe0814729455f8abe081472b8581040638b491d8e670bce168c2fb80d11cb5179e2c087530ea2450c8c7871100a636b42438dca8bc3000c26e83470bc2378c06286e48bc3000c1038de68a6f478c02744d5806a013c26a91e325b51356205800323c60d361028dee809f013c01a41d1a2561f5a027c00303a2013c6f341d1800608140ff8dde81e73c2424d404f840a07e4706403589ba) (ReplayFast.packedGroup 6 0x1f9695f86748fbf02dc3ef47e1a2e608c43efc0b300351f7605491ea8fb308c41d18509033244040a184db08a61a9c3e14231816e08c23e8c34922d51f3e06089f08f8b149424247c383863b2a242c371073a12123ddc71711bd1ee645e82db0f5d1d5e1df83c309f63c1c80447178e2e1d5a3d9c51b23c11c5e38b88b8893700d427542e9a3a2126c32482e88e2f1c5c47347a7877e0f0c3d347178d321c5a3d4c02d0dd11c5e4778717077e0f0c2df84fb06be35c43c2872d087a112c45347178e2e1d5c33f850500ee1ed40d787da8f4f0d7c27d85bf1e0e35c238bc717100d1e6e1588bc685730a8415c47178d321a7c38b81a911291e0e28285308e2f1a7c38b88948eaf1a7c44a47398d2a225238bc6930e2e1ce403b87c08e7306944778177078a0f0c3ed8999107217043c184fb11711cd62df88fc8ca3194424f47178a3223da37bc5bf19cd1b962918ff08da70db48d04473856211ca353c4531d9a45aa31ad29b0c69190e07b84528c4f147c143819c8c430d6c95c461d8a22144c589454182f2150427543cd9b020e948ff83cc8c23123c2458f9e8bcf032c2c0c21522d5045600d81150236025c938455586f606322a8c4f9062e3ff22a5c341224d150e3b4876b21ea43e48a545379f3e122c7d4401380261842274c0130f85138e00987b88573004c15c433d80260cf226ac0130dc9133600986f68487004c121448580261b4a22bc01309d1114e0098452802b004c00a440980261a9a1ecc0130c4d0eee0098642863f004c310431380261872143c0130bcd02a600980a883d3004c0f44241802613320e4c0130b01071e0098554838b004c29b410b8026042a0e1c01309c502c600984d48053004c204402580260902010c0130161006e01480138e72008400d831f0a86004a00dc1c5003612142a8854b03920c2c1d083a50bd1008601080248037121439c8021038a071c0e4801b04fe0c2c22b8013063e0096012869b06de1c5a00dc021038a070c202865b0e724a9c3ab879b08ae004c00d831f07460a1a00dc021066e1cd40124013804207140e184050cb6121439c801300363f54811905900f2107c20d92c907fe412c1dd83d900aa0c4a3cdc021038a070c202865b254e1d5c39c839b074e0a1a242c021038a070c32c840488af008422b84850436009239cc0210e71121624288570516115a2a1c457090a0a6445044e7830e062419b84cf0339121614b8456863f1e9c18f887a877700840e281c31fb2409c0fb904c863f0c7c3d443b98c8a360217dc395220d0a1e3e787d110221f3c72e81a90f75008601082a507760ee434d82fb050e449217dc5430aa217440e2879b09cd0a1e3cd806e8043224c14387dd00420bec2428553818a155a17dc02105f6334c2bf82a6850f1ecc0da88dd0d26008692a87c51126008417d87b303520a1a010c8930f8a154c34c80208f8b224c3e287d903661f7446e47c58fba237417d9255035a0a1e4028287054d0bee17d87c48fbb1a643ab89d500410a1e0e281c701760a1a132c20b04c91f4e376878523351f160e381c3013a1f123e8ce5d250d1f3e3fd8e5d11391f361b490090b8e3e1a3e4c5c121f91e9e18d83270f4d1f161bd824e8c2318443e141b98372011424147c38a12138c87f47bf8e7e4ab23dec1d30cf11ee601c84870052037424e47ad8a9a174a3d2c37f254518e60cd8199099e18e23cec011001a055a19ec17d09aa0cf2362c0e50309002e005800885730e84107827d03ce19941be82b909aa05f491942b986fa19941d0820f067a0ae436246358c6a3b5a3aac3950ea91a76264869c846f000c11b478d8632492a3a8c28f0ea11b2e29186ca8eeb0e6439e405786f2015a0cac5190329035e1a180d68d6f000c35b475d8ade099a20cc419222d08961b08dc8843b089410e41b784ba06da3adcfc71bc100b6330802c8eab0a3c89d41e9874207a2023d291008d1a9e1bb86a68ea70e3487b475186d2393206bc35101ad1b968f486e50aad1c6e230847e8d770adc09991c088af0a2422b87510e360a2438b82890ea60dbc1ba87550ea61aec3ab84848eab1f3c42b81b3004221823a8c71b0ea20a44449475186de0a2439ac69b0e2d1cce332925c8e470ea41aa454986f6152238dc289004a20b414e88448e2f15442a187508cff11648d54607855649822a9c7230eba1ea222bc69b038a070c202865b0d32115c2a585430386071420285a90eba01dc39187a888af142c7f5867e85a70c5415582d285f715442a18feb0b9d045e3038c1a80431f640d787b30fb2069440283af0042045c28d854b0386455c09d9169254e195424f849d09a24b4c8d541178d260bec22b8117064e1f0a08bc55307160ebc0108457022e0dd419b87d9035e1e743ad87170f721d5467385150c763cb22a9c2fb08ae0c9c3e2445791ea1f6447683af00420d741c581a50aa6115c38d878e8aa71f6417d88ed034a154c1d7802106ba3cbc38d878f11ae217474a88e48e3713fc0e481c321f219cc673861705c20dd4399878d0e35154e1d78021038a07240e1880f0a2a20542a9830b0e6a4a9c3f786171ef222ba2a9c31b0ff1115e2a585530c76194c3428fc50a2a203a17dc7d90aa2152c2a987a5034a0bec482891910363f147978653110a21942f489130c7a177c85442fb8fb21e940d283af0042)) (q (ReplayFast.packedGroup 6 0xe0a3b1d22f07f915c62b880088dcf395415b87ea8cf709b437382488ca30d3412345e98b5e162c2f445718f961d8a173c57105cd172e33d85cb1e05050647d83fd0282194240cc569245517ae8fc85ea902f14847444815842245aa3e0c03d007211fa2f5c7c10bd5204602c805d1fe1202e126863f0b9d20264c381ab159d201e53784b1151920162ca92d68a6714ec2994801a37a1d0a3fed1b90ff6436c2fc90de8ff717d42ff90dc8fef05f48b647f19dfe092a3f6c4f309e226f23f5c2130036109c04b43f587ea016424f47e789a21afc56f84988c7f09342ba8246829f079c0a7863e812f006c04b916a8fbb12c467c47db86d604723e3cc4f18960f44624404787ba15dc023406788be126403391e085d304ec29182e88f8b05f48d147c184260932391c667041e1c8a2dac24d049601141a642bd8a7614fc29e82bd231102162da808507951eee09591e30e491ee63dc86628d7f134435f47b999aa39023dac65505c51ebe1c58395256d1eb60a581c50f570d348b545a78f56265c18a89888b4b16942d380208f570c741918c0688fb17bc38e847c8f4f177c680413f89a645aa09ac01f08ca3c0a04fc13f0269025e04b809e826b04d400d47a3869a0d523bcc247049615a477d4761a4ee021a3abc087138d03b618c80ec8e9b44cc3504741810e0a541ac83150ec11ce614985df24ce021a06dc0db1bda1e9429f87ac8e6f0064006811a8c27276c2598d3c887f10fc13e409f813e006a234c61301c211a239ac53f1e091cb61558fee8e5349ac63a471786f63d0a38ad1c90e891aa62ef82fa8473021c89589aa83171aa40c54233846608e41aa47018b7e17045b6453989f2466a0c5c18b0a711b960c5874c8d53062c35444c78ede1c5479c4225a1f2197c8cd9195098e0892294c2b11cb112e689a917500ca1d3a25bc56725661dd223cc72f2222188203fc08b18c100fe2828eed21da00fc03f4455a4d235c203fc3a30c4e01fc7e54303860610fe06f806502ad06e60eb877903710a7e14f91a4878b0d7c14a811c84bf1be437883850522078c12f43c386fa18a20c5c18b0f7606cc44a8805087e11540c587bb03621ed432f839d03161eec27a8175078a0f0c8ab847511ce11e438087950f0e1cbc3558851115e209223cc7bb0a1e14444834475873a0a8c38890e7017606f409b833b23d911560c587bb0366069c27a8175078a0f0c3fe8821102e198428891850e021e3c3c388af0fe2001c34d87ed0e5e207221fc18b0f7606cc39c43bf8c6212e21a3c7df22010cfe045900c831f0dec04e818e865b0a1c0cc418b8e2e237c3ed818b11de0cb419783470f690cbe899844500d6190a196c18b11de0cb480387b4865b1a6c1bf8509095a06d40d5919d235a226c3ff87fc83170cfc0c5832d065e0efc259869511fd0cbe196832f0f561f043d387ae887b0c5422a432f89662022196c66d065e0cb41dfc6950f8d0cb625b84ad03561f9c3e2832c865f19b4295832f096e12b40da81ab1112226c04087fc865f188c3d187570f5d0cb64598081120d062e19f818b065a0b6c446832d08d6062c0d68806865b062c23c81ad119e200445e84a3094a230a0c5c52b0a5213cc32f83bf078a0f0c21e85bf08ea062c3a08729087e022439a418b865e14a4295847509e610f42df85bb0eae05dc0c5872d0fd605dc0c587490dca010c04b832d0fba202a196c4f3065a19cc30b89ab1fe621ca396c83d10a21fb425284a310810cbe294852b08ea13cc21e85bf0eae197c1df83c507861ee4044843f0e521cb43a0832f0ce6185c8a287368fd723fc41084a51356241c3fd88788e6f0efc39b81051b5e11c4264883c8e6f1cdc47e47b98a5214ac23a84f3087a16fc39accef0e6a1cde4d588728e6b33d447e44d58756135223ac4f3087a16fc3ab83bf07861e14396843f011233d467788fd09e621cc23a80e5030e0dec42346e599ea1d24677817709e61b9439a87ed0fee0dec84184748e6b12941d5915712051b9667a883d10160dec12791eb030e084408180a888eb0efc1e2861b13561cdc23a4479919e1a54446433f867e236423c84a5095a1444279852b0e6a1ee4372418ba2a2062c67a87eb0fd9201e45e88010feb062c67a87eb86720cdc04c80930fd51ee645c87570f4e211c31188fc8e6b0b6c3dc873508791b9644c888d22a21d5c4174479895a1ed221ec3bf078a0f0c21e872d0f0a0cbc33a433f867e1444279865f078a0f0c372818b1c820cdc1ab861722ae11e433946e5867e234c27383da88f31df43a08177100d0fce1598cef00d6114a1edc4b10ac50cfe3da84b709660cfc46943478966234a19fc1ab067e1fd4403433f8cda204404081b511110206291885f08be14240bc834721fe43b423f81890c5a0cdc19f83db08f2067404081c4868f148c22f80ff0222058462f81c500360fcc37241618a46117c28481790336440435c81c5068e0582408c1b50ff9203e10582fa8eaf171c3ab480d86f63f4a3ffc5230fbe066c3ff86b8901306d444c48058d3623ba273c13b22ae45a41a08337100a139c876809909a2038c3ef4805820603dc3ef47ff812607123d3c44d0f4d1fee09d810502e51fe6804828d24d11fd629184848fe711940a280fd247d1fbe099813d08a51fae6e287df0fd302a40cc46398fbe18e23f3c6951041) (ReplayFast.packedGroup 6 0x28402981c90d2a151e2a38ca490c347ac11885570286114c3f5c7eb0fbd18be0508861036a18ba430c6950225214e2e08033239212ca3c6c6471b0211442cb82b102f60e9433392ca8227028468280a10226014c0da878c82271a6c0508053036a044c3c6c4ad1949151e2548ca282270284029811310a621843c68cfd1a0621cc2a387d518cd1e366888c6d0f1a308c42f84a91a15214e0508d0310fa0284089886110da214c2a380871795151e3c790f90a8d21fe0298cfc90fb02846804861836229c2089c1ab0142014c0898af510c22b4c3c68ac910be12a4579486186e22bec57c886d155200cc3be90f5010e218455d47d98bbe4122143c2150035072611887d9016607243e181c3067202642298287178502860da80a090f70dec04e887a89cb4a7450040a180a6139434a80a090f747ac2ab879d004a061a050c1b501411dd6285866506ee1dd243cc3a710ad21d605d816704621c4426784db02861a9c204472785620e8c0bd873304220dd472a87268eeb18ac3ba92a89013039423942d186b20a5c0e68d7d06660b423bacd790b66457c6fa4567a376492408d44738c5611ca2a0c5670eea01940a940a18142014c2568d2a8143028402984e5895a32b2259c29909c90286256805310ca02840d584b306e2439c4398809089a156c43a878f0f2643e43578b772012150443bc69b17dd21d60438bda90e70e74438c2a50af9202663c8d270f1a1294690885f185912ce256805310120dc425990e7158112ce22680870bbe1e4c3578541155e12cc3118b0a901331e458b878d1012217c2528b0e814312b4050486f8d362f82050c05310ca21b40d5886f10a608c405088710bda156c34d85d502de27442df90a290e312b4693486f90da2c14256844d06e2144455785c31ace218456048538176214a436c37110591c9e3158e51243a071c143872690cb12b4432486ba1ea2152434c7d51745219e34d8a8490cb014c0d88a7e90c70a8c1ce820f10ad218615189f090bb1b340cd4853874644040cc84cf10a5215e05d91f30e2121563ea8a4690a708c43ec814308a61d1c01c818890a3143c695484f87160e2457e454780662da21f1c2a1015e02c41be854707c502062e18ccc80a70204291816700a5020642780811285213e0d68081133a014c1cd8081054615f441b484d90420a640e68fde909706b44ce48499566171c590484796fa16fc5bd484587424682421c37b013a0a8489185cf06f6083c04e863e810306d40d580808fcf044407f80b9816a02e400d448594064024527408195c6014c1cd82a30afa0202050c371258646b42294081836206ac4fa403781a600dc050405380a61a540404113822625040d38926822706c40d589f2810302044d981b10226014c291808114e212142598cfa8227044c04089b2822702040d58af081030204029811312de148c0d88a1f090a12cc5ec4113822602044b7411383562af4040c1131396044c04088431fd61f9c22680870bbe1e4c357854112b5210e3f38113089a14444e488418b7e00123f3c9c70227014c040811306a70d4c1ce8523033a05147e384530fbe00e46d84113822606ac584432985263cea089c8410a2206ac04080531086113404385df0f221e4c37d86af0a8212cc0b2816f06522ad4556927902260d945524329872a0dc4152889f013a188c4f884cf1b622c4456a87e724f218ec194484383562c12040c0530102210634d8052810302044e58511107b271c4e4892906d649e2040c69b107a06c43558a8715062a14505844d0bbe020241fc36524f120f60d581b1107727ec4ff89fd089a16fc2888004907307343e64837834e24a241ac5c3153920ce2268a828a930dc404e85491ffe36c2418c3950cc249ca417c36f105b0a944f8482b8c6e120a414c08925852096590900915651cee1b588248c93192439d8f1704ae3c42413d04103f64262412c36513d9208e4b0900913c520862df85c312c5207e2df85c31569192683c904504aa3caa1fac64907e9025e1a6809684bf0c6c12f47fb8c021fea132c28f04c91b4e1cc86d28c4f0e8c313421d8cbe08720dbc661036d1a260b88688800b0e5400240018806000222bc37508ad1ffe05182fa8ff306d40d68942879716fc8cd42138422084c1e547cb851a25820f8c20b03e115062e187ca82c3170c3b6405380a606b40da894300a606d44b78053036a26cc02981b50ff215043f6852313921ffc0b080b7016607243e18337013220760e2819c8fff1fcc0a687ff131e0c544bf47ff8342263c4bf89c112b6186c155837b013a420c67645418a4619942a047f980a61bf60da81b312511ad63b6893089d30d6c37e40c38a46117c0b08c5f016e030c3e141a186be1fe2040c369051e0472029c7ff103a1ad44ce8053029a1fcc40f40538a4605e422f8509010200d42758161016602dc02981a109d10586284852302c2026435c481f996632ac62680ed18151fce29187f3103e026404987df038a066a40fc5230fe61fac31c81c50fbe077a35ac6b50fff26740d58ae28d6b1994291881d0a83142c899919d01261ffc0e2854108ca1ad43d28655093920764ce881b8362295a0f8c36702ea0aac0f847eb86ee043c0c347cb851e1822317c1ab15c10e0e2ef8cb083bf44041a1813f0d710086231862f004101060ef80450082))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbee150820f10f1025e04e87df0c7204dc04b42d582060622131d0ef003909861af9278845714641ca81290c7a18945e2879306663e0a03fc1cd1fc1015e657813d029634b403f80570d020f8c5818feb0b79015e03f8feb045616f4540832100ae37fc3938c2a80af0d7427e81750cc22b0c4458acd245e11cc02b8b1501ca2c3474a851508ba1e3c36886ff030a10b4219876c84570a747f5838b04562a041ae83b70e1243d4581826118ee2f7437c86f121ea177c45781e3005a1434131833301460bf408f819a84c3131428688af17b908ae14e838b0cc206440bb8519034a28942ef8ce90f1e1e4c3cb86f30d661f4c1db862b065638cc13081e3149a48bc02b82b1151e2a2472884f708ba0f9437f822b086610ac2178edb210e033c825422b800a112c2b141ef87161c3a03fcd2d071601fc14e82d5065e3a1411583b71bfe19940de8ab10b86007403781ef159908ae742829d0e121c2c87a82fb045609447248d2518ee18f47e6422ba27a1b4455889f90b86022c27e84b30456061456681cb01ca18ac17242fba27a1b440de8ab113f2170c04584fd096606144048acc85ab0cbc2de41ef86f218ac158884512163f946f4407f83de01fc1c59133088a0a148ce80f701120b5427387e1244e157c724846706b2178216acac315622b341ad85c3003a22fc66c41ef854e0a740c88519034a0cbc7428a2501aa07bc2ef876d04163d5422382d505f501fe03f8bdd1d0a2a0463b8b790bbe0a543d4407f80fe13148b9850d0146220c5ee407f9d0a0e2c5618ab113f20a542ef85c30416022c03f8f550dd214543788b1504c2078439247a984161ea403fc5c300fd220e14a85df05f6082c5bc45e1910e1c2487a87d51a49157e5a58ba915ae0d6c2e184e71c923d52233cb3b11062e7209ec13d195d07561be820f0492448c1d486671c7607542af85e50bc6178426b83d8884b33d408387ef02e504f60a58425027a119c69685bf1a5d119e2338d3090f306f443c44679a5a119c2bf888f16051f4e1c481a5003a28e2233c88f053a119c1af84fb0fa636646ff8fe891170c6c56b4467853a2fd458e83870aae47ac71180a3023e119c647825f0e12222a447c1a500522a02446c4fb1fd1222e8cb801d06ba310c2648a98910b0e9492c47d39c462c0a09ec425027a1a820c0c31b1fd104f6696813d0afe2c0c2128d19071206043e98b9316960d7c27d919b053a0c6c89047d387121f4a41ec0cf00111f4e1ad883d0e1637fc31044678636323a1d8c06b003506061c4814b084a34640d28d2f09f6466c3c486b3003a30ac4448a80827b04f46cc84251a3206045968bf517520d6c27d919b0f121acc18d8886830304f40a584251a3206046978b79052a0d7c27d919b0f121acc8cb87850dda4034044808b063630146778a4c83030a541ac818109f6466c3c486b308ce465a0c0c359052a36645c98c8f04160c54443870b227a07346be413d8296388c2128d19027a060427e80d5034a022c5618b1d0fa6318209ec4251a3217540a58647054e0a7482983b307620c8444284fb23361df43c286ed027a28945ce8889820a0ddc1588071231904f614e8b7920a6390c71f83a504161d440af82a906160c3409e9179040a41ea443c621076e0a5459648859532310c67787ef05f120f687c8d711a5d0f8e38883a7017604c409b83e2903b01dc38947ad960616f60d28a808b5b069458144258d2234c2084c0f90212006a106c4250bb616f410685ac83832d5c0458a5c837f06fc0e0815e8d070dac2c9414b82961a7c4e244ed9f02402219fc5c72012022c6ba8784829726cc4ce89c7067e271440e8f2f111225bc40e88850fb20e1c14a89990d32263c4e5883d0296028c494835d13921bdc3be878921ea1bc4359868304c60bcc8cb414b9f0a052c0a280b1052a266449489c906ba13b4223844b23a626a426980730f5920f634c8999107922164cc814d0d3220f64e589c30a2a20f240ec9991ac624a219fc9c7133a26cc4e2833f110a19b42ea888912b63cbc40e835f1ae21e1437685bf1e5e14142f6896f070e06843ec8eab110d222634989c4903b25bc1af8d710f0a1bb42df881d18c1221634c89c890431bc42ab80a32385207604589288e7b2074806433f867e26ca1e5c5df0b250cfe4e3899d067e222c4a1433f910a271419f88211286256c27d83cb0efa43d43eb863b071614143c486b30c4225bc39e831b131d1cf639e801d12fd1cf61d0888103ce1cf2410c69313950cfe3e589c7133a19b441084fb070e0d7c1e587850f121bb43599197067e19b441085051112250a19fc33f11170694494433f926e0cfc48d488982ee256c443d00d0ea2022410e818d06ee25fa442c9c90d322712441c5c306b63d523e5c8830f962692441c295051e255a40ec8bf09d1148e291881c85a30394168488186ee35a407e873388a6063221fc43f0e6521f61509122849f1d2412748738b2a478c14047d98bbe272a3dac3950fb11d6e2b485cf0a8a06ea173c7f106920b9a391c17906f61c8a334c4fb0795151e5e98bd500662c9a10cc3770cce0eac292887b23d63f1c2ab8d8f0f3a19e4334831304321ed46c0415790e6044c33380a100a618bc1d5852510ca47ac2ab8fc70f3a055c26a80e1036a1a542a385090eb602148e28d8090e7044c3178865036a) (ReplayFast.packedGroup 6 0x16be14785ae8cef0f3465645ef86821dea089c0f50bde044c543867702260e741b6869b077a0a94368c395150a2a0c50585df0b820da48248032822719dc08989cb02261a6c4e4839d10e21d5c3c790f90d1726cc804895a8cef044c4ce463992ae0e544d287cb0b5d18960438a828bdf03d42f781b10d3626722f7c0f50362272c4ce839d06da27241de89c7054a1d544ad4555829a32b2256c4ad0a6903d607a8b9901ea15542f781b323d604c41d585251f8e128c5198c2908a633d42528c268bdf155407a81b3183a30c45198387012e2cd4616828d0b5d025e406889f0e2e03dc26980968b5f14442ef85c32271155607a81b512fd141e089897e829302dc0a440f581ea155407185068aab15540d985670316219448f4567822625ba2aac3cd00a5141e0d98a1e896720cc53842198a222a1a07ac0f504320f9e2ab91eb016601c4054421980a61bf40c5c861043104e628789c281eb03d409c818b1fd60f9a0b0c15702c1062e09c818b03663fac1e6881d06f329fc2528a7c83173fac0d9851102ae014c4938931125a11343b685bb094a141c495413982720a141f3837903160a140d98a0b079a0d6c2d74161836624d209cc1390366055c0298567126904e60d985110c56055c02981390eea1e9489985bb011205841ad8f5518c2275c63c8f770dd10586288895912c211343b641398a22249c48e8931089a058207ac0f5036612cc0718a870aaa04e41e6835f01c616be53f81c7148d12ce0d981b5096624d43f9856790be276c29ac4a513a512ce0da89c906be14440da89b324f2271a07ac1b30966038c07a8a8687cf06cc54340f5896606cc07a80e3141503d625980e31b260f34105828d01c606cc1c38a7f07ce1e4c37981c7148e0ac407a917287cf0f9c29a88548aab038c54244b3836a1bf442f841b80a6270c25289c081c7443c67780990126038a1e6c071077503d607a875e838f0a4418d81ee82730dd40bd83a3056204e47288e55038d0c3e01c91ca802714846dd86450bca019c00942c58a3204a431e830084ff13fc32f836101160c3c804877d0f0e057c35882c481af035c13f430f8b8e022c8fe900885af0f547ea42298cee08a2161c9ab0c3603bc16b42c186c6082c39781cd0b823e1a112c6ed0f0a1cba10ec133249107e610585c10cbe07e4160821d0abd07e632f90e305864804114408f844a1c2a02bc08f00ae0a945bc405780ae0e92047c057085e086c68c83a505460f540478c4318422e746208c4506d21ed4804408f854610bc10d8d190baa0a240e68df91fda0c9418b814b011e196c80e82c303f20c3c0629172861f0d841e6830f15ee2f4468b879f1a350f366aa8d51163a1e7c5fa430f8f9a186c804820b17ce1e145f982db0dda49ec51241f9991e2ea41878c6a811f07e43b1808e874b10bc35041ff885e34ba02bc55300ad07ce0f981f983f208140fb904683f3405c0ff8fce83e7427c7f681f92071015e34a80cb00ad023e06280d100f5015e02b85af096610bc20d85bf03e6023c02b85551dc603443a58625213507ce02b83cd0aaa0a840ae808f085e4b641bd8623030e1cdc259841b0b5e16fc84f8ee30b42089c2f7807303e645d41d285668bdf015c2aa909f207207e40688fed213617bc312c437211516be57b81a9194d12ce66481a916350f3602b842f1a32023c2aa83d5079a3fb220dcccb03522c721e6c4b3079a06a40e68b56879b0734558430f84161f3211ecab1039a2b3208ac07300da006a047c5bb085e18e411f8533022a06ec2b485cf0b5e0a84047811980b645e2047c08f00ae057411e408f8cb20ffc02b855500de0574062841b00e601b404781192376227c18786bf1bba3e2c7d38ec11dee2eec7cf430f874a0c3c1e686e6822b10bc31c853300ae057411e81148aab0c941938c10847b188c1a541158542057411f811522fa1cdc047411582ba08f411a823f0cce031406892d90966061c2aa83250e6e00e426884cf022a46ec3fb83a50d16127403d8ddd0c4a3e2a361c35f0646223231cc42f0ba918960fc8fa289d7026c6c3443388660a741488bf288672ee41498cc8885f1a6c217424fa522093a109c21309d510be6578625086610ba319c07103b9189634d805684570a4c0f1822a877745a415987de81c702a426884cf033a066c1a080b70fbe0eec07144339fd610ca0c5c2b122e608c405981092431029e05a8632814b029c052818a896712cc60845e18ea6441467445bd86ce44c22afc28f21f501fe14c807e8a17142c698452983c62f72196c3a30659142e2ef8bdc88671a6c21944fd8032003494b4433886632ba259c1a9159911ce33c810905c5117628c9244886733fc6968b79075e015c1ad829b0d221174923843308e612cc0d78a4d063a0edc0f78709151e12f40118a24896706bc54d4473875e4b62219c45d0d220a6c2e1835b075e015c2198d310966008c63b84731a4912ce899808918ee2f7418e842c88e70c740f7446788961b0a22ec3af00ae10bc1d7805702ba10cc1d181c90eea485c8998143017e0662219c3af00ae06a4581442f835e2a02216c35b0e7901061bf850b203e0102215c433085a10c485b42e9874614a215ac2e922d102361a08349056a02321f1c6f50e1613a2199c2a1041e1a7209ec4c522e614343ff405799fe04f434080570d41)) (q (ReplayFast.packedGroup 6 0x16bc13f8d328ca743d43ea8c728aab07c453e4209851a07be18a81ee83e308240d981f10fc612942aa86530cfa0a1c34d868b0daa2dda345cbef171a0e542d78d4c8cfb1f8c67e46538fc62e3c68a86d50d36353a2aac7e304cb001461442518d3634da0f8c4a5196a09442aa800504ca32845a887af0cc231340f88bb284a30944656426581ea0944607420984121f8c31c4113a1ea044a104c65304ca194c104467986c2287452a8a45051a0c548cb465384a218e62528a7e8c5745cc72c8071056e1f7a145c38d0515152e15587b688c7313465688311d8d10264578d2684cb45cc0518a8702261e4c3798a1f15060994505420994ae03d4050c359256a2a1c0508113140e1e5a089c625143d028614881128123055c20440058122014c0ab80050142149c104834b10be18e2104c09102ae0afc1158005041221d4204c6fd133908260488157000a267415f809104561c440298d8f02ce133c37e8059081102462938209057e03d4048857f000a1a82048c711026e059c26781bd017615fc31592a90122456c8bd91f10a9508261048cef0132024c082837708c518be590844d15f50826050870f000b0afc002901b045506ae3178208800b0afc0d580048bcb01dc2f2428586d21f220d5d01b01e902860d581ad0142267405081ad03220a1442f865307e601dc2f28cb68ca706441ed45e78962089a142c1ad034e295c050c695035a06ac142899d0bce217c14280a1035a194c44483f30cf22d4c6518cbd189e13b465b46798bce0a141f981ad094a32b2329c85f035a32fc1f984a5198d179e0d681a714ae0a1615f836d050a0644002c2bf203601dc00285e58956089a2d1c2e50cb607ca142d0e7045502860d681ab0d36168c142885f1336014c4cf84a50141168e34d81ad0b45118e0358679243109065c587011719008623186451b7617942f182410042484c32e405f80be4812143c711026e04c40b384db037a02ec1d380710152179c1434485890a2912309c4ad0c2518e64a284a5128d18be00182e08bdf13d427889268ad7144442843eba1f20faa29fc56b121511be01c918687d71a2c4e44287850e47b21b3c2a1041e0dd41f5422b800a06d407a83670d3611bc0d386950c5e14fc49a89310bbe3a543c790f9126600cc48e882f0456248229fc3670d2a18bc28784890d36217c29584a513a212b44da8841139d0c4e189818688df18bc4a58695129e3a543c790f908de246c4a086f70d362532237c85f094a25121b3c62f109618bc3fc893c85bb14fc29d8652845f266c31c89a6836306c40d581a7125906c64a381b113ed001604386ab036a03d458085130356069c1178005099229fa002c9d7125a3fac4db89d9089a16fc34a800513b508be58081ab034e270c53f836d0bde33bc06590f0810f1aac0da80f5010e014c1b6822f034e0fcc34a869b06ce20b415283bd06820d0c72892651baa2a0c029876307e6069c28984f1089a0b744208a8485bb2a345508a510b7e078c1499025204611bc2368f41206219bc16e878086cf08bc34a869b00a60fcc0d384f10cf908be58280530d3608bc1b682a5077a0e7c1f9883b089a0d9c1b582930e4e04721b3c69b160d08be34d805307e60db434a875306ce08bc1c68395245e2b721b3cab3156a2adc1b58760845f05d4278820b01160d9c3ba882516421e1c32f86b10d8a08ba3bac5af0e2a2c8a3afc6ed0b7908be80483690b8e08ba3a9c9e913fe27ec1ca85ae810f1aac0da808700a6069c1b6869507e629dc53d85df19d21e3c87c869b14f200cc504882d054a291414981e30ec617b4817467d8cfa2a0a39bc7dd1a8d19f65428a870796282a043c6ab036a03d4029836d15f21a5457e80870f1e43e434d8afb00662aa441682a509922b4c1de89f303c60d041a1867d05261d8c9328e5115e6375488146ad8d5a00ca1d8c07107611c9e3938b088e2b082c147871500651c9e2ef8b04845f1df43c2815f0dda0aa4717822e814302844d0428b84160a2c853470f8e1e2b8a368c4f309ea27f2355c6ab01ea2c040d68cac8d5703d435581ad0da21c3e0d989f48da30fcc02946ab81ea2b8c02983f30b47069c52b43cb8b820da41e54567a50a0a541468ab2836b2e640da80f50ace132455e81a7143d159e55e81a7143e385c1f98077044e12ac2588be48a0f1a6c59743098d3628a20dac50701ea06d44b481ad127106d60da8bb2827b168c184411394020a6c51340f581ea044c09e8b9901c60ba41e68bb3073a1a5434d90f1054a287c5ed8bdf16522e8c5f0926317c504f607a8113027a141e34a8566827b25a40508bb082271b440898c310e1e1aac0898507185a2cd42ef8087051e082c3c9813d0de61d4c5ff45078226141a387c11301ea302a368c11301ea1a54605467787aa10120c5c39d0af9044e08983e7022603d434a899d0d2a19dc0c5881a8cef1a543f9881a822703d408986770da20e7487882a50fc6385c69584a51a451b461ca8511073a43c417482a50fc6038c34d8e170e1e1a1436887930de6129439b87268e7b0e7487880c50e9d1cde690875316e91c3e071839d21e20a9434d82e90e1e18f45238b4518f21d5463d4727990629245a3875519091c3e34d839d21e20a943f180e30da31b446938b770eaa34a233bc81d0cee1bfe2528caa8dcf0e5452f8a0514aa) (ReplayFast.packedGroup 6 0x1704019820b051e0e4c3c487050d5a07e43e682c70822429460c908a88eb18741978af3162649e455f412f800a04bc60f8c3b036a11346b343db87b6118c0d38a7c866b293c0e68299066a0c5c1518fd488c7028457f83db81420f6a1f1cadb07c60a6418b8fd4865f2bec5918511065d04ae392812b00ee478a19aca4f066a28a2197cb230c5e2c8430f8ac4860b1a6c0f8c1f1060a2d420f8c1f1065e010c18280a107b632aa197c32f03e20c14050800508c6041c76580890bca331460788531985118e1828cad060a1bfa040c5c701010c160d682ff035a01dc00280a11596089c1828449000a118c06683d52365118e19781f1060a13c41ad80a119ea12c458885c706420a5c0e683319fd20cc43e6432f865e07c2021c1070cc63b2c02180770f710c160d683048887190c2224409870a480a1f1c1cd15a10e463938abc86131684356430581422bc217fc0a115550bae0028b3485a30c8416842d58ace2a8a13fc0a1000a2b2a132c3050742087400d41f1814207c4128c1ad0e1d07c652b81a70e1d07be1558315248104de0838509239e11fc316920a82272d3c2df8b5a81430f9c09b8113014207c410487f5099631a46458a4b0a2207bc13f413784a2028409b850f0226132c1328c6704ff03d41b28ba324f231e2132cb4d18e22ebc045871519290946050811303e219b43fa84cb14a21214435877c826f04dc0f7c1bd022611d40d98c4c826f044c12881f0822707c410480a1022604dc07a87f514fe07bc288836504ca2db45959279171509961c8851102ea03d41b282ab04ca40243be90f50ab61a1a132cbcf07a634420f7c175171e345413f8bf0826f044c0f887f505aa06cc18441138142044c07a836509e604dc3ea878f21f219d41c882ab0cda07bc804884683df028432f80f506ca07c43fa90f903de05d4352866d0a8e082c5b441ef83de40249288a0e83df28240198a76826f044c05081f10fea2a1c6828b7f011634d438a8be282270bfc08984751969044e17580a10cda07c43fa83af06be044c07a81370faa07bc3c78797036643e4359826505221392132c679141104de18a81b3142629ec0d08a2a822707c405084f30fea001417f81b3070a0d7c3368a3f142629ec54f8835062a0a6c7f440a183e2044c26581370812099405084f508c615541f140a183660282132c4cb04122d22050c13703e2099426587f508860282204c4cb18f904de2658113168a044c09b8409099606cc23184f50a0e15561ca85af19261a6c62a4507975a1a6c5cf44f598961a6c6374463899611d4626440983e2132c3fa8a030812118a265c1bd0aa9118e527869b148110260f887f5075e094407a855508c6285a128c7f5037a291a09bc11303e21fd42b582530aaa325c528869b0ca5044e0f8813702260944204869b04122d52128c1b303e21fd45054113826e0944288826505560e440f88361022605d40d9830907c60f4c418878f0d0a18ec914868b0d36330a1f1c20910ee2eda184c02308ea32b2089c13703e21fd408983e30d36082452d4113826e094413281f10fea0c54221830909d2044c38444438fea0b52184c7f50412288a16ac02314fd099607a802304c9094609b81f104a208245c7425183e204dc16a82510ad50b563fa8a95041301dc16a413783e21fd409b825301ea0c24104844303662d4434d8b7c8887284434d8a05071b0d6414881ee841307c43fa8137071a094c07a82ab06121f543c7866124be05d41b0820910ce1b9a184cb7f03e21fd409b830904a3094c07a836105560e340d9825109ea05d46548ccf0116170c22685bd0abe1bbc265844286131fd454341378ad60bfc09b8a010a0e06cc59241378ad60bfc09b83090ad606cc17f886f17650c261b083090d8a286217fc13705561f543c886fb0c7a0e44388811f062e0bfa09bc00501ea04dc23a8a330366302a2b5c1f10ad62fe434d9007177a06cc515456b826e2a1c23a856a88c7291c0ba84890366118a329c1b318ad15ae0d98cb488132e343f18b5a87c729843f18a9285ab117c15a428d86b207ba0f8c3e703e2139c1f18b751a3a07c41f1840905aa04dc07a8361051a348c2b586530ef915ae1ca856b0b5e40246a1456b89de343401987e4851b0a341f1869b1955102609b8bd887c70a340f8813701ea139c2b584a507c619f4695868b13561df487a84088d171a2c689467d89ce1a6c656428d83e21aac5ba82d5026e03d4273828d18fe2f9468383150cfa068469d428d85aa04dc07a86f30dfa31cc1468359062a07bc6a381a11a1d1bf609b82d501ea111489980e501120b4c63946f386b22fb45d286c5852e07ba355c1f109ce1aac5bb813716520b545a2813701ea0d640e38b7e8d5707c416a813701ea139c25283e30cfa31d4146926b1a5119f609b82d501ea139c222913301ca02241698c7487c704dc2738bda85a7082c1468359062a0f8c27482d30e16185c89e8e710f490b5609b84c504620e8c2678e5906720adc399413782ce1c4405d84cf09b604dc09884530d4e0b5400d4639870e0e2c515462b94c61f545204555874618aa143c0710fbd07c60f882870aaa06cc34a8caa84ff082c1c6827e8aab29f4143c1f109460a1c0d984a50d2a32b2143c1f1094618e20f8c555036605d40f88d2319f632ac14380f516ea2f641ca820b0d36))) (q (q (ReplayFast.packedGroup 6 0xa8c0198157008225b44df869b02c1010601981570506014c09c869b01ca069c4e389290fb21f6a002c0370512055c019808701220a84002805f0afe250449e894b126e24ec2788359089a170c0e6832100820cc44a6405f806e02441508005010e00cc02981570a4e06cc0b3805e836700dc04882a1000a021c14481570066250449e894f129624dc49d84f10b860d641c5844d064207347f4894d008344cc020883c82cf0a840e487110f3a0a0c08f81d712fe0a1c0e68009019e1d32048c1670121068608e89d682cf021c01b8623054d047602989d106ca055c08e84a5139e49e44b84037806e024208ec157094a26d205dc52511090246019805f82ae106a01bc03302ae024402f894321d600cc0ab8037203625fa01bc167099e136438880bb0066014c29382bf061e1a6c06d811d1b1e00dc22d841d08fd04760198157057e036c4e385d5050627c419d83d5004e17641848157023a21344de8299050904760ab895a81b720bc431405f812200cc0ab89430afe1a8c0b384db099e1c4405d83a70afe05ec019805304a2001404381c905fe0dfc22280db038647d402f877f0ba618a2048c03300a6055c07a80911282251c4a589390a1e047434d894d06ca49e434a894e823b00cc0ab80911272252c4a080f50a4e0d2c49e8623070e0d6416a89370b8616bc4a786910baa253471f81f903410246019815701ea02441ce857d0239069e4b189e30c3e279a08ec0910d2a00cc1ce869b01ca069c0ab8283137e279449a89e70fb20dac149811c834f00cc894816182ae1d5c1f5878e81cb00cc0f84091806603942ab80b3016e024405f87c281cb058435180330c4606cc0e4805302ae44cc222808901ca069c4b9895d05a626420d3d13301120dfc01986230366072411581570a1e18a42dd81a713ca25ec4b285a7085906ce0ab822f12d1069e141896f0f961db4146899482c300cc0298157034e05841ca82c505f61d642d786a30572255c0d9891c85f726840d9892c85730df401981570572069a162c9270366266a15cc50f02c2055c14186290b760ae44ce416182ae05844d342b983661ad2143c96512ba255c0f7895484a3083c15c843e83e3055c4b741a7923e06cc4b440f5845603d449d4087812200ce1288033054a1a541b7924f21ce021c0d383910bda0ef41a180770a4e07c4113845b0cf642e4208840321ba0fa4864425184a2069c043425b870632d2128c08704a201dc143825b05890a1e15a916908ca0a1a162cc9b095632b212dc1b3010d09460d98ae283e32bc42248aea83ab0e0c5d940978c66092a023c713008d021e019809701422a0c04b8033010e028615284c90afa0d0c22e40878142075404382bf0066025c1b782a5249e1a540f8825b0a2609441b29279150d096e4fe89ff0e761d82050c033012e20bc0508a4484a3075454240a18066025c043836f054a493c34a81f113e62a1c67487910df6028210cc5df055605dc7ba82c504b626ba0f8c1f1143d021e5198033012e0dbc0f882a5077a0d04043926506f107c60198007012d075634d809681430aac1c9831703c64a0439c4097806600a404b408d8cce0a841d483671c76075405c85bb0b9a02340379112812f295c1288033012e295c0198097150600cc04b81f11c460bec05082190d222a1450f825f8cd21e2435982950812291a10cc55723d6047c0518e230066025c17d80a1143a291414a840904be1c220f8c033012e2a0c01982fb012e18e405081f104320f0e334801d8f121acc00e42198066025c53841f18066025c10c84b305f602840f882090996121450f8295150e1db414685bb0786293a0f8c03305f6025c05084cb00ee07c2242cbdb14961d0454a4475852a0a32233c4f708cd0b0e1b182c2849f1dbc127446389f23ff222ec2a50a91113e04b887a85ff005c17f440986b21022119c00304650a0e141814a87c71324444436781360d9a184c3090bdd021e244808685d306f417443db8a26117219ac7ed02950cbe0da8b9c84570afc115415782ba055a184c15d10c90c1633285ca826b05f409a42ff803e1a9a16dc3ad0f4507c6541880705b618943cb86b305fe12c452981f118b10bfe52c81f114910b6e51084b1143507c61ac82950811028617d80f48067028401981a705fd00ce05081f100660b6c50540a180ee0282175c39b0546458487342c18c6a002213fc5a116c1028613f80a1034e07c401982db14ce00cc00281b905810b1e0638ea2858307c401982db01420c1400282c1150605dc14c844f0b421ab45508335025612ac54942c1947628f45178299089e0c22050c0a104ff1a540f840a181422c1416081f105460c14295800507aa09fc0508563053212ac2d086ad163204ac1f142c1814207c401982db060a1b44295829907220a141974239851e0b02019c23900662dd211cc03316f600cc23183db058e144c17581f106e2439c182823916fa0d9493c8b2884732dcc11c8b26858f00cc0f8869516fd04be1058838806701dc1ed830503e20dc48738695014200142f380331a8630dc6a28b0f19d6342c5f4865f06d20e5c0bb84ab2012082c69c87890e0a0aac9178c78806702840f883db0d2a0dc487383050bce18742ea84ef025e0d84113847500660e5c16383cb17b10b1e68685af17d500ce0bb844f06c21cdc6878bed0cbe) (ReplayFast.packedGroup 6 0x19ac3de809b0909119e11d82270e4e1ca421485bf0c161dac39590f908ce466c30d4729878a15240d2866e8e4f155420d81a50a690a0e22585bf05050bde17b90888e4b074437b4715883a078c31a46838ff61ff42fd860321c919261e285ad0aaa1bdc2d342c3862e0b0a320c6490ffa10b22d7c1dd0c81121619c8f0086ff0e9c24285af0d060dfa387c35f1fd11c1618d86388e0301ac8be46ff883e0f72002c0051c251bf60028b908df70014926450b800a142a294c0050a5110ce002843280af001402b442f800a10ba37cc0051115052e002814a838300140e046f3800a49fa24bc005092d1bbe0028ddc8dcf001491346d7800a49b2368c0051a311b160028e908d6b001489b46ad800a36a2078c00501e11aae0028d988d4f001464346a5800a2522351c00512bd1a460028b2c8d1700145614685800a25d233ec00517e919e6002890e8ce700146a8466f800a2a62332c00519fd12ee00284ba8cc700145d44653800a2932327c005180918e60028c6a8c6b0014629462f800a323a316c005192118a60028d088c4b0014586461f800a273230ec0051901186e0028cb88c27001469f4607800a35022f7c0051711179e0028d248bcb001458a45d3800a2a3a2e6c0051981172e0028d488b8f00146a545af800a2bba2d6c00513f1169e0028af68ad7001456b4567800a2b322afc00515cd15560028b1a8a9700144d14549800a332a2a3c005194d14d60028cc88a57001459d4527800a3082292c0051309144e0028c348a23001461e450f800a3042286c0051885141e0028c4489eb00144c944f3800a2782278c00513b913be002892e89db00144ef44e5800a2d2a259c005156112c60028b6e895b00145ab44ab800a2e0a252c00514b912260028a9a890b00145344475800a29d222ec005147111360028a88889300145e8443f800a2892216c00517e510760028bb88837001454b43ef800a32321f5c00513890f160028b1c874f001467843a5800a2c7a1cbc0051aa50e560028d1a871b00146aa4389800a2fda1c1c00517290dfe0028cf286fb0fbc7f3437994be06a44fd435d996606a40d789fc86b3193c73a426b866e09aa19ac34304221fa2164c289059208841118ec4866300142ea8699085d0c262828d6885fb0b4c08e41f982521b5c37c81f885a7001416982610f590b4e1f382d285f700145c48b2d1d2a2e5216ac005162a2c7c74a8ac285a7001413083a4858b001469642bf84c60a1a0f7c00504c210bc6a8800506be098415f84cb1a9231046a98c8d03de071c08f871117e50afe1308287000a09842d64287800a2a020ffc00503fd098e0d2819884c31a4c00e425f97963cbc578401d84be007434c8d2b1a4e09840d28263185234a45808bdb1a3a132c14a872884c30d7428081a504c2098e7978b0084c3156c13084471a522f6c1e28cfc84c346ac2988b1915ea2b042869278803b1a6412f8261003a30c41318d371e5e132c95a835d09fe0a1c5eb8baf0b7e0c5414e8fe8850f3cbc26592b51a0a0a542df8b6284c70694584401d84c2097c00e82870716132c797826305733a544344287803a0d746178f2f0a2a2e6493c8c1c803b0694565828707160072143caf10cd22c1a130c25f04c234d4797835d17be132c0e38c7884c3097c0d28b0484bf0a1c34c84cb1e5e09845488a371526288c12f8a7284c33cbc265869905723cbc1308a3f154229ec12f8a2a84c314541308359057e0b1433492790efa3ddc50b42c5949e11d451442bf948a11d450e4261947a28c41308a1485732a7c51d8c79071a289a143c9f50d3228cc5428a7107120f0c5414285961e069454542838b4219ba13ac005240e2d5a11ec005047909460028cde845f2e842c3422b870a086630d885883e300141b28b4b17062e5430d84f903e107e628b827505f907c67c08672836b001461541b3a57e17042df8b6a8363001468f41ad800a2de20d3c0050d2a32ba0d0c00518ed06660028b028273001409c41678b8216fc5a74161800a34ba0abc00517b904e60e68b4a826f1a64659412f800a34c208ec005195d03d618b860681cb0cdc0ce409186f621f2043d1cd1de20622031c09f2282006a02fc3f71d9e018c0cc4053940a07345164041968207345fd403782664432019c13719e9001601b8695008200dc0028513032200cc029815700be21fc0d889db13b2275c875822b12e620fc4c1405f806e017c875805f0066055c002822b010e25f44c48987036a0e5c2d789530c4612944c040878066055c0208335006e0014043896d137e26f44dd8365079608644ac882f1319021e02f8041006e055c0198087012227944f3897b12ca12b4414871481230104002851302ee055c0198661072e02441b280e501ea49e44ca89610a96208a07ac95109da259a072c03302ae0104002839701220d9401b83710a2627c414480e524f204bc4b040e582ae25444bb885301124b0c08e409192f2258c2d789e2810f017c020800502ae00cc31185350a26047202fc0050066055c41b40418d3600de0198005035a055c4ce400582ae00cc01b8005054603d402086950066055c152869b066a0a0c151828912de017c4df89bb0f4e256414289bc80bf00cc0ab82a505460a0c029869b12de04e402f81a706ca184c93c81a080bf032c9614041806e001434a8289054a)) (q (ReplayFast.packedGroup 6 0x122c2468fbe84b70cdc73242358a3249e2119c379035e068c5744213a116426c21b8ee283ab052c1ae81af03520c9c1af89f313d611544fd41c79a0a177c5e5417d8d5a10741c9855e82b70afc08e413f83aa096c5de40f98fbe3e1206fc34f0425011e34c842e803b011c34c8047018a032c068807700e201ac128881507620074085850108c2495a06ecc991946129c652401d80ee032c02380c501a2094440a83b101be036406e80f9038e00a409f815b003904fe06580c501a2011c12888150762037c06c82a500ee037409f815b8a3603cc24e413f993632b42538caa81bf032c06280d1008e094440a83b102fa071c03882a1054a08d40b9813f0266037c1d682330c96031402380d100d601dc15282a10052032c0e3823502e601c41288815013e0ec4099813f05a6056c659425189a648f20adcc9b07be0a240ad8ca105ba195427d825103ba0a341dd807a827f0cd48d5813f0151056e14483ad02b605f406f823300f6328427d82831936196c128828d077730b462a8cbb059e0b2c231428d8b7e0a348708caa8507328427d82270cba185c128c283196108fe35f91d2846b071c0b9823f046a01dc01a80c5019601c415082a50776134c26b8815076202a412843bb847e08d403b8035008e031406580d105420a948d5853109b6137c40a83b104a304cc06f92b0838f1a4c023c057085e031406580d100ee00a403882a1054a0a240e382c5008e1d6c3a5859f044e13040c081610476119c2df842b1dd5071e174807f0776155c1f784e70a6a10b42e5839706be071a023c077058a094402b8077054a00a4068842f008e1c4c0658289030208ec2d090b51dd210c42334427842202548b584271015150e0358071019a031c3d583b08a1727540a544e7885e19ca266c29d053212b2265c0b1103104de09b84ad052a1a42261c0c70aad011602284d4897b116c06943e7870a0682197c1af07d50cae08e83eb057306bc1434209852a10fc0d78684826f0a3c14d841c826343542ff90ce80ff0f9c104839d00fe0db4878873d054a04c406580c5090e0ec4880921909b61f4203fc1370412132c02b924f06760dbc02b839d07aa215c28585ed097201fc14990551fc207dc817407f8d2201fc1974209826e078e21786a08303112c3324137826e03440628fcb06863e1409891ab09a6032c8b583b08277196c9534137826e04ec03883df1e5e3f146c480b704be0a5434985ed03c606049118f0922d21b2c3ef41e3a0c640942ef81e318f90606206840320d2409c83780c704ba3c5209dc7f504121c4c13041378d2604dc34f825f1e5e147c0c0813b2212096c34c82a719661754149816720fd060609b84cd0d3e097c79780b704b617b415c83f70d3232cc2ea816721ca4354201874b218104de34980b705721a7c12f825b13323f1409b87690ed643d487c8ca10d3232cc0c092510dee0f345164137816e0ae434f825f04b60a34302832b0b7e04da195c69f19410a362258ca08303328422585bf0c0a1dac87c86f70c56296a05bc2510d2609440c0869902960cac321828d04a2097c2ef80b7070e0a5488f84e7076e1c2487a86870986150c63184bd16c9150e1db870b21f219a47f485c116b9139e1958643223e0a34128825f0bbe02dc1c382950a3e0c741918bfd1686318c2e085430c12111c2eb8c5b09f219d435c877d0fe643d474a8c5c8657190c19382511332190c12f8387052a0cac34c911514da0edc38590f90cd22992195c1af0c850a361288643051a26645378181035e26c2146cb67016e3194321825119b61a6467c818109f60e144d840b784a2190c05b8f2f0286153c672825107463f2c0518231029a3f1412f82950d3e337428a8e950d52203c3cb832b16be1acc8cb80b11efd02de321867f09ce094428f819b016e06741d18ce50e66141444091d3182631641468cdc8e67060453381af13511ae618e81af148519fe128825f052a190e885825089cf094428f80c7033506060c08250870b17041b4838505360c747f44103899a147c282864302061f7c35c42b98b42060634f8c9b04be0e1c14a8fc50d32338c62c8cd106be16fc27d818084bf1a7c061cf2f0e662f64273814b0cfe1a4c0618f2f03221cec5ed825f0d322f84334877d21ea0ae40e487368e773cbc5f147398a3e0b32061cf2f1766139c399814b1e5e1ce40d78bd91e5e030c50f4739a3aa2f62399c4e702961ccc33f8f2f0e6d1cce3998739029a3cbc3f9869917462f840768b988e733cbc5ed4737835e287a399c4e70952052a33fcf2f1765139e3498f2f17c61ccc7e28f2f17463cbc33f869f17661ce45ed84e7079a287c5cc831505563fbc39b47399e5e1a7c5d98fc505721e3c87c86690e6f1a645f0467f9e5e1cdc28082090fea1a7c33f871304c22eca39bcf2f17b11cce0c8825e8e5716fc5b4472783662e1a335c015050d09a60be86bb04d208722c9c2a302ad131637d8592890b14ec8fd43539412170453c432d903e2aa42e08afa8317212457c4127941e20d453b40258246049c56c401586a600940c580150e9d062e00a9159099e1b348f34015802a03040c54015873a0dc40c3818d099e45640ce80b3002a040c3ce4025873a0dc41968187031a133c2629159033a00e4012432d86e2026404987cf06590d5600385ed0df6427204dc37506aa) (ReplayFast.packedGroup 6 0x41e20c0c181050e0e9c27f837e848b007404a810905be0b8c122865b048e1ff2117c5c9073a0d0c1b790e7105e10bc00e806b00e201dc8ba822f019a02fc13f82490eb6101213fc75d246e077470582c50c82091e0c0822684530db418841cf839e18642e28228813706d40e681ac811b0d9c33383a91c7602e4107801d011a0dd421390430135086e131811c81370cf404d41c18382151a0ebc35f06d212b209cc1390c9d074e37e81b483a321cc1fc419582ca3e62080c16f04e501a61e08fdc80031a7c00040238a564024293400185460f1c003800102020a8c01186590cee0c1c32681d303fe18ec1cd83bd0e2201a401881d7032a16b420d85d30532048c7c940698cee0c1c31d81d107aa01dc03482270436125c1be85ca843709fc2d085ef1f46123484841d78d4a075c278419582ba068c1048031047a15540748299032a3f520e9c647000106f6123852a8047008c0de82a30736001c2be81ff000218ec08086470cb20f540e882a503a612cc10d8554854b0f541c18397043709fc2b141d38fae1e3c87c81d31416402423a41d3a1f210bc3688ce683a330b422e85670a56074428340238546001c1cd857d03fe000431d81010c8e1bcc01181d303ae0c9410441d789de1a8c27981d183a21cba0e9c567064a1a920cac21b135a3bbc77891cd03ae074c75e82231e8d047e83d85f320f9012661681cd1565009e281842e80030a8c1d0857d00021a7c143400180021a7c162400185460004873833b1ee6028c1d08339061a047c0138373000e0a9415c8049032a1b6487c872f0d3e06b2024c69f00910ae634f8198854b1a7c0b0427385923b42123c55d0a1908262b381a308b9000634f82a302f60824873837306de1754368804d02020e8419c830b04f20f541868001022f091c08b8fdf040e405a08bc205040241ea000c6950bb215f432d800120a63fb4852849700460a64018852b02e20b3c3b240018e96167c08b8ffb203a15940b7846d029600044019005082e01ea08bc4970402008c840823d0596045c2834247a0a6427c1018fec84130e845cb41d3a0a6427c101803b1fd905ee13981ea828b00b41e24137863a0c8c32740bb8a1e152430d80ed0c69022e0768652808b198432f838c805b022c01681af04120faa016c28702f607fc42f802d09f213ec314402d82f6038c0a581ff008a008c016813703a60e1c05d83e706be10bc50584e501c6052c36884b1063a223205dc17b008a008c21780bb048e282a05dc14503fe17040e9838706be008c0168045026e02ec2ec82a50cea20843be42a582f6218421481fe83a707fc0bd8045005a008c217869103a610fc0718685089213ec1c28663048f218435041d3805a06bc1048684830b13ec224408f870e082c04784e882f7008c21786a1004600b40228137085e1b442ea82a500ae05ac7a6803909a905261ba801d09d6074c1738246808b01140a2c02303c5011600e842f02f6199c1d58149030a47ac227837b013a01140a287f30fe20af41dc4185830a0a960a5820980ee01fa0c2c1ff005a022c0ae81490d56008c362820908520d7c7f485bf035e11d20a4c08b005a07fc711814b030a05243c682a48293052400e91eb101a0dec04e81430b690a960d782a4808b011440642a586be10a421f847508ba0a541c385bf06463fa20c2c42f017614cc01691f881b70c84292408b80460472016c023085e15fc3504023885e058401186950116061401680db03590616217839d0b2643c400a882f0d22282c2958711037a0c3c35180e90da217541928f5681171a5400a842f04a600b40a6882f0da20bec9638a0a804700540118286805b19ac01181570bda1bec0d681a1003a0a4c25c8529205d008e011808b0341008e0118157005a155c05192530de20a2a016c15704160a3c1b586fb025e00b49294023804615fc2f39263025d022e39787870d6213fc1b582a50b26055c2db81bd036a0fac074818501161992152c14d0bce1cbc3be90f51d2a012634a812e803b012400e82a50572052c08e81a903310ae62a98049054a078a150c2b90239012600e82a1054a266419a804902d21a4c09f81af1506097c2ef8a86838f071c68040498d26012428f8335133200741528168860b068c52b42cd94e2068c0d78ae082d3358c4fa81a914ad012615085ed009205a416680d121710b362238169054217b4024833513320a941a78305059a101c858434f818a032c0b482a10bda012419a8251102a05ac0b281151ebe03647d842cd87d2104c85f4169854217b419a8999003a0a94068834f059a0c14207840102d242841f4909482d305a40b18379090e3dbc1f48f6686f33ef41f48fb6859b00744cc8335054217b4166807302d60de48c381c486f305bc7ac434fa13a05a40b185d71ed611bc7dc4305844e02dc53581af193d096e491824f838a07561c881a9027d07160b781651f4d033e26886c6819305ac06440498d3201244cc801d05420a941448d6303aa295a064c16f1e65012600e817b0a3e012406780c908b23f2c0cd819f04da0d0c12d83a3049e4054280800f0f3a117c182812c8093012428f85d7244a15cc0e280950166096c7e541c5838a00f431341c5807a15dc2b6857300921a4c32e82dd038a148c7c280c104b501262bd8049236a46aa19ac01d02950a3630890968507)))) (q (q (q (ReplayFast.packedGroup 6 0xb40cc828703460faa0cec0c100ae00740ce8e1707e60f3418340c1885e058411280c1058a00b402b842f003a08c470b861b0c3a0c6c0424231844a0676162802d033a0b140168230844b1a542c9805706da0b14016842f003a1ad4189885f0c62385c36b822503960b84154830b071a0e0c131848886170c34185866e861b0c3425987550b590c3636b83db00620da41e940c1858a00b402b842f003a03042c986950626217c1864313805a10bc30984ab0c4a181c1b482350c510c361b682b10c62385c1df82e1096e072c3238225844a282c33785ad09121d443758ce8844b0894185c3c5034613b2112c2250061030602b82c5005a0074060830a85d30ba419740c180ae217c1f180c103390c2e185830d0c350c2e185830d9c2e0d2a185c625034a1132183c44d0c360694312419d833a187a118c05710be0d2a0cec61b03521892060c3a304622204267819d2202050c06087ea85bf41d40c6906a84ff00f413f42d7807a0b041ef42d385a606340c290ba85a742cc01090ca8583140492b42bda00606147fc42979a022a0c6168b590daa32ea148c1b119850a0e160818d043d08fe1ba824c81e7146c06780f3047d097e82f818520d508ee0d3905a845f1d2c241422b8ae20604010903b20be07d47fc4219a04e061481240b1803a02c210ac3ff137107fe1ff83ec816f168405b41d7882202da0e9c4af016d06c625380b6834f102c05b418d880e02da0c2c403016d060620980b682fb0a0c1a7417b85be0c1a00ac015033101a680c806881bf0d4406f4159808e210a0a7c01d0995051e1bb8312820703dc0814141875e0b4a061c0c30059024604e8090826f009c1ec40bb892611a2047c56d0dfd018e12f802c808715e431940238a0a3ce401c8746800b1a4c0024021881a02da002c695048a00141a5812b0d2a008400281ff058a091408e81b504761ab41e140138a1e18d430d872d094900160ff80051b76178c12280210d2a008c009804300e2018a042c1d7058a1ab41b587890d6624fa031c02100ae00141d480230d2a09146dd85e303fe004c02185210c8a199c0478063016a021405c809f0d7e1f12031c27d069208540358062811f14841ac8e9e80870b1421780431086019c04781b50d5a02ec27282190c3902ee07681b0811f019c29286a30c3e08ac27a4067826e0af2021c0bb0a95004e6dd85e30a42191402191e100ce45740094023800a36ec29083a90042015c322814f02f6008c0a38453011e02e413c830b067200e40c3408f88a6034c20c9211093245ac268811509c60622011c3a9061a0ce415b84530d7e0632002c42f02c2008c01080570a421914047868f000a0dec04e889f0bd61344402400580420564162817d01e209140d3800502820a540d2845d087a11320a0c1a5087d023e0108023011e05f40d382450d2a0d0c02b869d028208ea0bec08f245e06820acc021011e48bc0d38695008605640a081a082b3023c02182450d2a08ea0a0c22f058a19a43c486b3052a10240da40f1848a0662047c1a706be0914010808f0ace1a943458323058a0a548cb870b21f219a42d3408f86f2069a011c245085e008434a81d3245e1b9c0be818105220564011867d030a1a447f485c10589008e010842f030205641488695048a074c917817d0dce0edc38590f9035a023c011850c811f082c34a8245245e05f401086e7076e1c240a0842f00ae023c1e280f10c5e05dc7038f34811f023c16241818d2a09140e9922f02fa10bc01085490c6a157c20e84ad0a1e05dc15581810589074e34a84330042015c14b854b04ea074c16b4297848a008414b85670352149214bc2450d2a10bc0b0815708660b14190808f06fd0a4614b82910d210dae16286690da214e4314402186d61a4c010837c86ff1a8c0d484b286d71a4c0d340218d2a1a4c010811c84c70dac32f87b70e5d0086349869509460dfc010879b058a0fcc1318653087e0a541fe82a71bf50dfe3498695058a00b41bf810502b50dfe3498695023a0df6162802d03320de60d4814a854f00741534373896a02da1b3c48d09163e721aacf95091e41ca1a7cfb5091e434a19ec0d902a219348df433582de41420c5c32d03150c761368fc11cf211dc31b83118f820f8208fc6830ffa0c4408f4225844a1d42188c7fd0bee17f483f430f85220a745f441539a020a4c5d8401980b23acc7ed81528023004400c8078860f428484c85fb20a102c6058865082470e44091855a85f7112c05b42df85f60b7c82742fb8c0617e484e42e78872379216fc5f720a90b262fd8603214109be2708465102a006a133c03b00ba488c133837500f20acc00d8699084d099e1fc853b04cd03ae21786a10866023426640e981d203ac59b421f84de087c76482211dcd087e10f82232009036e0e980db0a950af627a83150a490ae616e8e36854b084c76d84351dbd089e1e880b6811f1704047412d88be04b205bc227016e33820e9c327064a143a077c1d309de1494077861e85472b940d18a5a853f04840d0427f87c24b341ef4249805a0d2a123cf2f048b00b4162422f883a10fc16981a509461a2a0c0c29306ca197c10581cd250504f615883990279028603b845b003a08bc8788341073e10bc03b836f053e1bec2f682c5105e01ac8ba8343228e0284122824d0b7606041aa904503f6) (ReplayFast.packedGroup 6 0x95c1528b06803b014c12b89f50cda098400d8257003a0a2401b818b00821a041c58269008a13ec193870e84d330b43618d008083095c0208b0884c3014c130825713e9098600d825710be12a457f40538036095c07181af15c501063498014806f095c0718ae28037052c020803701a20054128801b01c6007434c82a70702032c06283a10b0201dc1d8803504d1006e00a80c501960344038806b1dda014c128801b067645aa01bc041029601ac06880cb018a005400e80cf04a209841d88109006d0986158916b0b020d0c19d921902e244b2129c5c3048108ee28d873f0f7e0f3a0f9c5c10e5501060a5804101c60a9c068827e81ef45c432c84988083032c00e814b002a0a942ea80e3054e095c06280d100ee01ac06782510b020ec4145922300a6010423d80fb04a603da07dc5d504be03de14f81810519037618f83810fed014e07b8f388083007400a80d10d26029403b806b019e038c15380c504a2160414582a50baa095c020877700a60984172865b04be07ca029c01d014a034406280e3051232cc1298052814b0f5475f82b91d75014e2ea807b0b460a5c0298ce70f0a1abc0528ca0808301dc07182a7018a005406882510b020ec403580cf051600742ea831f01f60f540a0807b1966094c020829701ba0bec109831704750a9634c8014853f436c0d390c6851b082485e428b809e042c16b425f84be062a13fc01504a20314065807700e2160404f80f284bf06940934257848e095a109c21305ce0a9212bc0e3054d095617d8ca0824f049c50585c306a5094e071801d010332cc0b38b590b820204680423b9dd642dc11385988463038c2db4229821a20aa112c227210d0536143814d05d20afa0a6c287035e0fac0a0814d057d086e08e832b1c460afa10ac2530b264692104c1d7030a43320a2c1a3033103be016829f0331022e162821501de0514045844d034600b457f4145805a0822045c145011619ba0a2c2c5034600b40a280ed0ad503be07784f50c3e14942a884ec842b1a6c195420d8a9a37b472a41ff8d3e0faa0f4c9cb0d260faa0f2c25f039f075c11d41cb866e48320e0c299039a04f204dc09b0279046e6d892c30235019e03386350632143a097c5850bf604ba0dfc51b0d7906ae52c822714a906860d08f29031a3c9a0d0c181034e3c920cec19d1e42075c793419d830a069c791413b827643c20c8c78b10b6092a097c12f03fd04f67ea813d00ee05de0b7814a827b3f5409e8fd9034e3f740c28fd70ada19647f1818d001212fc7e1858900aa0bcc0bb81e5018e1d0c3b88efc82ef04f47ec81a71fba06147eb86591fc6122c047846b0dc6459c0b784ba82bf00f40bb413d827a0174911916f1e120fe47ee853b03ae057c7eb87b3094104f61fc813d001210647f0858f1fba075c7eb86571fbe17c4162415f827a002420c8fe103ae3f5c32b8fdf0be2057c162417787c214ec1fc415f890e057c7ee81d71fae09fc767415f827a002402c9170827b00840c08fd70dc23f72097c7310429030e03b831c808b04bc00e8b6901c6030c427813d008a0c8460e4045802a0a24310870f0e161c3427c913d0dea43e43579195008a185c67d8505019e12041688c1c827b0054144885f0a160c9c38784f903522bfa097c0e304a60a9a071c69f0029030606080e304b209547c840e39de6095c77c40c19f123e6c12e8ef4810b14dc246828c80af146c280845f235e11fc2bb8655082a0c42022c44708b20672015d0c7030a42da00ac42f02c200ac00a80c108d610bc00e8289058a1b441b580770f0a02dc357860b05f61992015c37d002b00740d6842f02c2007421786d1058a00b402b8045018213e41b486750f0a1bb400a83e3005640340e081bf07961a541ca85bd091100ae02b8045002a0f8c162802d0b26086c2524015803a10bc36880c109f20da433a87850dda175401582c500ae01141588289002a164c20e824907420ddc8fa81e90355005600e842f0da2030427c83690cea1e1437682c5005a015c02282b108d6094c3a8900d039600540e0836d037e08a427e8393209204f411285d9102e46fa00ac2c5005a021400a855e810b015c00e842f0da2030427c83690cea1e1437682c50ea2072c0a5802d008a0f2c08e822901fa12a40428005025d02162a086470b8d0116022808501c609142af40e3810a057c37c815f010a05140228057003a091c362870501c605dc18d8663067e194a0bbc31b09c9057e00e8085028a030427c8289058a0514217802d065a1ab43874145885e051416240a585f60672042c045023a011400e842f0462030402b816106b60b140c8846b085e069404286c5063618e43298cef00ee022417d822708810116217801d0b260b1401681a1037d00be1458369041601141c9817709ee098c1e590090f9a1d1433c862d039e1df4824802f0de208340af85dd01490a2e31785e10719098e37486ed21ea1e146749009071906fe16280150c92169c2d684b30ebe1e120d0c01d035a030400e842f0da20584144859304160b1427c83690cea1e1437687450ea200bc0bb865f07261df40af86f1037e073c82485db0bba0684052c28b055a0abc0524231803a06b2112d0490bbe08c20cec0b70c15030602b801d018200140ce8593058a0c4c70b805710be0892118c3a509e6068c2444225858a)) (q (ReplayFast.packedGroup 6 0x21418181550e46040a077c2c5053a173206bc0070012023406d8659085e1a84002921f0d0207a4122801520b2413424585cd0352179204dc119000d02360038591011a3c2c70282f903c5023600380610cb611ec158810306ee14fa030c08d03c5002603b80a90012018405a809b02660ec2030c00900c2001a004c007001216443804009801201dc04dc0070152079c1d080010b2200542d486150cb21c6410e814f04ae026a004c077000e02a4095813303ce00042c880150b5218540a78257027a05c490980090fde12f2054c47b000d022e12284b309ca04a42f7403b848a10bc3944031850e091401881a50df100c612286ad050e0b1423c80d48013050413a400781161a5404580070eba0054878839b0012028401d803123be200405481fe806300c4003875d01160054878834100120dd432d82e30cb20e6c2db80a107d20914210806d22aa127c0ff86ef0bda0b140e285fb011f05bc7d04031800e1d74045801521e20d0400483750cb60b8c32c85b701420fa4122808f00da455424f8030811f022c00a80070eba19642db800901420fa401d807922fe477c1fa80308117001c3ae808b011e11440f1408f8012091400a81e30d8a0234219800502e9022e00482450052056a003c00901de001c0818009105e001e07c8009011e02840778015000e172432d8253011617a406b40f98d2a023e00480ef002a078c1958077000a0fa407c843305fa04f473e808e81f3005410783a904fa02fc0c840ef802a10bc1bd809d0ef1035e0a580a98df60712048c2c5002a17bc0e085108063005417880a90d4d002675f8015036e07840188659001204f432d9057012204ec06b813905e205c47a382cf08e208bc28940d7873243cc4f84091802a38b47158ebf027a0a1c122809103d61b4c07c81a304790246162801501163e4c17880ef09e9022e122805922aa0b94117808a80130b141498031036e3afc00a842f012200247f68569225e174414c85b305de1a42004c2c50526005430080090532031c2c1869081230b14149801501220884300869103ea40d4063858281230b141498015085e0a640fa869120720e6c2b480d6806307840db81bd0d2a080475f842f006201dc0fb9215012107de75f82c50bea07ec7868fd080630b141228299006106f621785d51d7e005409e81b7085e08640fb865b20620b2c0de836d254e0ef210ccebf002a04f40fb902c83c306dc75f8015085e0dc436885d513e207842be865b0cb24a9c0268091027a40b4179813883c310bc2ea86d11d7e07847f681f52071078600a905282eb1bbc0aa8f92811f023c0ba41b79d7e005412b813d085e1b442ea902d03ee414a06bc485225e1cd406b40eb858a0a4c075839b02ad05d60ef81f70431028e051836302ea0aac920863d0faa0c043c781e1036e43e413e867d0e5e1a420fecdb1258646ea0e4c009030200847fc41898302008417b41118a12033467a8189022201e20a2c145050d06561ba824d04d640841a64187819a061a0a6cf4b030a3d22087c10f0042075c83a410fa0ba060482f4103829a047207ec1a915fe12a42f240f98a4a073435140e5a09a12347c940a986ce0d5201fc03f048a147c28281031e7243b404c80930152039201fc245007e0c2407e810f0fe61f7c00c80f8823706e40e040b39be2091201fc2450a0a02cc01f8eed21da033405f86891f0902ce1228337033e1e8408d819f01660cdc3d081c90c4e050c04c80228237031c05f86891e7103661c181cd0a0d00ae0158021031a42ba048c1fb04023f3a016c015018e033420c802d0b1610848bf824b01b2090c04885a904ae14f434a868d241e2002048c47b0122095a06cc02d08424522048c42100021a54400402d802a065402c826100ee11640a5802d0b2e3a7c8be800101220362016c19504c201dc0a5802d02de427a016c077029611640398059019a005401680d982de414a016c2c5005a005404881fd02d63d1406c91550b6e046c8e54261883208220cac41904c208242cb805b00ee116474f917d0296000400a8091032909861048077029609840b28fba84c300540b28f8f03fa3e62124c3f90a7600541338eba81230b1412b84330122092212bc4cd05890826104828d034e42ba129c3371ef9090e830818520d90906838818520c907ce837818520c5077e82581852099038e78981851e290346297849a81971a7c00d40c586d208d200dccad19fa032c1c58d270a0a227c00d885f0d32038c1298d29185213ec3878323062a052c2128c748037031422c8d270a0a227c00a84c70d321754071825300364182065c6931a55031606880c50bae147c26c80330196270a071c29b16ed031606280d19be22c040d48077029503166938505113e005426380c519fa0bec113905d0d320a6c2ea8241216d03165c08d070536170c17d90770d32175200eceed066e14140c4851f0fbe077c121401b844e347200ac015003a006c12b80c5019706a458040c5803a038c00a8cac80830a8c0d481af13ed005600d815d04ae038c00a80410a0a05a2029c073230d01160f98d030b862df2020c0150a3603442984037a266175200ec01b003a06a40208037002a141400d80c50196034479c825101fe0bfc08a81d2806f00dc254801a8083006c00e81a9003a006c0718304806f038c655401d803a) (ReplayFast.packedGroup 6 0x6600c800281e703cc00141058f06000a067c0cf0005040e128800281fb1ce400140f9898e000a07ac7990005012e025800281e30bd400140ef9e7e000a076c9d5000503ae8e9800281cf3bb400140db9f96000a06cc9990005035e79c800281ab452400140c5a3aa000a058c19f000502a68d58002814f175c00140a38a36000a050c5010005027628e80028137147c00140978d2e000a048c459000502362988002811714bc00140898a5a000a042c5050005019e00180cd00e201dc0638015201e452401d8067048641bc76a905b08761a4c32c81c7050211ec1d080a704c9019e00180770076005434f80cd00e2031c1da80670e2648c4125821f16a1019e00180770076452400a869f00e2403c03380850dba087c5a7822704023fd2042c00300ee00ec8a480150d3e01c4807806b00ea2064125826b012e16a434986b7015e06542c6813f216240fc86c82f30f8d019e00a8cbb05320a4c5a98bb504d602ba032c003006201dc00a85d7009e019401081d720d243141da869f0cb60b4c2368caa80cb000c00a804f2156416c1da869f00bb09546584031800601dc02e80310bae423c027806180424212018c015209a033476e8031210a1d2c136909104063f9a018c003002a41340eb90912292425401d8031212501760018077002a06340d3818500ba031c06680612112077c76d8f1d2292014403e908d04b202b43648767102600ec84540618006069c02786570e9609b467a82731e3e092c5058ee102e23e1495e8fa303261234557405d800601dc2eb804f210d00ee01781ba806310ec2fa8d00805f011c2994029802a10640af90610be2418a00bc0030a0211f2009c3d70005003e5e48002801b2b842df8ae880131a4c001400780ba25aa002c69f0007004c001800d06de00141cd8001006205e404e80071b6100160ab842f02c20034002801300120b14078802f050e21b4311800f06ca005c11a862d01da181a00bc0090c7203b4314400f800606d2003c20d02b10016009800902ba091400386950436001431180fd0791001e34a82450012057400281550dde000c0098007058a0054033800f041e0ea47d18f930c060b1c7d0400f800a00240ae800300ce09140aa86ef002a10cc7c940038012057412280150076003c219801700061b1401480050dde3e4a001c01700060be40328450802f003c0f140038026005c04e8003028d00a6007800902ba09140f1800502a9005e014800f801e005403085b70076435c00b8009000601640a380e680c3004c04e8287002a16dc01d800921ae068c00bc009058a091400a868b065215aa007c695007617b437d81c50011000e009821106ea005404a824d02fe007c00b803b00120574122842f0a66000c21981e30d821b140a88005229a03942f34003802a004c1ba83bd0012057400b801f048a004c1ba800f0162000c0bf82110da6054401d8015012a10bc126863f0e06018400382c5073e1bec063817b01d6058c7cd4061802600542178426807708540308013802600c6143802f8012068c078402985420022009c00d002a004c1cd857c801b003408e4013801a04740048245028a055c00a837113e206b4162869501e2004c31c85e10729004e0788015085e0b140d6869506e227c4009862f018a18b2009c015085e1b442ea82c5035a0a3c34a837113e200240ae824504c604847cc91db0026217c017831280270b14147820b0012057421781fd011208b43a283610a1900361228199035200261f58007058a0054009842f0052175408f86d10012003412b86a120a600c43738885099e021c08b403186ee04140c3402980520022009c009002a10bc009833309920dec04e85eb0e2e382c2a285ae8027003400382c5002a10bc36885d504ae021483d400d8012052c1b890e7002a1a5421780a10baa1b4400385ed0df6428c83f820721c90026004800d02060a1c162842f000204ac34a80a10462004c1c68507071208e41c14013885e0584050869500020b14122801305aa3fdc259401389fe00544f8835701421a5400082c500261a442e084c480270b141e581ac801b002414382c5048a10bc27686a503d213fc195839900021a141e585c90d45002600483eb050e0914217800d00261a54050839b2036439c19d808d007600c41e2838d01ea143201dc007058a0054272864f0cee07640e04031858a005401881b9007603641c18299027900ee1628245002a10bc3ea85150f1e1e5487c86db0e5e12cc045852b0146145a018c0310075023600380150122076433b4031858a498c018403b81b2141c1618606806307c42954013801a00ec009806100620472009c00d03c60ea401d8287058a091400a81410dce143c31a85cd00260aac046811b01a90236122855f071e0b1400a820f03f21df437b8546801b0a1c122800d014210cc0cc8d89011a069438a400d885e1b44006408d800e0b1400a902b010b01dc05b400d800e0054217808503da45d429d8485001a076c08b4085800e0b1400a808c8013001c1628015000a078c1f580a1001202141fe808d880a01dc36780b7208e41ec0fd909e810b002400281e30142001c00a842f20360f5433b8117090a3a7a004c00503c6028421786d0800f001c00480a900020462004c009011a036c32c809b000e091421786a1000a487c06b825701de))) (q (q (ReplayFast.packedGroup 6 0x14cc1fc405f808e14cc1fc805f007600aa02fc03d202901760c581a90101014609885f90bea4332021c5df143d00ce0eb85f9218100c600485ec805700c40c0802a806300c40c68021215900c685a8185218900ae0d381d72155005e05180a10259000e0518002801701ac03b800309b2133c05183f7001a002c06c80ed010e005c01580f9020e046a015c01503ca017c0e4401780ee01ac00180a307ee00340058071201e017400a8005002e032c06c84d900a206c41da8cb30baa00cc0d9802a802f110c899400b800602740058061002e001409f401780c2003403b8017017e01ac00180a307ee00c400585d9002a019417585d9008632c2032c0150016176400b80bf0502019403881dd07aa14ec05783a11d3d0196030800d00ee005c05f806b0006028c1fb80310342002c2ec809d099e136400a80c303ca017412c8147068a047c9498065234a019c66140658ab606c45f440618062003403580770006028c1fb84cf002a050406181e5076a0172018c74b002a01dc00b80bf001a01ac00180a307ee0144018807b00bf080402ec05d031a018202ed087030a423a018c003002e02fc0058031002a00142ec809d09be1adc140813e8063000c0518017001a01ac03b83f7013601c4018405180a20634010905a80a341a40c2905c8063011c32d803b006200aa005c017001a000c051809b0016001403b80d500d60fdc03880470cb6403c01d802b006201748648185217100c60a0825f012a0dd4239400b801a01ac03b800301460fdc04e801500ca1dfc00591c700623aec2024031802a005c05f800301e201ac00591c703960034002807701460fdc04d84d900e20254107867b0062079402883b5053a062468082250509014602e8827040e069c0eb90848017000c04e877f01e2003400280a309ba01dc038801500a2115c0a081dd00150146001809d0efe0034023800500d601dc05183f7013601c475d801507c203ec005c05d0015005e0288015001a034c00b80b500d601dc00180a307ee027426784d901e2017c03280050f62050409f406580ca06040d390c880cb433c0c690dc80bf0144006865b0e9603d2028c015001a034c00b80b5010601ac03b800301460fdc04d809d009e03c4002804700a200ec015805f027e32c465981f30b7e054a02fc0a3013600540a0823f04bd01460f28051076a0a741428d01044e06c42ad908c80a304fc658805d016e4372021c17b016e002c034820105bd00c6085811c802f01ac03b800309b204e400b809b002a003406980bd0762028c1fb84df09ba00c400083a10d760adc099821d04f209c40b980470cb203740f2811f02f608dc0a3403180d601dc00184d90272005c04d8015001a034c05e83b101460fdc04e84dd0062469402380431c761b7c13b827b0eb605ec0f283b500ba02dc2ce4043814a1754015828304be044a018c00301460504002804700ee000c02e800d00d6028c1fb809d00e2005465980510062010c0054051802a035401d847b246200ac30781668063197416e81dd0015005e00280030146026c04e84d900ee01c40358cb103de042408e8a83258a06c4690400d8112000e03b806b002a003400b80c722e2478c00184048053075c01440279e32075c7894017801a01dc00a80a7009e00c40698aed00ca009c08f8017021d009e03b8050802f340403280750cba002403b800d019e00c48f1801501a6023401384d7014e013c01a800500e201ac115877305b215e475d871d02e6017c03e83fb005e084c1da8207002e0bda03ec37500ee01c403587bb056602e416d407580ee3c24006405f856a065c02f406587d20032018c01500ee029c027800d00e201ac1f491e307f200c429d80951d7608aa028c02f07f100c61fb809f01e5005e65d82271a01003603b8015006200340c681a7030a005c053804f216a417400280d5076a42e402780cf007619640158cab093217d41484017806201dc00680c7019a005c0278051076a00140328067836232aa032c005006201dc00680c7019a005c0278051076a32c4002803100ee003403880c7019a005c0278051076a06140d3806b195a07ec14c87bb16a209bc07b813b207501460c2801503ca3b4c071800501aa00ec32c865b00fa01440f980470012418483382410b0a16ac245860d0ac20fc438f87210dca477444888f3116a23ac47180ab015a0ecc11a4017819a01c403b800d19ea005c002881d028232b42458a5719623284004804700fe32d4659872515c5005e095845f02e20472006c06b00e201dc018801500ca033403a8067027a00340178657040e07ec0a3903d0aea1562006c03100ca019c09e80cd00ee031c0a2819d0412005c006814707aa3aec29d853d0af204dc10390ad1dca4344111846d0e4d00361da8077002a011c06c858704d632cc06d800d0326081c7da8171215a3b947b181830355005e0668067027a051403b8071002a053c125810d0e3a005c96084610a8504360508077021a4a4c38d84e10a85053e0a383d504523aea0a3c201040e0af20a2c07704da080488c413d80ee00540f2906b04da081409e40038492000a068c0d1000504ee11d8002803b007400141398516000a00dc01b0005032e065800280af015c001412ba57a000a094c3cf00050476160800282370b5c0014119837e000a011c0230005) (ReplayFast.packedGroup 6 0x52c006806d22ea3abc01880090036075487484911f7a248c0194027804e3a7c2cd80050016052c004815502fa006a013c001004e0034005814b00120054001811f04660214036888101b2021c0168116804f000400e800b0296005419a80090016052c00d800d00da00540138923005608cc0428881185a0c947d190a1024a04ba015c02b02c60b22013c00b02960024012823302de0b22012c08500c1008658281a91961002601f8247001a03f4005814b000a00240138025006a00dc010813f0526003400580150071008601b803f0012003401380350016052c012824701fa005414a8021007305940298f9a804306bc0104037807e009c01a800b029600941238039035e0024002800b0296005409f8293006d00e601f8009004e00d4005814b000a00941238015004200dc14a8a56806f05ac7a740358016052c002806a804b091c01240278012009a00ec01d000600d40478f53002f0034039800b0006005c07e80b3230d005e006807300da002c00191bf0146041419e8016806b002c0a54031813a27ba017c39103460082015c02b1f2e17dc7cd402b8bf6180c7de402180862a0a00cc00b0296006445580050006011c32c8021010a041405980eb00ba032c014c04d02de05942458fa5092a424a010c0030cb6002c0a58021000a00a40b2802b1f4a107c03980f502d6461c7ab402b810206bc0934029801605da013c2470bd9005e00b8012803300242f682470016036400c402580c62f7a011c0251912048458b4019829600460028168801b000c006804f014202a4005814b0022074c0658005003100863a5800c8033074c020401788be4a92008c00d009e000c062400d801a0064005814b000600447ad816d002d0046006801900220614005814b02d6000c1f48f6080230064006800b0296000c0b5801080330034005800300720064338802a8033000c1f4801d090e3eb40c28fb2801b00840c68019001a0fa400e84871f55007600581650295003600c80390302008400580030056052c0068165010a02848c38fae8033002c0a5816f0042005e005814b02d63d42008cf5b03ae3da2006c003011a028c911400380220284048800d24463c2400180a308be47843e091de801b00343a5800b0296005432b8091002e00640b7801d0046069c84f402380a241b200ec019001a195c3a58017002a0074028915320d50076006874b0016052c00c809102de069c8508091002e00343a58015034e002c0a5816f0bea414200cc02f001b005c0488015001a002c0a5801d0032082200ec0910046035400e402380160044048805b0cb601e401c8482803b0044011801d0016052c04480c7002a0a0400480050cb6120c02f824e8047022422f881101ed0076005814b011202440638011048e130c06d801d07461964025816f02d621747ac81d30ab50046048802301aa0044048803b0045004601183e9012200441ee8017004e002c0a58029006217d40b79092806305bc84a402982de00a42fa8185211500a60c2908c804f024400883dd002a002c0bb81de8047024401891e300ca00a400883dd019a0054011907b1db2417c01b902b0876165406392230006009c83e81d1029609741b98bcc804700c403280290122005c06684190112022c01a80372446151409a80030296008c38380330bea05ac7b6403382d63dba018c065012200441ee8017002a0824005814b0033006400e8005005b011c0334029812200441ee800d005200b400b85ff0122005420c81ce8053005c0488015005217c42ff81d720c500a600b8091041200cc014401180121dfc29d8017019a024400a800d006e013c00c856f1032011c018800b0022052c01181010e0e282c90980e91eca06147ae4031808a005a00cc20903ca17d42ff8051030a42fa00bc017003100be048803d07c200243bf401d848e130c2f640198122006400e802f048e035402b402f8062006200ec4190033006400bc0050016052c00b8cb1035e0244066803d009e007454140178016052c048826d000a033400a823301b2005c0808b5903522aca00ec0d701fe007200cc02f006e006400280cd0016052c063805900af002c0a58005019a01a400b8232806f02441fc402f806e02448f1802f0a76006402b922d00d30244005814b000a0334037820880af002c0a58005019a32c406381af0162039c5414037800a0334048801500ae002c0a580c706e60594060803700b302c465880e700d100de02c814b000a02441198111006d015e063805680df08cc899806680af00541408bde803301bc2c8858f000a024400a80c70e960a04005814b17be0044140816b06e605940608019090e015c0a6830f197501be04885a9002a033440c856f012200ec06680150016052c0808b7a80d732c4034c1af1505019e02e80d9059a08cc2df835c80cb0244006404380862a1a00dc01b00810186222818f0ba9017e49186cd00720e8c0a18346803f007c0498022806f2bfc0d48cba802f036401b400d8b7601bc02f806500ce011c2ea80d9019a003406380590032005c3838061017609bc0a4803b124a1972030c05f018e019400685bb002a01bc0338019019a011c045806101121754068811901be16c417685cf016218fa033c089003e038480580d080cb011c02f80890baa0364002800d018e052c0cd816880c3)) (q (ReplayFast.packedGroup 4 0x2743bf801301320214075800700120f9400c84228013003403680030022041406780130126021407580cb000200240e18445238a019c01440138002000c0068011010a03ac003801501a6035c0398105013a03c400c877f0fce0f942114011800a008a000c0050016052c004800102d2003e06c83308003002c0a5800d0002000c081841f001205a4042810501d6027432d865901ea007c08a82bb0b4a16e419d821704b6003a000c0470022002c0a58009000a0004006806d229a151429d921f000600542e7811f0466021406c88810ced0046005814b0006028c082800900210006006800b0006000406280cf0846052c09480130e92005c80980c880030014005814b00020074006806d0012000c00a801b0046021406c8881010e108c01280d7124600840b780e48043180c0104025808e000c00a80bf236e01ec08f8b7b039a30b2011c009001605a2000c01d002a009483590cf0bf60004006806d0012002c0a58233010a03644408087185a400c02481cd03522d62000c01d004a433c00a906b0bf6002400581ff012e008c0008123005e3ed449180ee804705540118fb4804b001400480271246002c0a58009000600540b48025023e0082013c00b003a009c0a580090036003400a848d1f2e3ef47c68055025d009e01380050016) (ReplayFast.packedGroup 0 0x2c0a58001001e0042000c0050002000c008800d020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29182 : (runProg 6 (evenMask 217) (s29182,get4 s29182 0) p29182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h68 h72 h80 h84 h92 h102 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s29182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4219 u102 102),Z7531,(R u1 Z3 1)⟩,⟨(R u20 Z1000 20),Z5088,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1819,Z5591,Z1819,Z1819⟩,⟨Z2856,Z6392,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z227 65),Z4494,Z7679,(R u65 Z227 65)⟩,⟨Z1197,(R (R Z5167 u39 39) u103 103),Z1197,Z1197⟩,⟨(R Z2185 u108 108),Z5688,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3211,Z6560,Z3211,Z3211⟩⟩,⟨⟨Z495,(R Z4678 u120 120),Z495,Z495⟩,⟨Z1386,(R (R Z5286 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u109 Z2356 109),(R (R (R (R Z5792 u39 39) u102 102) u103 103) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3594,Z7085,Z3594,Z3594⟩⟩,⟨⟨Z671,Z4984,Z671,Z671⟩,⟨Z1552,Z5488,Z1552,Z1552⟩,⟨(R u49 Z2578 49),Z6090,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3875,Z7314,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4251,Z7562,(R u65 Z29 65)⟩,⟨Z1108,Z5108,Z1108,Z1108⟩,⟨(R u68 Z1863 68),(R Z5620 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2972 u60 60),Z6432,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4538 u120 120),(R Z7719 u92 92),(R Z298 u102 102)⟩,⟨(R u72 Z1230 72),Z5192,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2240 u108 108),(R (R (R Z5717 u39 39) u102 102) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6656,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z518,Z4909,Z518,Z518⟩,⟨(R u20 Z1424 20),(R Z5308 u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2420 109),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3645,Z7128,Z3645,Z3645⟩⟩,⟨⟨Z776,Z5006,Z776,Z776⟩,⟨(R u93 Z1590 93),Z5522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u20 Z2647 20),Z6156,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z4062,(R Z7345 u92 92),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4347,Z7606,(R u65 Z67 65)⟩,⟨Z1137,Z5127,Z1137,Z1137⟩,⟨Z1947,(R Z5643 u120 120),Z1947,Z1947⟩,⟨(R u124 Z3028 124),Z6474,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4598 u102 102),Z7759,(R u72 Z382 72)⟩,⟨Z1309,Z5229,Z1309,Z1309⟩,⟨(R (R u44 Z2268 44) u60 60),Z5738,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3382,(R Z6921 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z548,(R Z4928 u102 102),Z548,Z548⟩,⟨(R u93 Z1489 93),Z5443,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z5846,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3733,Z7215,Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5029 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5543 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2749,Z6224,Z2749,Z2749⟩,⟨(R Z4107 u120 120),Z7390,(R Z4107 u120 120),(R Z4107 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4402,Z7647,(R u65 Z126 65)⟩,⟨Z1170,Z5146,Z1170,Z1170⟩,⟨(R u109 Z2116 109),(R Z5668 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6514 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4632 u39 39) u103 103),Z7809,(R u65 Z447 65)⟩,⟨(R Z1355 u92 92),(R Z5259 u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2322 109),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R Z6986 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u44 Z569 44),(R Z4962 u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1505 29),Z5468,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),Z6052,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3818,Z7257,Z3818,Z3818⟩⟩,⟨⟨Z936,Z5050,Z936,Z936⟩,⟨(R Z1761 u102 102),(R (R Z5564 u39 39) u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2810 u39 39),Z6354,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z4170,Z7508,Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4224 u39 39) u103 103),Z7536,(R u1 Z12 1)⟩,⟨Z1042,(R Z5093 u102 102),Z1042,Z1042⟩,⟨Z1824,Z5598,Z1824,Z1824⟩,⟨(R Z2864 u64 64),Z6404,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z247,Z4515,(R Z7691 u92 92),Z247⟩,⟨Z1201,Z5173,Z1201,Z1201⟩,⟨Z2189,(R Z5694 u120 120),Z2189,Z2189⟩,⟨Z3237,Z6582,Z3237,Z3237⟩⟩,⟨⟨Z499,(R Z4694 u120 120),Z499,Z499⟩,⟨(R Z1407 u92 92),(R (R Z5291 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2362 109),(R Z5797 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3614,Z7090,Z3614,Z3614⟩⟩,⟨⟨(R Z719 u80 80),Z4990,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),Z6118,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3879,Z7320,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,Z7570,(R u65 Z34 65)⟩,⟨Z1117,Z5113,Z1117,Z1117⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5626 u39 39) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u124 Z2984 124),Z6444,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4560 u39 39) u103 103),(R Z7728 u92 92),(R Z321 u8 8)⟩,⟨Z1254,(R Z5213 u102 102),Z1254,Z1254⟩,⟨(R u44 Z2246 44),(R Z5724 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3325,Z6668,Z3325,Z3325⟩⟩,⟨⟨Z531,(R (R Z4913 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 Z1469 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z5826 u39 39) u103 103),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3671,Z7146,Z3671,Z3671⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5013 u39 39) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1594 93),Z5527,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6186,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z4078,(R Z7351 u92 92),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4356 u120 120),Z7625,(R u65 Z71 65)⟩,⟨Z1143,Z5131,Z1143,Z1143⟩,⟨Z2041,Z5653,Z2041,Z2041⟩,⟨(R u124 Z3033 124),Z6482,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4614 u102 102),Z7772,(R u72 Z389 72)⟩,⟨Z1321,(R Z5238 u102 102),Z1321,Z1321⟩,⟨(R u45 Z2305 45),(R Z5743 u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3388,Z6950,Z3388,Z3388⟩⟩,⟨⟨Z555,Z4932,Z555,Z555⟩,⟨(R u93 Z1493 93),Z5448,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R Z5853 u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3756,Z7228,Z3756,Z3756⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5034 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5549,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2757,(R Z6250 u92 92),Z2757,Z2757⟩,⟨Z4122,Z7492,Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4422,Z7652,(R u65 Z130 65)⟩,⟨Z1175,Z5152,Z1175,Z1175⟩,⟨Z2133,(R Z5674 u102 102),Z2133,Z2133⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6524 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z471,(R (R (R Z4636 u39 39) u103 103) u120 120),Z7838,Z471⟩,⟨(R Z1359 u92 92),(R Z5264 u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2326 109),Z5769,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3527,Z7010,Z3527,Z3527⟩⟩,⟨⟨(R u16 Z577 16),Z4968,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1509 29),(R (R (R Z5473 u39 39) u102 102) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z6062,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3826,Z7266,Z3826,Z3826⟩⟩,⟨⟨Z980,Z5058,Z980,Z980⟩,⟨(R Z1786 u39 39),(R Z5568 u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2835 u120 120),Z6362,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z4182,(R Z7514 u92 92),Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,Z7542,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z5100,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1832 44),Z5603,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2928 113),Z6412,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4521 u39 39) u103 103),(R Z7699 u92 92),(R Z270 u8 8)⟩,⟨(R u20 Z1206 20),(R Z5179 u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2209,Z5701,Z2209,Z2209⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6606,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z503,Z4706,Z503,Z503⟩,⟨(R Z1411 u92 92),Z5296,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2385 45),(R (R Z5803 u102 102) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3620,Z7099,Z3620,Z3620⟩⟩,⟨⟨Z724,Z4996,Z724,Z724⟩,⟨(R u29 Z1566 29),(R Z5499 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2605 113),(R Z6128 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3883,Z7328,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,Z7575,(R u1 Z42 1)⟩,⟨Z1121,(R Z5118 u102 102),Z1121,Z1121⟩,⟨Z1931,(R (R Z5631 u39 39) u103 103),Z1931,Z1931⟩,⟨(R u124 Z2988 124),Z6456,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4576 u120 120),Z7737,(R Z326 u39 39)⟩,⟨(R u93 Z1281 93),Z5217,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2253 44),(R (R (R Z5728 u39 39) u103 103) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3337,Z6680,Z3337,Z3337⟩⟩,⟨⟨Z539,(R Z4917 u120 120),Z539,Z539⟩,⟨(R u29 Z1474 29),Z5433,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5831 u39 39) u103 103),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3689,Z7202,Z3689,Z3689⟩⟩,⟨⟨(R u16 Z790 16),Z5020,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1612 16),(R Z5533 u102 102),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2713 113),Z6198,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R Z4088 u102 102),Z7358,(R Z4088 u102 102),(R Z4088 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4367,(R Z7637 u92 92),(R u1 Z101 1)⟩,⟨Z1147,Z5137,Z1147,Z1147⟩,⟨(R (R Z2052 u8 8) u39 39),Z5657,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3044,(R Z6494 u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),(R (R Z4622 u39 39) u103 103),Z7784,(R u72 (R u68 Z398 68) 72)⟩,⟨Z1328,Z5245,Z1328,Z1328⟩,⟨(R u109 Z2314 109),(R (R (R Z5753 u39 39) u102 102) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R Z6971 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z559,Z4952,Z559,Z559⟩,⟨(R u93 Z1497 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),(R Z5864 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3793,(R Z7238 u92 92),Z3793,Z3793⟩⟩,⟨⟨Z908,Z5040,Z908,Z908⟩,⟨Z1723,(R Z5554 u102 102),Z1723,Z1723⟩,⟨(R Z2782 u120 120),Z6264,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z4136,Z7497,Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),(R Z4454 u120 120),Z7657,(R u72 (R u68 Z178 68) 72)⟩,⟨Z1186,(R (R (R Z5157 u39 39) u102 102) u103 103),Z1186,Z1186⟩,⟨(R u44 Z2152 44),(R Z5679 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3180 u64 64),Z6538,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z482,(R (R Z4644 u39 39) u103 103),Z482,Z482⟩,⟨Z1368,(R (R (R Z5277 u39 39) u102 102) u103 103),Z1368,Z1368⟩,⟨(R u45 Z2331 45),Z5781,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3536,Z7054,Z3536,Z3536⟩⟩,⟨⟨(R u68 Z593 68),Z4972,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1529 93),(R (R Z5477 u102 102) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2553 113),Z6070,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3843,Z7284,Z3843,Z3843⟩⟩,⟨⟨(R Z986 u84 84),Z5063,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1791 u39 39),Z5576,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2841,Z6370,Z2841,Z2841⟩,⟨Z4199,(R Z7519 u92 92),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4240 u120 120),Z7553,(R u65 Z25 65)⟩,⟨Z1091,Z5104,Z1091,Z1091⟩,⟨(R u68 Z1851 68),(R Z5613 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2963,Z6420,Z2963,Z2963⟩⟩,⟨⟨(R u72 Z284 72),Z4527,(R Z7706 u92 92),(R u72 Z284 72)⟩,⟨(R u20 Z1214 20),Z5185,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2236 u108 108),(R Z5708 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6616,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z508,Z4730,Z508,Z508⟩,⟨Z1416,Z5301,Z1416,Z1416⟩,⟨(R u45 Z2398 45),(R Z5809 u102 102),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3637,Z7112,Z3637,Z3637⟩⟩,⟨⟨(R Z771 u80 80),Z5002,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),Z6146,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4050,Z7338,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4339 u39 39) u103 103),(R Z7583 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1132,Z5122,Z1132,Z1132⟩,⟨Z1940,Z5636,Z1940,Z1940⟩,⟨Z2997,Z6464,Z2997,Z2997⟩⟩,⟨⟨(R u72 Z332 72),(R (R (R Z4591 u39 39) u102 102) u103 103),Z7744,(R u72 Z332 72)⟩,⟨(R u93 Z1293 93),Z5223,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5733,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨Z544,Z4923,Z544,Z544⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R Z5839 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3725,Z7207,Z3725,Z3725⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5024 u102 102),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u128 Z1641 128),Z5537,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2731,Z6212,Z2731,Z2731⟩,⟨Z4098,Z7373,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4382,(R Z7641 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,Z5141,Z1158,Z1158⟩,⟨(R u72 Z2074 72),(R (R Z5664 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6502 u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4627 u39 39) u103 103),Z7792,(R u65 Z434 65)⟩,⟨Z1342,(R Z5254 u120 120),Z1342,Z1342⟩,⟨(R u109 Z2318 109),(R Z5759 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,Z6976,Z3462,Z3462⟩⟩,⟨⟨Z563,(R Z4957 u102 102),Z563,Z563⟩,⟨(R u29 Z1501 29),(R Z5460 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z6036,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3801,(R Z7244 u92 92),Z3801,Z3801⟩⟩,⟨⟨(R Z931 u84 84),Z5045,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,(R (R Z5559 u39 39) u103 103),Z1736,Z1736⟩,⟨Z2787,Z6280,Z2787,Z2787⟩,⟨(R (R Z4158 u39 39) u103 103),Z7503,(R (R Z4158 u39 39) u103 103),(R (R Z4158 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4467,Z7663,(R (R u68 Z191 68) u84 84)⟩,⟨Z1193,(R Z5163 u102 102),Z1193,Z1193⟩,⟨Z2179,(R (R (R Z5683 u39 39) u103 103) u120 120),Z2179,Z2179⟩,⟨(R u128 Z3195 128),Z6550,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z488,(R (R Z4648 u39 39) u103 103),Z488,Z488⟩,⟨Z1375,(R (R Z5281 u102 102) u120 120),Z1375,Z1375⟩,⟨(R u45 Z2335 45),Z5788,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3572,Z7064,Z3572,Z3572⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4977,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),Z6082,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3866,(R Z7309 u92 92),Z3866,Z3866⟩⟩,⟨⟨(R u20 Z993 20),Z5068,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1814 u103 103),Z5586,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2847,Z6381,Z2847,Z2847⟩,⟨Z4206,Z7525,Z4206,Z4206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4220 u102 102),Z7533,(R u1 Z5 1)⟩,⟨(R u20 Z1002 20),Z5090,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1820 44),Z5592,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2859,Z6396,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),(R Z4498 u120 120),Z7680,(R u65 Z232 65)⟩,⟨Z1198,(R (R (R Z5168 u39 39) u103 103) u120 120),Z1198,Z1198⟩,⟨(R Z2186 u108 108),(R Z5689 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3233 u64 64),Z6572,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z496,(R Z4679 u120 120),Z496,Z496⟩,⟨Z1400,(R (R Z5287 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2358 109),(R (R (R Z5794 u39 39) u102 102) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3595,Z7086,Z3595,Z3595⟩⟩,⟨⟨(R u16 Z682 16),Z4985,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R u49 Z2579 49),Z6092,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3876,Z7316,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4314,(R Z7567 u92 92),(R u65 Z30 65)⟩,⟨Z1111,Z5109,Z1111,Z1111⟩,⟨(R Z1865 u108 108),(R (R Z5621 u102 102) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2975 124),Z6434,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z300,Z4546,(R Z7723 u92 92),Z300⟩,⟨(R u72 Z1235 72),Z5208,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2241,(R Z5718 u102 102),Z2241,Z2241⟩,⟨Z3317,Z6658,Z3317,Z3317⟩⟩,⟨⟨Z519,Z4910,Z519,Z519⟩,⟨Z1425,Z5312,Z1425,Z1425⟩,⟨(R u109 Z2421 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3647,Z7131,Z3647,Z3647⟩⟩,⟨⟨(R u16 Z778 16),Z5007,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1591 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2649 u60 60),Z6164,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z4063,(R Z7347 u92 92),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,Z7607,(R u65 Z68 65)⟩,⟨Z1139,Z5128,Z1139,Z1139⟩,⟨Z1948,Z5645,Z1948,Z1948⟩,⟨(R u124 Z3029 124),Z6475,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4599 u102 102),Z7761,(R u72 Z383 72)⟩,⟨Z1311,Z5230,Z1311,Z1311⟩,⟨(R u45 Z2297 45),(R Z5739 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3384,Z6946,Z3384,Z3384⟩⟩,⟨⟨Z550,(R (R Z4929 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1490 93),Z5444,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R Z5848 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3735,(R Z7216 u92 92),Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5030 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5544,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z6240,Z2750,Z2750⟩,⟨Z4114,Z7489,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4406 u120 120),Z7648,(R u65 Z127 65)⟩,⟨Z1171,Z5147,Z1171,Z1171⟩,⟨(R u109 Z2121 109),Z5670,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6516 u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z455,(R (R (R Z4633 u39 39) u103 103) u120 120),Z7810,Z455⟩,⟨(R Z1356 u92 92),(R (R Z5260 u39 39) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3503,(R Z6987 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u16 Z571 16),Z4964,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1506 29),(R Z5469 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),Z6054,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3821,Z7259,Z3821,Z3821⟩⟩,⟨⟨(R u20 Z941 20),(R Z5052 u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1762,(R (R Z5565 u39 39) u103 103),Z1762,Z1762⟩,⟨Z2828,Z6356,Z2828,Z2828⟩,⟨Z4172,Z7510,Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4227,Z7537,(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1826 44),(R (R Z5600 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2866 u64 64),(R Z6406 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z267,Z4516,(R Z7692 u92 92),Z267⟩,⟨(R u20 Z1202 20),(R Z5174 u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u44 Z2197 44),Z5697,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u128 Z3244 128),Z6584,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z500,(R Z4696 u120 120),Z500,Z500⟩,⟨(R Z1408 u92 92),Z5292,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2365 109),(R (R Z5798 u102 102) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3615,Z7091,Z3615,Z3615⟩⟩,⟨⟨(R Z720 u80 80),Z4992,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5495 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),Z6120,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3880,(R Z7321 u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z35,Z4322,Z7572,Z35⟩,⟨Z1118,Z5114,Z1118,Z1118⟩,⟨Z1927,(R (R Z5627 u39 39) u103 103),Z1927,Z1927⟩,⟨(R u124 Z2985 124),(R Z6450 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4568,Z7733,(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2247 44),(R (R Z5725 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3327,Z6673,Z3327,Z3327⟩⟩,⟨⟨Z534,Z4914,Z534,Z534⟩,⟨(R u29 Z1470 29),Z5425,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z5827 u39 39) u103 103),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3672,Z7148,Z3672,Z3672⟩⟩,⟨⟨(R u16 Z784 16),Z5015,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1595 93),(R Z5528 u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2682 49),Z6188,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4079,Z7353,Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z88,Z4362,(R Z7633 u92 92),Z88⟩,⟨Z1144,Z5132,Z1144,Z1144⟩,⟨Z2042,(R Z5654 u102 102),Z2042,Z2042⟩,⟨(R u124 Z3034 124),Z6484,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),(R Z4616 u102 102),Z7773,(R u72 (R u68 Z391 68) 72)⟩,⟨Z1322,(R (R Z5239 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u45 Z2309 45),Z5745,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3413,Z6951,Z3413,Z3413⟩⟩,⟨⟨Z556,(R Z4933 u120 120),Z556,Z556⟩,⟨(R u93 Z1494 93),Z5449,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3763,Z7229,Z3763,Z3763⟩⟩,⟨⟨Z883,(R (R Z5035 u39 39) u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5551 u39 39) u102 102) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2769,(R Z6252 u92 92),Z2769,Z2769⟩,⟨Z4124,Z7493,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R (R Z4438 u39 39) u103 103),Z7654,(R u72 (R u68 Z172 68) 72)⟩,⟨Z1179,(R Z5153 u120 120),Z1179,Z1179⟩,⟨Z2136,(R Z5675 u102 102),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6528 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z472,(R (R Z4641 u39 39) u103 103),Z7844,Z472⟩,⟨Z1360,(R (R Z5269 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2328 109),(R Z5770 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3528,Z7011,Z3528,Z3528⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4969,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1510 29),(R Z5474 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2550 113),Z6064,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3827,Z7268,Z3827,Z3827⟩⟩,⟨⟨(R Z983 u84 84),Z5059,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1787 u39 39),Z5570,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6364,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z4194,(R Z7516 u92 92),Z4194,Z4194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4236,Z7543,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z5101,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1835 44),(R (R Z5609 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2933 113),Z6414,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4522 u39 39) u103 103),(R Z7700 u92 92),(R u72 Z275 72)⟩,⟨(R u20 Z1208 20),Z5181,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2231,(R Z5703 u120 120),Z2231,Z2231⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6608,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z504,(R Z4714 u120 120),Z504,Z504⟩,⟨Z1412,Z5297,Z1412,Z1412⟩,⟨(R u45 Z2386 45),(R Z5805 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3632,Z7108,Z3632,Z3632⟩⟩,⟨⟨(R u16 Z729 16),Z4997,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),Z5501,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),Z6130,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3884,(R Z7332 u92 92),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4334 u102 102),Z7576,(R u1 Z44 1)⟩,⟨Z1122,(R (R Z5119 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1934,Z5632,Z1934,Z1934⟩,⟨Z2990,Z6458,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z328 72),Z4587,Z7738,(R u72 Z328 72)⟩,⟨(R u93 Z1286 93),(R Z5218 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2255 44),(R (R Z5730 u39 39) u103 103),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3339,Z6682,Z3339,Z3339⟩⟩,⟨⟨Z541,Z4919,Z541,Z541⟩,⟨(R u29 Z1477 29),(R Z5434 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3691,(R Z7204 u92 92),Z3691,Z3691⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z5021 u39 39) u102 102) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1618 16),(R (R Z5534 u39 39) u103 103),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2714 113),Z6200,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R (R Z4090 u39 39) u103 103),Z7362,(R (R Z4090 u39 39) u103 103),(R (R Z4090 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4370,(R Z7638 u92 92),(R u1 Z103 1)⟩,⟨Z1148,Z5138,Z1148,Z1148⟩,⟨(R (R Z2053 u8 8) u39 39),Z5658,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3051,(R Z6496 u92 92),Z3051,Z3051⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4623 u39 39) u103 103),Z7785,(R (R u72 Z403 72) u80 80)⟩,⟨Z1330,(R Z5249 u102 102),Z1330,Z1330⟩,⟨(R u109 Z2315 109),(R Z5754 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,Z6972,Z3456,Z3456⟩⟩,⟨⟨Z560,Z4953,Z560,Z560⟩,⟨(R u93 Z1498 93),Z5457,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),(R Z5865 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3794,(R Z7240 u92 92),Z3794,Z3794⟩⟩,⟨⟨Z926,Z5041,Z926,Z926⟩,⟨Z1733,(R (R Z5555 u102 102) u120 120),Z1733,Z1733⟩,⟨(R (R Z2783 u102 102) u120 120),Z6272,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z4146,Z7499,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),(R Z4455 u120 120),Z7658,(R u72 (R u68 Z180 68) 72)⟩,⟨Z1187,(R Z5159 u102 102),Z1187,Z1187⟩,⟨Z2156,(R (R Z5680 u39 39) u103 103),Z2156,Z2156⟩,⟨(R Z3181 u64 64),Z6540,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z483,(R (R Z4645 u39 39) u103 103),Z483,Z483⟩,⟨Z1369,(R Z5278 u102 102),Z1369,Z1369⟩,⟨(R u45 Z2332 45),Z5782,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3540,Z7055,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4973,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1530 93),(R Z5479 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),Z6072,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3854,Z7285,Z3854,Z3854⟩⟩,⟨⟨Z988,(R Z5064 u102 102),Z988,Z988⟩,⟨Z1800,(R Z5577 u120 120),Z1800,Z1800⟩,⟨Z2843,Z6372,Z2843,Z2843⟩,⟨Z4200,(R Z7520 u92 92),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4246,Z7555,(R u65 Z26 65)⟩,⟨Z1095,Z5105,Z1095,Z1095⟩,⟨(R u68 Z1854 68),Z5616,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2965,Z6426,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z285 72),Z4531,(R Z7707 u92 92),(R u72 Z285 72)⟩,⟨Z1216,Z5186,Z1216,Z1216⟩,⟨(R Z2237 u108 108),(R (R Z5709 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6620,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z509,Z4904,Z509,Z509⟩,⟨(R u20 Z1418 20),(R Z5303 u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2409 109),(R Z5810 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3639,Z7114,Z3639,Z3639⟩⟩,⟨⟨(R Z772 u80 80),(R Z5003 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z5514,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),Z6148,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4052,Z7339,Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4340 u39 39) u103 103),Z7591,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1133,(R Z5123 u120 120),Z1133,Z1133⟩,⟨Z1943,Z5637,Z1943,Z1943⟩,⟨Z2999,Z6470,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z334 72),(R (R (R Z4592 u39 39) u102 102) u103 103),Z7745,(R u72 Z334 72)⟩,⟨(R u93 Z1299 93),(R Z5226 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z5734 u120 120),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3376,Z6903,Z3376,Z3376⟩⟩,⟨⟨Z545,Z4924,Z545,Z545⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z5841,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3726,Z7209,Z3726,Z3726⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5025 u102 102) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 Z1647 128),(R Z5538 u120 120),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2734,Z6214,Z2734,Z2734⟩,⟨Z4102,Z7383,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4386 u102 102),Z7643,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,Z5142,Z1160,Z1160⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5665,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6504 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4628 u39 39) u103 103),Z7803,(R u65 Z440 65)⟩,⟨Z1343,Z5256,Z1343,Z1343⟩,⟨(R u109 Z2319 109),(R Z5760 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,(R Z6982 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z564,(R (R Z4958 u39 39) u103 103),Z564,Z564⟩,⟨(R u29 Z1502 29),Z5462,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z6046,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3811,Z7249,Z3811,Z3811⟩⟩,⟨⟨(R Z932 u84 84),Z5046,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1753,(R (R Z5560 u39 39) u103 103),Z1753,Z1753⟩,⟨Z2791,Z6284,Z2791,Z2791⟩,⟨(R (R Z4159 u39 39) u103 103),Z7504,(R (R Z4159 u39 39) u103 103),(R (R Z4159 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨Z194,Z4470,Z7673,Z194⟩,⟨Z1194,(R Z5164 u102 102),Z1194,Z1194⟩,⟨Z2182,(R (R Z5685 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u128 Z3198 128),Z6552,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z489,Z4652,Z489,Z489⟩,⟨Z1380,(R Z5283 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2337 45),(R (R (R Z5789 u39 39) u102 102) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3575,Z7082,Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4978,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R (R (R Z5484 u39 39) u103 103) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2558 113),Z6084,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3868,Z7310,Z3868,Z3868⟩⟩,⟨⟨(R u20 Z994 20),(R Z5069 u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨Z2850,Z6382,Z2850,Z2850⟩,⟨Z4210,Z7526,Z4210,Z4210⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4222 u39 39) u103 103),Z7534,(R u1 Z9 1)⟩,⟨(R u20 Z1004 20),Z5091,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨(R Z2861 u64 64),Z6402,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4506,(R Z7688 u92 92),(R u65 Z233 65)⟩,⟨Z1199,(R (R Z5170 u39 39) u103 103),Z1199,Z1199⟩,⟨Z2187,Z5691,Z2187,Z2187⟩,⟨(R Z3234 u64 64),Z6578,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z497,Z4686,Z497,Z497⟩,⟨Z1401,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2359 109),(R (R (R Z5795 u39 39) u102 102) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3596,Z7087,Z3596,Z3596⟩⟩,⟨⟨Z696,Z4986,Z696,Z696⟩,⟨(R u29 Z1554 29),(R Z5490 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),Z6108,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3877,Z7317,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4315,Z7568,(R u65 Z31 65)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R Z5623 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 Z2976 124),Z6436,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z314,(R Z4556 u102 102),(R Z7724 u92 92),Z314⟩,⟨(R u72 Z1241 72),Z5209,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2243 44),(R Z5719 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3323,Z6660,Z3323,Z3323⟩⟩,⟨⟨Z521,Z4911,Z521,Z521⟩,⟨(R u20 Z1427 20),Z5420,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2424 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3649,Z7137,Z3649,Z3649⟩⟩,⟨⟨(R u16 Z780 16),(R Z5008 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1592 93),Z5525,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 Z2662 124),Z6180,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z4070,(R Z7348 u92 92),Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4354 u120 120),Z7608,(R u65 Z69 65)⟩,⟨Z1140,(R Z5129 u102 102),Z1140,Z1140⟩,⟨Z1950,Z5646,Z1950,Z1950⟩,⟨(R u124 Z3031 124),Z6476,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),(R (R Z4606 u102 102) u120 120),Z7770,(R u72 (R u68 Z385 68) 72)⟩,⟨Z1315,Z5233,Z1315,Z1315⟩,⟨(R u45 Z2299 45),Z5741,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3385,(R Z6948 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z551,Z4930,Z551,Z551⟩,⟨(R u93 Z1491 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R Z5849 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3738,Z7222,Z3738,Z3738⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5031 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5546,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2752,Z6246,Z2752,Z2752⟩,⟨Z4118,(R Z7490 u92 92),Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4414,Z7649,(R u65 Z128 65)⟩,⟨Z1172,(R Z5148 u102 102),Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z5671,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6518 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z459,(R (R (R Z4634 u39 39) u103 103) u120 120),Z7833,Z459⟩,⟨(R Z1357 u92 92),Z5262,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,Z7003,Z3505,Z3505⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4965,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1507 29),Z5471,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z6056,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3823,Z7260,Z3823,Z3823⟩⟩,⟨⟨Z962,(R Z5053 u120 120),Z962,Z962⟩,⟨(R Z1763 u102 102),Z5566,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2831,(R Z6358 u92 92),Z2831,Z2831⟩,⟨(R Z4174 u120 120),(R Z7512 u92 92),(R Z4174 u120 120),(R Z4174 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,Z7540,(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),Z5097,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1829 44),Z5601,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2895 49),(R Z6408 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4519 u102 102),(R Z7693 u92 92),(R Z268 u8 8)⟩,⟨Z1203,Z5177,Z1203,Z1203⟩,⟨(R u44 Z2198 44),(R Z5698 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u128 Z3246 128),Z6588,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z501,Z4702,Z501,Z501⟩,⟨(R Z1409 u92 92),Z5293,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2382,(R Z5800 u102 102),Z2382,Z2382⟩,⟨Z3617,Z7092,Z3617,Z3617⟩⟩,⟨⟨(R Z721 u80 80),(R Z4993 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z5497,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),Z6124,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3881,Z7326,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,Z7573,(R u1 Z40 1)⟩,⟨Z1119,Z5116,Z1119,Z1119⟩,⟨Z1928,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1928,Z1928⟩,⟨(R u124 Z2986 124),(R Z6452 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4570,Z7735,(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1266 29),Z5215,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2249 44),(R (R Z5726 u39 39) u103 103),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3331,Z6676,Z3331,Z3331⟩⟩,⟨⟨Z536,Z4915,Z536,Z536⟩,⟨(R u29 Z1471 29),Z5426,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u128 Z2469 128),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3675,Z7165,Z3675,Z3675⟩⟩,⟨⟨(R u16 Z787 16),Z5016,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1604,Z5530,Z1604,Z1604⟩,⟨Z2705,(R Z6192 u92 92),Z2705,Z2705⟩,⟨Z4080,Z7354,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4364,(R Z7634 u92 92),(R u1 Z99 1)⟩,⟨Z1145,Z5133,Z1145,Z1145⟩,⟨Z2044,(R (R Z5655 u39 39) u103 103),Z2044,Z2044⟩,⟨(R u124 Z3035 124),Z6486,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),(R Z4618 u102 102),Z7782,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1323,Z5242,Z1323,Z1323⟩,⟨(R u45 Z2312 45),(R Z5748 u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3417,Z6953,Z3417,Z3417⟩⟩,⟨⟨Z557,Z4935,Z557,Z557⟩,⟨(R u93 Z1495 93),Z5453,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R Z5858 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3767,Z7233,Z3767,Z3767⟩⟩,⟨⟨(R u20 Z894 20),Z5037,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5552 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2778,Z6256,Z2778,Z2778⟩,⟨Z4130,Z7495,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),(R (R Z4440 u39 39) u103 103),Z7655,(R u72 (R u68 Z174 68) 72)⟩,⟨Z1180,Z5155,Z1180,Z1180⟩,⟨(R u44 Z2150 44),(R (R Z5676 u102 102) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3158,Z6534,Z3158,Z3158⟩⟩,⟨⟨Z475,(R (R Z4642 u39 39) u103 103),Z475,Z475⟩,⟨Z1362,Z5271,Z1362,Z1362⟩,⟨Z2329,Z5773,Z2329,Z2329⟩,⟨Z3531,Z7029,Z3531,Z3531⟩⟩,⟨⟨(R u44 Z581 44),(R Z4970 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1527 93),(R Z5475 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2551 113),Z6066,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3829,Z7278,Z3829,Z3829⟩⟩,⟨⟨(R Z984 u84 84),Z5060,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1788 u39 39),Z5571,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6366,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z4195,(R Z7517 u92 92),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4238 u120 120),Z7544,(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z5102,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1848 68),Z5610,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2942,Z6416,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4523 u39 39) u103 103),(R Z7701 u92 92),(R u72 Z276 72)⟩,⟨Z1210,Z5182,Z1210,Z1210⟩,⟨Z2233,(R Z5704 u120 120),Z2233,Z2233⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6610,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z506,(R Z4716 u120 120),Z506,Z506⟩,⟨Z1414,Z5298,Z1414,Z1414⟩,⟨(R u45 Z2394 45),(R Z5806 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3633,Z7109,Z3633,Z3633⟩⟩,⟨⟨Z750,(R Z4998 u120 120),Z750,Z750⟩,⟨(R u29 Z1568 29),Z5502,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2613 113),Z6132,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3885,Z7334,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4336 u102 102),(R Z7580 u92 92),(R u1 Z45 1)⟩,⟨Z1125,Z5120,Z1125,Z1125⟩,⟨Z1936,Z5633,Z1936,Z1936⟩,⟨Z2991,Z6460,Z2991,Z2991⟩⟩,⟨⟨(R u72 Z329 72),(R (R (R Z4589 u39 39) u102 102) u103 103),Z7742,(R u72 Z329 72)⟩,⟨(R u93 Z1287 93),Z5220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2257 44),(R (R Z5731 u39 39) u103 103),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3372,Z6684,Z3372,Z3372⟩⟩,⟨⟨Z542,Z4920,Z542,Z542⟩,⟨(R u29 Z1483 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2492 49),(R (R (R Z5834 u39 39) u103 103) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3696,Z7205,Z3696,Z3696⟩⟩,⟨⟨(R u16 Z796 16),(R Z5022 u102 102),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),Z5535,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2719 113),Z6204,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R (R Z4091 u39 39) u103 103),Z7364,(R (R Z4091 u39 39) u103 103),(R (R Z4091 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4374,(R Z7639 u92 92),(R u1 Z104 1)⟩,⟨Z1154,(R Z5139 u102 102),Z1154,Z1154⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5659 u120 120),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6498 u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z406,(R (R Z4624 u39 39) u103 103),Z7787,Z406⟩,⟨Z1332,Z5251,Z1332,Z1332⟩,⟨(R u109 Z2316 109),(R Z5756 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,Z6973,Z3458,Z3458⟩⟩,⟨⟨Z561,Z4954,Z561,Z561⟩,⟨(R u93 Z1499 93),Z5458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),Z5868,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3795,(R Z7242 u92 92),Z3795,Z3795⟩⟩,⟨⟨Z927,Z5042,Z927,Z927⟩,⟨Z1734,(R Z5557 u102 102),Z1734,Z1734⟩,⟨(R (R Z2784 u102 102) u120 120),Z6274,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z4148,(R Z7501 u92 92),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4462,Z7661,(R u68 Z182 68)⟩,⟨Z1190,(R Z5160 u102 102),Z1190,Z1190⟩,⟨Z2161,(R (R Z5681 u39 39) u103 103),Z2161,Z2161⟩,⟨(R Z3182 u64 64),Z6546,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z485,(R (R Z4646 u39 39) u103 103),Z485,Z485⟩,⟨Z1370,(R Z5279 u102 102),Z1370,Z1370⟩,⟨(R u45 Z2333 45),(R Z5784 u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3564,Z7056,Z3564,Z3564⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4974,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z6078,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3856,Z7307,Z3856,Z3856⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5065 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1811,Z5579,Z1811,Z1811⟩,⟨Z2844,Z6378,Z2844,Z2844⟩,⟨Z4202,Z7522,Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4247,Z7558,(R u65 Z27 65)⟩,⟨Z1101,(R Z5106 u102 102),Z1101,Z1101⟩,⟨(R u68 Z1857 68),(R (R (R Z5617 u39 39) u102 102) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2969 u60 60),Z6428,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u72 Z287 72),Z4534,(R Z7708 u92 92),(R u72 Z287 72)⟩,⟨(R u20 Z1219 20),(R Z5188 u120 120),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z2238 u108 108),Z5712,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 Z3306 128),Z6624,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z511,Z4906,Z511,Z511⟩,⟨Z1419,Z5305,Z1419,Z1419⟩,⟨(R u109 Z2411 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3642,(R Z7118 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5004 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5516,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),Z6150,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4054,Z7341,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4343,Z7599,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,Z5125,Z1134,Z1134⟩,⟨Z1945,Z5638,Z1945,Z1945⟩,⟨Z3018,Z6472,Z3018,Z3018⟩⟩,⟨⟨(R Z352 u103 103),(R Z4595 u102 102),Z7754,(R Z352 u103 103)⟩,⟨Z1304,(R (R Z5227 u39 39) u103 103),Z1304,Z1304⟩,⟨(R (R u44 Z2266 44) u60 60),Z5736,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3378,(R Z6906 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z546,Z4926,Z546,Z546⟩,⟨(R u93 Z1487 93),(R Z5439 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z5842,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3729,Z7210,Z3729,Z3729⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5027 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5541,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2737,Z6216,Z2737,Z2737⟩,⟨Z4104,Z7384,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4390 u39 39) u103 103),Z7644,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z5666,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6510 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4630 u39 39) u103 103),Z7804,(R u65 Z441 65)⟩,⟨Z1353,Z5257,Z1353,Z1353⟩,⟨(R u109 Z2320 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3471,(R Z6983 u92 92),Z3471,Z3471⟩⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨(R u29 Z1503 29),(R Z5464 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),Z6048,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3813,Z7252,Z3813,Z3813⟩⟩,⟨⟨(R Z933 u84 84),(R Z5047 u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1759 u102 102),(R (R Z5561 u39 39) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2794,Z6350,Z2794,Z2794⟩,⟨(R (R Z4160 u39 39) u103 103),Z7506,(R (R Z4160 u39 39) u103 103),(R (R Z4160 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4478 u102 102),Z7674,(R u1 Z195 1)⟩,⟨Z1195,(R (R Z5165 u39 39) u103 103),Z1195,Z1195⟩,⟨(R Z2183 u108 108),(R (R Z5686 u39 39) u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z3199 128),Z6554,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z491,(R Z4659 u120 120),Z491,Z491⟩,⟨Z1381,(R Z5284 u102 102),Z1381,Z1381⟩,⟨(R u45 Z2338 45),(R (R (R Z5790 u39 39) u102 102) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3589,Z7083,Z3589,Z3589⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4982 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z6086,Z2575,Z2575⟩,⟨Z3873,Z7311,Z3873,Z3873⟩⟩,⟨⟨(R u20 Z996 20),Z5071,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1817 u103 103),Z5588,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2852,Z6384,Z2852,Z2852⟩,⟨Z4211,Z7528,Z4211,Z4211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4223 u39 39) u103 103),Z7535,(R u1 Z11 1)⟩,⟨(R u20 Z1007 20),Z5092,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1823 44),Z5597,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2862 u64 64),Z6403,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z244,Z4510,(R Z7689 u92 92),Z244⟩,⟨Z1200,(R (R Z5171 u39 39) u103 103),Z1200,Z1200⟩,⟨(R Z2188 u108 108),Z5693,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3235 u64 64),Z6580,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z498,Z4691,Z498,Z498⟩,⟨Z1406,(R (R Z5290 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2361 109),(R Z5796 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3613,Z7089,Z3613,Z3613⟩⟩,⟨⟨(R Z718 u80 80),(R Z4987 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z5492,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),Z6114,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3878,Z7318,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4316,Z7569,(R u65 Z32 65)⟩,⟨Z1116,(R Z5111 u120 120),Z1116,Z1116⟩,⟨(R u109 Z1917 109),(R (R Z5625 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2979,Z6440,Z2979,Z2979⟩⟩,⟨⟨Z317,(R (R Z4559 u39 39) u103 103),(R Z7725 u92 92),Z317⟩,⟨(R (R Z1249 u84 84) u120 120),Z5211,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u44 Z2244 44),(R Z5720 u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3324,Z6664,Z3324,Z3324⟩⟩,⟨⟨Z522,(R Z4912 u102 102),Z522,Z522⟩,⟨(R u20 Z1430 20),(R Z5422 u102 102),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2435,(R (R (R Z5824 u39 39) u103 103) u120 120),Z2435,Z2435⟩,⟨Z3651,Z7139,Z3651,Z3651⟩⟩,⟨⟨(R u16 Z781 16),Z5011,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),Z5526,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u124 Z2668 124),Z6184,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z4074,(R Z7349 u92 92),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4355 u120 120),Z7618,(R u65 Z70 65)⟩,⟨Z1142,(R (R Z5130 u39 39) u103 103),Z1142,Z1142⟩,⟨Z2030,(R Z5648 u120 120),Z2030,Z2030⟩,⟨(R u124 Z3032 124),Z6480,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z4608 u102 102) u120 120),Z7771,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1316,Z5234,Z1316,Z1316⟩,⟨(R u45 Z2301 45),Z5742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3386,Z6949,Z3386,Z3386⟩⟩,⟨⟨Z554,Z4931,Z554,Z554⟩,⟨(R u93 Z1492 93),Z5447,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z5852,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3739,(R Z7227 u92 92),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5032 u39 39) u103 103) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5547 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2754,Z6248,Z2754,Z2754⟩,⟨Z4119,Z7491,Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4418,Z7650,(R u65 Z129 65)⟩,⟨Z1173,(R (R Z5149 u39 39) u103 103),Z1173,Z1173⟩,⟨(R u109 Z2128 109),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6520 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z462,(R (R (R Z4635 u39 39) u103 103) u120 120),Z7835,Z462⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R u109 Z2325 109),Z5768,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3506,Z7004,Z3506,Z3506⟩⟩,⟨⟨(R u44 Z575 44),Z4967,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1508 29),Z5472,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2532 49),(R Z6058 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3824,Z7261,Z3824,Z3824⟩⟩,⟨⟨Z979,Z5056,Z979,Z979⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6360 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨(R Z4176 u120 120),(R Z7513 u92 92),(R Z4176 u120 120),(R Z4176 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4230,Z7541,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R Z5098 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5602,Z1830,Z1830⟩,⟨(R u113 Z2927 113),Z6410,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4520 u102 102),(R Z7697 u92 92),(R Z269 u8 8)⟩,⟨Z1205,Z5178,Z1205,Z1205⟩,⟨(R u44 Z2199 44),Z5700,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3263,Z6592,Z3263,Z3263⟩⟩,⟨⟨Z502,Z4705,Z502,Z502⟩,⟨(R Z1410 u92 92),(R Z5294 u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2383 45),(R Z5801 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3619,Z7093,Z3619,Z3619⟩⟩,⟨⟨Z722,(R (R Z4994 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1565 29),Z5498,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),(R Z6126 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3882,Z7327,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4327,Z7574,(R u1 Z41 1)⟩,⟨Z1120,Z5117,Z1120,Z1120⟩,⟨Z1930,(R (R Z5630 u39 39) u103 103),Z1930,Z1930⟩,⟨(R u124 Z2987 124),Z6454,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4572,Z7736,(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1267 29),Z5216,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2251 44),(R (R Z5727 u39 39) u103 103),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3335,Z6678,Z3335,Z3335⟩⟩,⟨⟨Z537,Z4916,Z537,Z537⟩,⟨(R u29 Z1472 29),Z5429,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u128 Z2475 128),(R (R Z5830 u39 39) u103 103),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3677,Z7174,Z3677,Z3677⟩⟩,⟨⟨(R u16 Z789 16),(R Z5017 u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,Z5531,Z1606,Z1606⟩,⟨(R u113 Z2708 113),Z6193,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4087 u102 102),Z7356,(R Z4087 u102 102),(R Z4087 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4366,(R Z7635 u92 92),(R u1 Z100 1)⟩,⟨Z1146,Z5136,Z1146,Z1146⟩,⟨Z2047,Z5656,Z2047,Z2047⟩,⟨Z3042,Z6488,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z395 72),(R Z4619 u102 102),Z7783,(R u72 Z395 72)⟩,⟨Z1327,(R Z5243 u120 120),Z1327,Z1327⟩,⟨(R u109 Z2313 109),(R Z5749 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,Z6955,Z3427,Z3427⟩⟩,⟨⟨Z558,Z4936,Z558,Z558⟩,⟨(R u93 Z1496 93),(R Z5455 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z5862,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3773,Z7234,Z3773,Z3773⟩⟩,⟨⟨(R u20 Z896 20),(R Z5038 u120 120),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1712,(R Z5553 u102 102),Z1712,Z1712⟩,⟨(R (R Z2781 u102 102) u120 120),Z6260,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z4134,Z7496,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4450,Z7656,(R u68 Z176 68)⟩,⟨Z1181,Z5156,Z1181,Z1181⟩,⟨(R u44 Z2151 44),(R Z5678 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3179 u64 64),Z6536,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z478,(R (R Z4643 u39 39) u103 103),Z478,Z478⟩,⟨Z1364,Z5272,Z1364,Z1364⟩,⟨(R u45 Z2330 45),(R Z5779 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3533,Z7039,Z3533,Z3533⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4971 u39 39) u103 103),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1528 93),(R Z5476 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),Z6068,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3830,Z7279,Z3830,Z3830⟩⟩,⟨⟨(R Z985 u84 84),Z5062,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,Z5575,Z1789,Z1789⟩,⟨(R (R Z2838 u103 103) u120 120),Z6368,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z4198,(R Z7518 u92 92),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4239 u120 120),Z7552,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z5103,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5612,Z1850,Z1850⟩,⟨Z2946,Z6418,Z2946,Z2946⟩⟩,⟨⟨Z281,(R (R Z4524 u39 39) u103 103),(R Z7703 u92 92),Z281⟩,⟨(R u20 Z1212 20),(R Z5183 u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2235,Z5707,Z2235,Z2235⟩,⟨(R u128 Z3300 128),Z6612,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z507,(R Z4718 u120 120),Z507,Z507⟩,⟨(R u20 Z1415 20),(R Z5299 u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2395 45),(R (R Z5807 u102 102) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3635,Z7110,Z3635,Z3635⟩⟩,⟨⟨Z767,Z5001,Z767,Z767⟩,⟨(R u29 Z1569 29),Z5511,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),Z6136,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3886,Z7337,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4338 u39 39) u103 103),(R Z7582 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1128,Z5121,Z1128,Z1128⟩,⟨Z1937,(R Z5634 u120 120),Z1937,Z1937⟩,⟨Z2992,Z6462,Z2992,Z2992⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4590 u39 39) u102 102) u103 103),Z7743,(R u72 Z331 72)⟩,⟨(R u93 Z1292 93),Z5221,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2260 44),Z5732,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3373,Z6704,Z3373,Z3373⟩⟩,⟨⟨Z543,Z4922,Z543,Z543⟩,⟨(R u93 Z1484 93),Z5436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2496 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3710,Z7206,Z3710,Z3710⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5023 u102 102),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1628 u64 64),Z5536,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2720 113),Z6210,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R (R Z4092 u39 39) u103 103),Z7366,(R (R Z4092 u39 39) u103 103),(R (R Z4092 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4378,(R Z7640 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R (R Z5140 u39 39) u103 103),Z1155,Z1155⟩,⟨(R Z2056 u8 8),Z5662,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u124 Z3080 124),(R Z6500 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4626 u39 39) u103 103),Z7789,(R u1 Z408 1)⟩,⟨Z1333,Z5253,Z1333,Z1333⟩,⟨(R u109 Z2317 109),(R (R Z5757 u102 102) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,Z6974,Z3460,Z3460⟩⟩,⟨⟨Z562,Z4955,Z562,Z562⟩,⟨Z1500,Z5459,Z1500,Z1500⟩,⟨Z2522,Z6034,Z2522,Z2522⟩,⟨Z3799,(R Z7243 u92 92),Z3799,Z3799⟩⟩,⟨⟨(R Z930 u84 84),(R Z5043 u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,(R Z5558 u102 102),Z1735,Z1735⟩,⟨(R (R Z2786 u102 102) u120 120),Z6276,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨(R Z4156 u102 102),Z7502,(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4466,Z7662,(R u72 (R u68 Z185 68) 72)⟩,⟨Z1191,(R (R Z5161 u102 102) u120 120),Z1191,Z1191⟩,⟨Z2170,(R (R Z5682 u39 39) u103 103),Z2170,Z2170⟩,⟨Z3183,Z6548,Z3183,Z3183⟩⟩,⟨⟨Z486,(R (R Z4647 u39 39) u103 103),Z486,Z486⟩,⟨Z1374,(R Z5280 u102 102),Z1374,Z1374⟩,⟨(R u45 Z2334 45),(R Z5785 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3566,(R Z7057 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4975 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),Z6080,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3861,Z7308,Z3861,Z3861⟩⟩,⟨⟨(R u20 Z991 20),Z5067,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1813 u103 103),Z5580,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2846,Z6380,Z2846,Z2846⟩,⟨Z4203,Z7523,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4250,Z7559,(R u65 Z28 65)⟩,⟨Z1107,(R (R Z5107 u39 39) u103 103),Z1107,Z1107⟩,⟨(R u68 Z1860 68),(R Z5618 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2970 u60 60),Z6430,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z290,Z4536,(R Z7718 u92 92),Z290⟩,⟨Z1229,(R Z5189 u120 120),Z1229,Z1229⟩,⟨(R Z2239 u108 108),(R Z5713 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6654,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z512,Z4907,Z512,Z512⟩,⟨(R u20 Z1421 20),Z5306,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2412 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3644,(R Z7122 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R Z774 u80 80),Z5005,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1583 93),Z5521,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2628,Z6154,Z2628,Z2628⟩,⟨Z4056,(R Z7344 u92 92),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,Z7601,(R u65 Z66 65)⟩,⟨Z1136,Z5126,Z1136,Z1136⟩,⟨Z1946,(R Z5639 u120 120),Z1946,Z1946⟩,⟨(R Z3023 u60 60),Z6473,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),(R Z4596 u102 102),Z7755,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1307,Z5228,Z1307,Z1307⟩,⟨(R (R u44 Z2267 44) u60 60),Z5737,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3380,Z6918,Z3380,Z3380⟩⟩,⟨⟨Z547,Z4927,Z547,Z547⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z5845,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3730,Z7213,Z3730,Z3730⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5028 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5542 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2748,Z6220,Z2748,Z2748⟩,⟨(R Z4106 u120 120),Z7386,(R Z4106 u120 120),(R Z4106 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4392 u39 39) u103 103),Z7646,(R u65 Z125 65)⟩,⟨Z1169,(R Z5144 u120 120),Z1169,Z1169⟩,⟨(R u109 Z2110 109),Z5667,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6512 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4631 u39 39) u103 103),Z7808,(R u65 Z446 65)⟩,⟨(R Z1354 u92 92),Z5258,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2321 109),(R (R Z5763 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3472,(R Z6984 u92 92),Z3472,Z3472⟩⟩,⟨⟨Z568,Z4961,Z568,Z568⟩,⟨(R u29 Z1504 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),Z6050,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3816,Z7253,Z3816,Z3816⟩⟩,⟨⟨Z934,Z5049,Z934,Z934⟩,⟨(R Z1760 u102 102),(R (R (R Z5562 u39 39) u103 103) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2796,Z6352,Z2796,Z2796⟩,⟨Z4164,Z7507,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4482 u39 39) u103 103),Z7678,(R u65 Z221 65)⟩,⟨Z1196,(R (R Z5166 u39 39) u103 103),Z1196,Z1196⟩,⟨(R Z2184 u108 108),Z5687,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3209,Z6556,Z3209,Z3209⟩⟩,⟨⟨Z492,Z4671,Z492,Z492⟩,⟨Z1383,(R (R Z5285 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u45 Z2339 45),(R (R (R Z5791 u39 39) u102 102) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3591,(R Z7084 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4983 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),Z6088,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3874,Z7312,Z3874,Z3874⟩⟩,⟨⟨(R u20 Z998 20),Z5072,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1818,(R (R Z5590 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2853,Z6386,Z2853,Z2853⟩,⟨Z4212,Z7529,Z4212,Z4212⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29182 ok29182)
