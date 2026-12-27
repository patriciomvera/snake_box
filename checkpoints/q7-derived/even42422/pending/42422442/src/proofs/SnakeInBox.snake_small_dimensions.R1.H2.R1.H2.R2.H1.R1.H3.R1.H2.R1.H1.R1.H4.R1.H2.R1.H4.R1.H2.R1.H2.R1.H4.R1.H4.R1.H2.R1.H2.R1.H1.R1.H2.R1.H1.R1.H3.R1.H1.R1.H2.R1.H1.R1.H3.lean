import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s33453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 8560262128882793775160) (lf 57349)) (node (lf 86441664369572614550798350) (lf 711652309779857432) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17181409464) (lf 828747553117241358) (lf 17181409464) (lf 17181409464)) (node (lf 6778560549) (lf 91268994875406) (lf 6778560549) (lf 6778560549))) (node (node (lf 13356032135) (lf 3506559) (lf 17181802604) (lf 13356032135)) (node (lf 127555698196616) (lf 112161863598126) (lf 127555698196616) (lf 127555698196616)) (node (lf 1044953874296258696) (lf 140748629696550) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127590573) (lf 127553281785876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81605370723245044590043142) (lf 783720904101576748) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16308953267) (lf 8264961087021922041886) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 1130538762775740532) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 140748494503968) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 684626313969074192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 8265042165009354391606) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 8707754990291166740488) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 828753594659766310) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3473755) (lf 1153030369411907652) (lf 1597575)) (node (lf 319523) (lf 7379508360984463310872) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 10403086356) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986864231) (lf 1153030365788028942) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432581) (lf 13087473688) (lf 1153056760509939822) (lf 84122371432581)) (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 1130512371275055172) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1153055654958497812) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082831885) (lf 819750800632234030) (lf 18143082831885) (lf 18143082831885)) (node (lf 134702322573461) (lf 8264925065921484406828) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 7969660047360073564168) (lf 5973401673) (lf 5973401673)) (node (lf 7852597305) (lf 1071957873766367264) (lf 7852597305) (lf 7852597305))) (node (node (lf 819742003734659206) (lf 7379409277394614468624) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 417835) (lf 698136016694919176) (lf 417835) (lf 417835)) (node (lf 6375989279) (lf 9076870015751124008968) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 9076870032243798425638) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 129755660517446) (lf 4630683653)) (node (lf 12148056197) (lf 1134990677303214104) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 3221487643) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 675621310113693716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 13087653934) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 1130531063107223622) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792527921200) (lf 91269531746326) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1204243) (lf 1135006073083625524) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 94565516886060) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866671256) (lf 738665108095631368) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304224719085) (lf 16375513120) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48929945329673) (lf 810727102998806544) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 1098963530357309448) (lf 2056347) (lf 2056347)) (node (lf 140752589652184) (lf 1107962482066325516) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211569) (lf 972886377069330480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 1153055658313941062) (lf 4764803079)) (node (lf 127005875364007) (lf 10604118046) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 11007123492) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 140747420729364) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 15033172035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260750) (lf 16912449622) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 16846340214) (lf 134704738771155) (lf 134704738771155)) (node (lf 112434676543674628493180980) (lf 118757322850326) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283283) (lf 13087146062) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 95665028513838) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 1071931485487235080) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 101166076067876) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007061) (lf 95667712540696) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228243487) (lf 972862741059141644) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 9003074034455920082956) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 140753326932016) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3539279) (lf 8781695115361749106744) (lf 90119)) (node (lf 999886538786652302) (lf 7822194189957278826520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 680003) (lf 16845488142) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1071934784022118414) (lf 15638241445) (lf 15638241445))) (node (node (lf 40133852274697) (lf 878285499884830736) (lf 135256305746036) (lf 40133852274697)) (node (lf 7181033515) (lf 123156980039726) (lf 7181033515) (lf 7181033515)) (node (lf 5302214667) (lf 127553751547952) (lf 5302214667) (lf 5302214667)) (node (lf 1135037413930598572) (lf 135249863294996) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96216999387271) (lf 900827139401121836) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412517) (lf 1008893184392675358) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 140754334695542) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259766) (lf 1062940778772611104) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 87421443301523) (lf 95667175669776) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 1008906378532274230) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 118756383326216) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 107763280150566) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3440993) (lf 130855037943876) (lf 1335443)) (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 140754333892628) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 130851414065166) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370117) (lf 810737553325326360) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 12214517814) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 1044942876092203076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407344877742) (lf 882787994900365334) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26940249612303) (lf 1008901984982138926) (lf 26940249612303) (lf 26940249612303)) (node (lf 134702591025301) (lf 810742496698466348) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 9076464691784659927048) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693418338862825528) (lf 1044942872669356064) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759301653) (lf 7527046280379342618640) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 738675560167014408) (lf 1548459) (lf 1548459)) (node (lf 53332555800609) (lf 738667307118886924) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162407) (lf 882806686598234160) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 17181491270) (lf 11074084997)) (node (lf 1368103) (lf 1134990677303279640) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 1269792) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161865) (lf 7969669061156398088212) (lf 7584161865) (lf 7584161865))) (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 138552156323916) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309182611) (lf 140754334302278) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 10066722838) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 100066497577014) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 819750795464851502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761939) (lf 9127067656) (lf 761939) (lf 761939)) (node (lf 9445872513899808129212) (lf 1098997064119549984) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 48932092911641) (lf 900799095546380304) (lf 48932092911641) (lf 48932092911641)) (node (lf 8389107765) (lf 698139315498287116) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 107761535320076) (lf 876647) (lf 876647)) (node (lf 3424565) (lf 15570108464) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 130856380121176) (lf 2617434119)) (node (lf 15637733541) (lf 100067101294636) (lf 15637733541) (lf 15637733541)) (node (lf 110514274869385) (lf 1130533259848810532) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712109) (lf 9076536755975767752724) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 918828891447050372) (lf 1597552) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688721) (lf 6420241643651337650206) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007239381) (lf 140754334449752) (lf 134705007239381) (lf 134705007239381)) (node (lf 134705544077493) (lf 135249997512726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810731505810817156) (lf 1135023665269669972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 7822320306140008218676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 8707691939896383438856) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 108862657576996) (lf 3482023) (lf 3482023))) (node (node (lf 972878684850667656) (lf 112160387203096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564847) (lf 1071941932861472780) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 82472901722126) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 107764488110136) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 9076870042139403075640) (lf 1106053)) (node (lf 18144022437905) (lf 9297933715856727310360) (lf 18144022437905) (lf 18144022437905)) (node (lf 1728707) (lf 1130534357884059662) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 8560117990604973473806) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143286557491204) (lf 783715955024183312) (lf 9076843038133824847960) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 109963242962996) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 882806692436803640) (lf 1679437) (lf 1679437)) (node (lf 1135037413527748780) (lf 1153040261795479572) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6420178585566483398790) (lf 954857689941966892) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325524299813) (lf 9298113863140357341214) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038389123694614) (lf 9076428662987640897544) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928259766) (lf 101158828245024) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615582834823) (lf 112159850332176) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 109958679609416) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 134149546344456) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 127554489745446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3162467) (lf 8560262135479863541828) (lf 872488965)) (node (lf 55528894341157) (lf 819738702581776408) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 85222217875478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 8560262105793049591822) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490069641) (lf 1008889885857439768) (lf 13490069641) (lf 13490069641)) (node (lf 846771849111306380) (lf 112163608428616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556295) (lf 1098986071620747332) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 1044917583901622294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26940249612297) (lf 819754099167117364) (lf 26940249612297) (lf 26940249612297)) (node (lf 9002857885867424759956) (lf 7527091331768779194412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 675614714117668872) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 972886377069330464) (lf 2056435) (lf 2056435))) (node (node (lf 48930482233367) (lf 9297933711458680799248) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564843) (lf 1130511267736879112) (lf 1564843) (lf 1564843)) (node (lf 1585320401457315872) (lf 140746883858444) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309863) (lf 1062950674377408560) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 9002983994349209714758) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 98966650126366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 130852286480416) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 747678904554356756) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797121270329483274) (lf 639043) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 91277957943849737030778894) (lf 917582) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610181) (lf 16846225512) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 101165136543766) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 107214598438966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8265042160611307880494) (lf 101717107957927) (lf 101717107957927)) (node (lf 778267) (lf 1098953083653980168) (lf 778267) (lf 778267)) (node (lf 210014640521278) (lf 1108016358136594464) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84122774184073) (lf 1008885487811280912) (lf 84122774184073) (lf 84122774184073)) (node (lf 2072765) (lf 1130493675819008012) (lf 2072765) (lf 2072765)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349)) (node (lf 3522871) (lf 16509747248) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 129757942218856) (lf 10134560903)) (node (lf 12416491657) (lf 116559775957036) (lf 12416491657) (lf 12416491657)) (node (lf 128107668906181) (lf 91269867372582) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 101165002326036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 25840603766799) (lf 774708756708950046) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369155862660497424) (lf 9297933719155262193694) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 134704738771093) (lf 140754334580840) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 1153051257046138902) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087049461892) (lf 83572547584016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 8265060178308352278580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 7969876220142187741192) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 129753378816036) (lf 3211529) (lf 3211529))) (node (node (lf 221195) (lf 123155503644696) (lf 221195) (lf 221195)) (node (lf 12819226783) (lf 1130538755796418572) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 78068547059726) (lf 7852597349) (lf 7852597349)) (node (lf 3227975) (lf 9076689898154307928120) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 8560181070686570725444) (lf 1597573)) (node (lf 1297054836638023696) (lf 783709903817916440) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 97926090784102505085681668) (lf 738675560972320788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 108861181181966) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907719) (lf 878301992559493136) (lf 9076897090125446414440) (lf 9731907719)) (node (lf 26941055131685) (lf 12080300084) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1107986671322202139) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 1153051256911921172) (lf 7584210991) (lf 7584210991))) (node (node (lf 783713206245908614) (lf 107213927350316) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716973740197) (lf 1134993975838375966) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 6124985639985762959368) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815065) (lf 130849266073632) (lf 7986815065) (lf 7986815065))) (node (node (lf 711652314142883974) (lf 123154966773776) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 499755) (lf 7516897358) (lf 499755) (lf 499755)) (node (lf 6376054863) (lf 8707836055084459556872) (lf 6376054863) (lf 6376054863)) (node (lf 3178785) (lf 135251071254566) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1153040265016705092) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 954846689524039704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 16845553686) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 9076842997451894620174) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 123158724870216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423038629232654) (lf 13288824902) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657386792662171752) (lf 90170020102166) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79724123619464) (lf 98966985949236) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 94563771990060) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 7969669054559328321544) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711436585663037500) (lf 14496235552) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 18143619751945) (lf 7822203192758487072784) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466523) (lf 16845438984) (lf 1466523) (lf 1466523)) (node (lf 123709958095064) (lf 91268860657676) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457327) (lf 13153894448) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3277173) (lf 1153049061244076102) (lf 1105927)) (node (lf 12282290311) (lf 10603839518) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 882795697320525860) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 9932374036) (lf 7315742763) (lf 7315742763))) (node (node (lf 95117487743109) (lf 14228676692) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 14227996756) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 16846274670) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 107762206408726) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981044251920580612) (lf 112163273179212) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 95663283617838) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 882780298319101960) (lf 1810643) (lf 1810643)) (node (lf 17249042656) (lf 828752495148138532) (lf 17249042656) (lf 17249042656))) (node (node (lf 119307280507017) (lf 1008885488885170192) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 882790748511567884) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 17181016076) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 1108004263508508720) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 17181769832) (lf 11208351879)) (node (lf 101166211170440) (lf 138550008840236) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874296258756) (lf 16845684774) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127639757) (lf 9002893894868871446548) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789794827) (lf 107212987547678) (lf 43432789794827) (lf 43432789794827)) (node (lf 12282405043) (lf 783713204097630238) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 1108016358136594459) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896983) (lf 747687700647411744) (lf 7986896983) (lf 7986896983))) (node (node (lf 47830836387863) (lf 6715299469142098378768) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 1008905279020646452) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 1153029265873731592) (lf 6510321741) (lf 6510321741)) (node (lf 3391755) (lf 17181212708) (lf 3391755) (lf 3391755))) (node (node (lf 1302559) (lf 6641539518842936737816) (lf 1302559) (lf 1302559)) (node (lf 140750240579768) (lf 85221680873486) (lf 140750240579768) (lf 140750240579768)) (node (lf 7315693637) (lf 1107963581577822222) (lf 7315693637) (lf 7315693637)) (node (lf 3457353) (lf 130854232637496) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 8781623057767711047736) (lf 90117)) (node (lf 86441664369572064459407374) (lf 8264852997332330070040) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 882790748645785614) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8560036925811680657422) (lf 15906709733) (lf 15906709733))) (node (node (lf 7305658333200028598407) (lf 3539327) (lf 134156391448686) (lf 7305658333200028598407)) (node (lf 1400875) (lf 11677581358) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 108862053597232) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307497500845) (lf 129752305074196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365067) (lf 810742501865848876) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308920467) (lf 900806792664645662) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 140753864188020) (lf 48934106488855) (lf 48934106488855)) (node (lf 65428660084791) (lf 91262686642208) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 84023517438318590189256710) (lf 684626315713904656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 918834385313693750) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 8781541966586139164680) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 11140464678) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3318163) (lf 118760409858116) (lf 1204363)) (node (lf 352291) (lf 7527082313574408159256) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 16845537300) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 118756785979406) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907717) (lf 734173610880778264) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 112162400469046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 13154607172) (lf 130306960629901) (lf 130306960629901)) (node (lf 110620845065368920025317422) (lf 738672804677025814) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 26939175854093) (lf 819750794189783086) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916265447589) (lf 783720900679024684) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 8707529810309797806088) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852466233) (lf 891820483057057824) (lf 7852466233) (lf 7852466233))) (node (node (lf 1253401) (lf 8264852992934283558928) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 698139315229851656) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778271) (lf 78074720927756) (lf 778271) (lf 778271)) (node (lf 3260709) (lf 9076897053841562697766) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 130855172161606) (lf 4630814725)) (node (lf 15369412773) (lf 9298113859841822457880) (lf 15369412773) (lf 15369412773)) (node (lf 126457260597442) (lf 10402267168) (lf 126457260597442) (lf 126457260597442)) (node (lf 1908841) (lf 6789077440436839301140) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 12080930868) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060943) (lf 13690912844) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704933395) (lf 1071965573368102982) (lf 5704933395) (lf 5704933395)) (node (lf 1990771) (lf 828744798566744086) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 1135014320561684532) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1008900882047959084) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311240331416) (lf 828737101985218568) (lf 119311240331416) (lf 119311240331416)) (node (lf 141304224653501) (lf 16509747232) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 48932092846101) (lf 7822230214356251344912) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 140747891343368) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 101164465455116) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 1107994367903711280) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1153056757825585222) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 138549069316126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098123534344) (lf 16845668388) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918813498284261508) (lf 15033983072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176664227982) (lf 15033303136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 2097403) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576213) (lf 127553416003606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235077) (lf 116561319477332) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418967) (lf 1008901981559586862) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 1107960283043069960) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 8707691955289546227748) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007049) (lf 98966247473176) (lf 119309428007049) (lf 119309428007049)) (node (lf 516143) (lf 1044920335097200652) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 81373390077966) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 1108016358136594480) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 9003056044246666379320) (lf 548871)) (node (lf 999903581552459926) (lf 774702704563159064) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 972862741193359374) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1107963581577953294) (lf 16443613413) (lf 16443613413))) (node (node (lf 9739988966106397196292) (lf 10939924496) (lf 17181868148) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 11677859886) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 130849266073627) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 17181081620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938927759) (lf 918841537910636588) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 86868935426078) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 7305541231908302716936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577872054) (lf 1071947978161569824) (lf 16577872054) (lf 16577872054))) (node (node (lf 100615582834835) (lf 98965710602256) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 100063075024950) (lf 12416639129) (lf 12416639129)) (node (lf 16980353237) (lf 127552476479496) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 108862791794726) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3473761) (lf 134153572876356) (lf 1597587)) (node (lf 1400995) (lf 7379517368183718068248) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 85222217744406) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 134149948997646) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 819744752580083736) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125925) (lf 123157516910646) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464460) (lf 1130531062973005892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040935598) (lf 891795194289324054) (lf 16040935598) (lf 16040935598))) (node (node (lf 18143082815497) (lf 95668451278894) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702322458773) (lf 8264952087519248678956) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 675614713043927048) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862694456) (lf 1098986069003108384) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48929945346069) (lf 774698305979777040) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 85221278351368) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 76969035431948) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211559) (lf 12348489776) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 8560262136579375169606) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1134990677303492632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 2056224) (lf 126457193447558) (lf 126457193447558)) (node (lf 13282160193960349040712) (lf 8707538824106122330132) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740152582149) (lf 13422362691) (lf 24740152582149) (lf 24740152582149)) (node (lf 91277957943850287122169894) (lf 14227767374) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1089987672217763986) (lf 14496784472) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16443662515) (lf 972859988790083606) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 107214598225974) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 8264961095818015064110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 972852292208558088) (lf 761931) (lf 761931)) (node (lf 9335178535360133824700) (lf 1071984262045827104) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48932092846089) (lf 8265060158517142978576) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 698140415009931276) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 108861046964236) (lf 843843) (lf 843843)) (node (lf 3359031) (lf 15838576688) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 134154915053656) (lf 4764917767)) (node (lf 12416508041) (lf 109962706092076) (lf 12416508041) (lf 12416508041)) (node (lf 128107668906183) (lf 1071946881670430756) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722662957) (lf 91269397528596) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 918828891648401540) (lf 16912769148) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672337) (lf 7527046288075924013086) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237781) (lf 1071984265065775208) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980628) (lf 17181098006) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954846693886673028) (lf 1135023667417153620) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 8265042163909842763828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 8781478916191355863048) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 1153030367264423972) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850651272) (lf 10201186328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564831) (lf 1130534357749841932) (lf 1564831) (lf 1564831)) (node (lf 8929278100447367282850) (lf 7969669057857863204878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 1153029269094957112) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 9076897063737167347768) (lf 1138821)) (node (lf 53328528793625) (lf 6715398552731947221016) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 1107970730014720014) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 8781478919489890746382) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205143287027277830) (lf 878297594512916496) (lf 9076870059731589120088) (lf 9740205143287027277830)) (node (lf 15772016811) (lf 112162266251316) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 891813891691561016) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8781695095570539806740) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 94568939438124) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 1008893184392740894) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 78074452492296) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 107756703318048) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985488019) (lf 9664315408) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515673) (lf 1135017065582280776) (lf 1515673) (lf 1515673)) (node (lf 6510338127) (lf 135249057988616) (lf 6510338127) (lf 6510338127)) (node (lf 3440927) (lf 129753513033766) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 8707836088069808390212) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 9297978751853001097240) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 882790749182656534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 9076770939857856561166) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490135177) (lf 107212585173016) (lf 13490135177) (lf 13490135177)) (node (lf 1062952877763674276) (lf 13422411848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61029271330887) (lf 1130537660042870852) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856946225) (lf 1062931982679539734) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724190736521) (lf 98966985883700) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 819749695953223724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 6789077433839769534472) (lf 6510288921) (lf 6510288921)) (node (lf 2056427) (lf 1044943972181000224) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301641) (lf 6715398548333900709904) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 1130512367248523272) (lf 1564827) (lf 1564827)) (node (lf 1585320401323098144) (lf 6789140486433576091660) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326247) (lf 1071957873766367280) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 9076770970644182138950) (lf 11074183301)) (node (lf 12282355879) (lf 100066161770526) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 17181138976) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 828743699054985236) (lf 1925227) (lf 1925227))) (node (node (lf 9887797121270329483268) (lf 1597518) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 16912449614) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 15838961772) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 7969822184643240591382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 1135007172595253302) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 900815590502498350) (lf 101717107957911) (lf 101717107957911)) (node (lf 680011) (lf 90169080578056) (lf 680011) (lf 680011)) (node (lf 210014103650366) (lf 140753461166112) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101715094462613) (lf 79172354031632) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 747682759690207244) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 130851279847436) (lf 1990885) (lf 1990885)) (node (lf 3178809) (lf 2097200) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 130857453863016) (lf 11208302727)) (node (lf 15637880997) (lf 11543429164) (lf 15637880997) (lf 15637880997)) (node (lf 119310502109321) (lf 882796796832153638) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 7969822183543728963604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789811215) (lf 878297595452440606) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369155862660481040) (lf 6715398556030482104350) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 134704470204565) (lf 1130534364192292972) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041811574325428) (lf 9076870023447705403414) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954862087250813060) (lf 5829855753602429288464) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 918833287546896436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 8560172030501967134728) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 130852890460196) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 10201464856) (lf 1302683) (lf 1302683)) (node (lf 17248542905) (lf 140747891376140) (lf 17248542905) (lf 17248542905)) (node (lf 7047258181) (lf 9529720846) (lf 7047258181) (lf 7047258181)) (node (lf 3260743) (lf 118759604551736) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 8707755023276515573828) (lf 1138823)) (node (lf 10625756950164884619280) (lf 8264925054926368129048) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681079912863791333380) (lf 85222083657748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 7969885230639977381902) (lf 7986815079) (lf 7986815079))) (node (node (lf 110510650499207) (lf 89619862257680) (lf 1153055660595642472) (lf 110510650499207)) (node (lf 26941055082509) (lf 123157382692916) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 140749837656120) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 9003083046053221351444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206178758790) (lf 1135001675037114412) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 6641611587432091074604) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 6789068426640514777096) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986815033) (lf 12348489760) (lf 7986815033) (lf 7986815033))) (node (node (lf 819742003801809042) (lf 9664593936) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 499739) (lf 138546787516494) (lf 499739) (lf 499739)) (node (lf 778327) (lf 8781623031379431981064) (lf 778327) (lf 778327)) (node (lf 3244321) (lf 17181229094) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 9076843027138708570180) (lf 2483134469)) (node (lf 12148121765) (lf 83568655712280) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 972862741730230294) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 1153049057485979662) (lf 16577781959) (lf 16577781959))) (node (node (lf 80396297311661228071944203) (lf 11544059948) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1433647) (lf 13422690376) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 16845946950) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577312605488510992432) (lf 9076536757075279380502) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731948684) (lf 107214464008244) (lf 9731948684) (lf 9731948684)) (node (lf 31339772796951) (lf 94565516820524) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307448473) (lf 8707538817509052563464) (lf 119311307448473) (lf 119311307448473)) (node (lf 1711436585662906428) (lf 15570108448) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 31338296188949) (lf 783705505771405328) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056371) (lf 972862740790706184) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 828739301008605196) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506479) (lf 972885277557686320) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 8781713137456840015942) (lf 1006706695)) (node (lf 15503646887) (lf 116558836432926) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 891802896575283236) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 972858889278324756) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 1335382) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780147877691534) (lf 138552693194836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632900) (lf 16375832692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 9076680872263355498518) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840614172431630340) (lf 1135019269370642508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 1008901980485697582) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 891787497708060680) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 11006246948) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 1134986279256981520) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228309039) (lf 891797947766325260) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 8707836057283482812428) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 1108013059601662000) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 130857722298476) (lf 13355835527)) (node (lf 127555698213028) (lf 98967723868206) (lf 127555698213028) (lf 127555698213028)) (node (lf 972888033719779464) (lf 1044926383417786406) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639725) (lf 108861583835156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863667727) (lf 1008895937332641822) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 810734799580200990) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 1108016360619688046) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974951) (lf 90163174998048) (lf 974951) (lf 974951))) (node (node (lf 47832447000599) (lf 7379382255796850196496) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 1135006070466281524) (lf 3825655833) (lf 3825655833)) (node (lf 8389402717) (lf 108860778528776) (lf 8389402717) (lf 8389402717)) (node (lf 3522827) (lf 1153049058962374692) (lf 3522827) (lf 3522827))) (node (node (lf 18144022421519) (lf 7379409281792660979736) (lf 18144022421519) (lf 18144022421519)) (node (lf 140750240579768) (lf 738675560569667598) (lf 140750240579768) (lf 140750240579768)) (node (lf 7315693605) (lf 6789140487533087719438) (lf 7315693605) (lf 7315693605)) (node (lf 3391821) (lf 134152767569976) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 9002983986652628320312) (lf 286725)) (node (lf 105014031999119) (lf 711652311524687896) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 891797947900542990) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8781397854696597929998) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122313) (lf 116561319460899) (lf 135255903092846) (lf 1122313)) (node (lf 3154485291) (lf 116559910174766) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1269808) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 130851816718356) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96216999387275) (lf 810742495423397932) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 918821192918990878) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 140754334679156) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 891803990382395424) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 86871082516496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 100061330128950) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 9076689871766028861448) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 1107976775717486630) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3375457) (lf 127556503011396) (lf 1335435)) (node (lf 417827) (lf 810731501045317656) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 1071941933398343700) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 127552879132686) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499205) (lf 774708756306296856) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421184014633310388236) (lf 12214452278) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097464516) (lf 16845930564) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040935654) (lf 82466593570838) (lf 16040935654) (lf 16040935654))) (node (node (lf 18143082831881) (lf 900827139535339566) (lf 18143082831881) (lf 18143082831881)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 8781316786604770230280) (lf 5973401625) (lf 5973401625)) (node (lf 7047159865) (lf 13153894432) (lf 7047159865) (lf 7047159865))) (node (node (lf 18143619768341) (lf 711647913478176784) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564861) (lf 698140414741495816) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 8707529812508821061644) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 1153055656166457382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 134153707094086) (lf 9463472261)) (node (lf 99517413499013) (lf 1008889885857857560) (lf 99517413499013) (lf 99517413499013)) (node (lf 109964519030918) (lf 16844718112) (lf 109964519030918) (lf 109964519030918)) (node (lf 7584161895) (lf 7305586274501646270484) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 123158993305676) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309199059) (lf 1098987171132375110) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 882787994900496406) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 900827140072210486) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258007) (lf 8264952088618760306734) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866572952) (lf 882780298318970888) (lf 123159866572952) (lf 123159866572952)) (node (lf 139104664527037) (lf 2097184) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31338296188937) (lf 9297969740255699828752) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548349) (lf 140754333794312) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 7969822179145682452492) (lf 827459) (lf 827459)) (node (lf 3309873) (lf 140750776483888) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 127557845188696) (lf 2617368583)) (node (lf 12416508069) (lf 95669054717996) (lf 12416508069) (lf 12416508069)) (node (lf 119310502125765) (lf 1044925283906158628) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 8707601874500905631764) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 1335408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 138553498501216) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470319253) (lf 1044953871208480856) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 129752439291926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136316053) (lf 1008922877850550356) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 7379517383576880857140) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 101164197019656) (lf 2056415) (lf 2056415)) (node (lf 3416479) (lf 9076626836764408348708) (lf 3416479) (lf 3416479))) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516127) (lf 1062934733606715404) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 675618012652552206) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 1108019656671526960) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 9076843020541638803512) (lf 155659)) (node (lf 999903581552459918) (lf 8264916047727113371672) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 1044920335231418382) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 101164599672846) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760533807327459983364) (lf 13087408144) (lf 17181884534) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 130852286480432) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930401964) (lf 8781623037976501747732) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911371) (lf 94568939372588) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 1134993975838097438) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 76974940848136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 1098969576328445984) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 87421443301511) (lf 100065222246416) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515701) (lf 1008906379606097974) (lf 1515701) (lf 1515701)) (node (lf 16980353229) (lf 129751499767816) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 1153030367398641702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 135253084520516) (lf 7158066364012550996100)) (node (lf 1466531) (lf 819738700836945944) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 738675561106538518) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 135249460641806) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268844169) (lf 89620398850072) (lf 10268844169) (lf 10268844169)) (node (lf 130304812884133) (lf 12214730806) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 1130533261996294212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040902830) (lf 10066591766) (lf 16040902830) (lf 16040902830))) (node (node (lf 26939175837705) (lf 107214061568046) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 810742498443296812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972287513) (lf 6051207670890045292552) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693418338057388088) (lf 140750642249760) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 18143619768329) (lf 8264916043329066860560) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056381) (lf 828747552714588168) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517664) (lf 9395503116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227943) (lf 972878680487821360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 8707836089169320017990) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 94568603549726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 118757658394656) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 9002686729286012026900) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217707533) (lf 13423370312) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 704590) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 16846094424) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1107967979624464406) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1008906383028650038) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 819750797209681966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761883) (lf 1044909887320227848) (lf 761883) (lf 761883)) (node (lf 210014640652382) (lf 1099005860212703264) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84628054252200188107210772) (lf 918813496337596432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548469) (lf 85221546655756) (lf 1548469) (lf 1548469)) (node (lf 106994141370981130044981282) (lf 118756651761676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 15972810800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 135254426697816) (lf 4765048839)) (node (lf 15637880999) (lf 112161729380396) (lf 15637880999) (lf 15637880999)) (node (lf 119310502125705) (lf 140748495478820) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 9932505108) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (node (lf 1369121227842879504) (lf 8264916051025648255006) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134704738771141) (lf 1099005862830047336) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980596) (lf 8781623039076013375510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087250813074) (lf 13087146070) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925142) (lf 9298059832039456702516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 7305793433487435923464) (lf 1728667) (lf 1728667)) (node (lf 3383707) (lf 118758262374436) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 1098963530625744908) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 9076473702282449567758) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 108863999754296) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 108864805060676) (lf 1204357)) (node (lf 53328528793617) (lf 7379481339386699038744) (lf 53328528793617) (lf 53328528793617)) (node (lf 46734412161093) (lf 698140415546802196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 9076626824669780443150) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205143287027277828) (lf 810737552788455440) (lf 9076897081329353392216) (lf 9740205143287027277828)) (node (lf 8633859947400709554314) (lf 12080234548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153036) (lf 12349300792) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211051) (lf 1153049057888632852) (lf 7584211051) (lf 7584211051))) (node (node (lf 783705509597364358) (lf 1008900885470511148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 1008893185466564638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 5534689829625983565832) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913369) (lf 393248) (lf 7986913369) (lf 7986913369))) (node (node (lf 100615985488007) (lf 116557896908816) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 9298113886230101524552) (lf 516157) (lf 516157)) (node (lf 794719) (lf 17180983304) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 130853024677926) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 8781623064364780814404) (lf 2483101701)) (node (lf 10773348927599370608674) (lf 900803494129762328) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172895966150788) (lf 891797948437413910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 8707908115977032499214) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379382255801213173892) (lf 10940039198) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 116561655005256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 140750642962500) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913457) (lf 1071939182068498454) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79724123619464) (lf 954862087988478004) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 8264961094718503436332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 7305586267904576503816) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 1098987168514752544) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346057) (lf 7379481334988652527632) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056383) (lf 9127026696) (lf 2056383) (lf 2056383)) (node (lf 141302345490649) (lf 90169349013516) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 1107986671322202160) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 1153040265150922822) (lf 13221666949)) (node (lf 11745419399) (lf 109961766567966) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745223) (lf 747687708499165220) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 882786895388737556) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 14228414548) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 14227783764) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 16846258284) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 8781478923887937257494) (lf 2007157) (lf 2007157))) (node (node (lf 46732801122323) (lf 918844288233209928) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669491) (lf 9298059828740921819182) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765570287955020955674) (lf 7305658325498614562824) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1720439936224313406) (lf 140753863868448) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 119307280507029) (lf 1134986279256702992) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091061) (lf 85221546786828) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 134149814779916) (lf 1876163) (lf 1876163)) (node (lf 3309881) (lf 1044953867785797680) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 134155988795496) (lf 13355786375)) (node (lf 15637717129) (lf 123156845821996) (lf 15637717129) (lf 15637717129)) (node (lf 128106595131529) (lf 891803996086911014) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 8707691946493453205524) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43433863553039) (lf 819744752982736926) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 783713201815928862) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1130537662727225452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 9076897045045469675542) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 6420151563962208682000) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 9298077846437966217268) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 134151425392676) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 138548666662936) (lf 1269907) (lf 1269907)) (node (lf 17248526521) (lf 698139315632504846) (lf 17248526521) (lf 17248526521)) (node (lf 7047258149) (lf 1062927584633028622) (lf 7047258149) (lf 7047258149)) (node (lf 3293511) (lf 127555697705016) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 8781541999571487998020) (lf 1204359)) (node (lf 10625756950164884619280) (lf 783709905562746904) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681115941660810297348) (lf 882790749048438804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 8781541969884674048014) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 107212048302096) (lf 1153055660864077932) (lf 10268778631)) (node (lf 59926672416805) (lf 12080513076) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 140754334187576) (lf 130306960629957) (lf 130306960629957)) (node (lf 61030076637231) (lf 9076870022348193775636) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1187857) (lf 1135014320024813612) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 7527055302971760164908) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288983) (lf 7305577260705321746440) (lf 6510288983) (lf 6510288983)) (node (lf 7986683961) (lf 972878680487821344) (lf 7986683961) (lf 7986683961))) (node (node (lf 819738705199775878) (lf 138548129792016) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516147) (lf 1135023662652325972) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 1153040260990173192) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 1153049059096592422) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 118760544075846) (lf 4630618117)) (node (lf 11611185285) (lf 1008889885857792024) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 1044920335768289302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 9076870019049658892302) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 13087637548) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 138551887888456) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879339913230) (lf 972886381565771846) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171696) (lf 747680004737122326) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 9731948680) (lf 1008905283517022260) (lf 9731948680) (lf 9731948680)) (node (lf 31339772698647) (lf 8265096202707324796972) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622395033) (lf 9002686722688942260232) (lf 123709622395033) (lf 123709622395033)) (node (lf 1711436585126035516) (lf 15838576672) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 48930482233365) (lf 783705507516235792) (lf 48930482233365) (lf 48930482233365)) (node (lf 1400987) (lf 1130531058946473992) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 9395634188) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522863) (lf 1107993268392067120) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 9076870049835984470086) (lf 1543577607)) (node (lf 15503515783) (lf 10603905054) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 1130512369127571492) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 1062930883167911956) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 704579) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 15033172054) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632852) (lf 16846323828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 108861718052886) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981059645083369476) (lf 13086933070) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 95665028448302) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 9127198728) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 1062939679261065252) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 86871619387416) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 10403020812) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 9002983962463372509196) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 140753058463792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 134156257230956) (lf 11208417415)) (node (lf 127554490237064) (lf 100067235512366) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044945627757707400) (lf 1071947981182058534) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900154029) (lf 9076689878363098628116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 81604190059559036492267526) (lf 107212987826206) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 8264952079822667284510) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 1130538762373087342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974935) (lf 11006148640) (lf 974935) (lf 974935))) (node (node (lf 30238650327059) (lf 684626313432203280) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825639449) (lf 900819986267308086) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 7969885227341442498568) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 9003074047650059616292) (lf 3195149) (lf 3195149))) (node (node (lf 34636831121423) (lf 7526983234382605828120) (lf 34636831121423) (lf 34636831121423)) (node (lf 17181425852) (lf 747682759824424974) (lf 17181425852) (lf 17181425852)) (node (lf 7852564549) (lf 90169483231246) (lf 7852564549) (lf 7852564549)) (node (lf 3457357) (lf 135252279214136) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 9076770962947600744504) (lf 548869)) (node (lf 855771350710796430) (lf 6420241640352802766872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614467) (lf 10403037198) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 9529851918) (lf 15638241477) (lf 15638241477))) (node (node (lf 40133852209159) (lf 734170311808974864) (lf 17181818990) (lf 40133852209159)) (node (lf 3154468875) (lf 11677646894) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 2056240) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598604) (lf 134150351650836) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87420906365063) (lf 819749701120606252) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 140753998405750) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577872102) (lf 11140382752) (lf 16577872102) (lf 16577872102))) (node (node (lf 84023517546408279781031942) (lf 94567664025616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515703) (lf 1008906378532208694) (lf 1515703) (lf 1515703)) (node (lf 16980386013) (lf 1153030365385375752) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 101166210285606) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3408225) (lf 129755526299716) (lf 1597579)) (node (lf 1351843) (lf 810731501582188568) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 140747891441684) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 129751902421006) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268778629) (lf 878296495538143256) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307602444) (lf 116560447045686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990904631520952460) (lf 972885282054144068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407344877742) (lf 828744798566613014) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175854089) (lf 107214061289518) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 7822230229749414133804) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 9002677715489687502856) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862825560) (lf 972885277557686304) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 13745439023113) (lf 6420241635954756255760) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 85221278220296) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 82472767504396) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 1153056755678101542) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 135253218738246) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 83570400608280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 107762541953056) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161893) (lf 82473304375316) (lf 7584161893) (lf 7584161893))) (node (node (lf 7453250302387237781643) (lf 12215148598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 13691125836) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 1107994370387132486) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103080490516530) (lf 891795194289455126) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12013707411) (lf 100066497511478) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 819750794927980590) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 891787497707929608) (lf 778333) (lf 778333)) (node (lf 9445872513900345000124) (lf 1071975465952673824) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48930482233353) (lf 7379517363785671557136) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094074925) (lf 698136016963354636) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 8707691942095406694412) (lf 827427) (lf 827427)) (node (lf 3391797) (lf 14496235568) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 129756868477016) (lf 4764852231)) (node (lf 11208532105) (lf 98967589650476) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147973) (lf 1062939682415673380) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712141) (lf 9002749779680795328532) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918828891648401546) (lf 917571) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62125695688749) (lf 16912449648) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510599237829) (lf 140751985139800) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664330421) (lf 130851950936086) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283269) (lf 116561319690324) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 7969822176946659196936) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 107763145932836) (lf 3449251) (lf 3449251))) (node (node (lf 972878684850667668) (lf 109961363914776) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564855) (lf 1130533258238197772) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 7305586271203111387150) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 140753863868464) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 9003074058645175894072) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 774702706307989528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 1071941932995690510) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 7969822180245194080270) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205138888510980100) (lf 774708755769425936) (lf 9003056061838852423768) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 100067638165556) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 135250333057072) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 9002983966861419020308) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911367) (lf 107213927071788) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 954849988193189918) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 7969624018563054534664) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577773750) (lf 1107976775717404704) (lf 16577773750) (lf 16577773750))) (node (node (lf 100615985504407) (lf 109960827043856) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 1008916274136858696) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 130851011411976) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 118758396592166) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3514795) (lf 17181474884) (lf 1089541)) (node (lf 1351717) (lf 8264961083723387158552) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 747682760361295894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 17181032462) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187435657) (lf 107212584960024) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 138550679928886) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 1071964473856475204) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407344877742) (lf 972859988789952534) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26940249612301) (lf 1135002774548742190) (lf 26940249612301) (lf 26940249612301)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 6124994647185017716744) (lf 5973385241) (lf 5973385241)) (node (lf 2072827) (lf 13288128544) (lf 2072827) (lf 2072827))) (node (node (lf 31338296188951) (lf 774698308261478416) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564851) (lf 882790748243132424) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348640) (lf 1062926485121400844) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260711) (lf 1044936275599491120) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 8781623065464292442182) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 95668115193886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 127553751547936) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 738671705165398036) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 13691805772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 15033172046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 15570526312) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 7305739397988488773654) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 100066497790006) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 900815588220796974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778315) (lf 1062924286098145288) (lf 778315) (lf 778315)) (node (lf 210014640652350) (lf 1099008059235991584) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84628054252200188107210760) (lf 9298077826646756917264) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548461) (lf 738675560435449868) (lf 1548461) (lf 1548461)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 16375513136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 17181638744) (lf 9597689991)) (node (lf 15637733513) (lf 11543363628) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147913) (lf 140754334023716) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 1062930883168043028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17043571204107) (lf 16913031292) (lf 17043571204107) (lf 17043571204107)) (node (lf 11216124826914795126800) (lf 774706004842872862) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 1108013062084804712) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513849524) (lf 9002983967960930648086) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7822230218758660702340) (lf 138551552344176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 918833285802065972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 107761266884616) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 127554355527716) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 10201251864) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 1130537656284774412) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 747675606019473422) (lf 7315726437) (lf 7315726437)) (node (lf 3211591) (lf 7969885253729721565240) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 7969885260326791331908) (lf 1335429)) (node (lf 53328528744465) (lf 783709903281045528) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926681115943860034904130) (lf 85222083526676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 107761669537806) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432583) (lf 819744752043212816) (lf 9076870068527682142312) (lf 84122371432583)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1071957876786708536) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211023) (lf 9003074038853966594068) (lf 7584211023) (lf 7584211023))) (node (node (lf 783713206245908618) (lf 94568939651116) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568007182266614972436) (lf 9298167906335885885470) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5973401685) (lf 666607513789169672) (lf 5973401685) (lf 5973401685)) (node (lf 7986913337) (lf 129749620228128) (lf 7986913337) (lf 7986913337))) (node (node (lf 6715326495144419672198) (lf 9664380944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 1008916274136924232) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 8560262102494514708488) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 134151559610406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 9076770969544670511172) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 918817892639277080) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 10403102742) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 8781695092272004923406) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674252) (lf 13422477384) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879339946054) (lf 140754334285892) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129722695729) (lf 1107967979624333334) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724123619464) (lf 954870335466537012) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 9298077842039919706156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493385) (lf 82472499068936) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711436585663037532) (lf 1107994367903711264) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 48932092846103) (lf 783705505234534416) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 10402988040) (lf 1466539) (lf 1466539)) (node (lf 141302345474265) (lf 9002749775282748817420) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359023) (lf 891820483057057840) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 9076843028238220197958) (lf 13221798021)) (node (lf 15503581351) (lf 112160789856286) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 828752501791981604) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 891794094777696276) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787531) (lf 14227767363) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 123159530176596) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132995510293) (lf 15973179502) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679221) (lf 9076626829067826954262) (lf 7852679221) (lf 7852679221))) (node (node (lf 46732801155093) (lf 109964249923656) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 8265060175009817395246) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 91268592222216) (lf 1827037) (lf 1827037)) (node (lf 17249050849) (lf 91270471270436) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462601) (lf 9298113855443775946768) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 828747552983023628) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 135249326424076) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 1071975465952673840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 135255500439656) (lf 10134610055)) (node (lf 15637880969) (lf 11543642156) (lf 15637880969) (lf 15637880969)) (node (lf 128107668906121) (lf 11141341222) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016824868412175078228012) (lf 107762072190996) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 25840603750411) (lf 878301993499017246) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 8264925058224903012382) (lf 3691421747) (lf 3691421747)) (node (lf 8117540287063797563540) (lf 1099009161364930670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974963) (lf 1153056754604359702) (lf 974963) (lf 974963))) (node (node (lf 30238650343447) (lf 6641512492847125954576) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 1008905279020580916) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 8781532959386884407304) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 135250937036836) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 6420178589958019465240) (lf 1269899) (lf 1269899)) (node (lf 12752224440) (lf 698140415144149006) (lf 12752224440) (lf 12752224440)) (node (lf 7852630117) (lf 1071934784021987342) (lf 7852630117) (lf 7852630117)) (node (lf 3342663) (lf 129754720993336) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 9076689904751377694788) (lf 1335431)) (node (lf 303139) (lf 9297942723055982067736) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 891797948303196180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 9076689875064563744782) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 10939990040) (lf 9076897093423981297774) (lf 13490004103)) (node (lf 59926672416781) (lf 138550545711156) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 891820488761327684) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 9076897043945958047764) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 810743601377476654) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 783720898397323308) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 81372987424776) (lf 53332287348761) (lf 53332287348761)) (node (lf 7852597337) (lf 1062950674377408544) (lf 7852597337) (lf 7852597337))) (node (node (lf 819742003801809030) (lf 6420178585559972954128) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 516123) (lf 698134917183275016) (lf 516123) (lf 516123)) (node (lf 778319) (lf 8781695088973470040072) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 8781713119864653971494) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 127556637229126) (lf 2483200005)) (node (lf 15369347237) (lf 83570400542744) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 90170355646496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1153056754067488782) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 13690847308) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1044943975603830854) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 7305658333195195957270) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 9731932296) (lf 98966986162228) (lf 9731932296) (lf 9731932296)) (node (lf 65424767508519) (lf 1008900880974135340) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866671304) (lf 9076473698983914684424) (lf 123159866671304) (lf 123159866671304)) (node (lf 14020088509751603462204) (lf 15972810784) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 31337759285257) (lf 7379508356586416799760) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 1071941932593037320) (lf 2056363) (lf 2056363)) (node (lf 140752589668568) (lf 1098955282677366796) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178801) (lf 13288128560) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 9076897071433748742214) (lf 2617319431)) (node (lf 100617059360903) (lf 123155906297886) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 11006148635) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 1098959680723746836) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 1597526) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071952929991475342) (lf 917590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530437) (lf 16510050422) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 9002902903167637831702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235091) (lf 10939662414) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 1008901980485763118) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 972852292208689160) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 1098968476816900132) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 94568200896536) (lf 119307280490633) (lf 119307280490633)) (node (lf 516151) (lf 16845471756) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 9076770938758344933388) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 1099008059235991600) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 135255768875116) (lf 13355901063)) (node (lf 127555698213000) (lf 109962840309806) (lf 127555698213000) (lf 127555698213000)) (node (lf 8560262138234951729288) (lf 1107976778201088038) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590605) (lf 1153030366190682132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370723237347941498886) (lf 1134996726899245086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282388627) (lf 7379517371482252951582) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 140753461534830) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974903) (lf 1062939679260966944) (lf 974903) (lf 974903))) (node (node (lf 47832447049751) (lf 7822104113566684741648) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405154423445291032) (lf 900819986804178998) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8389369941) (lf 8560181037701221892104) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 1153055656032239652) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550798358) (lf 711652309242986520) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17181425848) (lf 85221681004558) (lf 17181425848) (lf 17181425848)) (node (lf 7852564517) (lf 747675606690611214) (lf 7852564517) (lf 7852564517)) (node (lf 3490125) (lf 17181376568) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p33453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc1f88262a42f0fb41b45215828a0662909c5cf0ba21a9a908c60d09421a42907c7dd10814836306911aa413482483a90650e463fd2905c61d0c3e3e2a11bc21f00760a8411b5209a41241ac3908ff2a4131c9438f8ffaa3d347a46d1812f1c0d481e05e8114a40b02f40885203817a0392387c6c90de11c2e38585db0e1d48067e58fcd0d623f228ffc6850eb143960f990e50ae547f611491fb8c7a098a8fcc3e9228147de1d882b2a3eb102c2c18585086947c61fe83eb0b83460c8f845bf8b82155c2df47db91060e8c3ef87daa3e70d2c43e87cf90c61f3a8f8c9f10422297a8f7c5cf0d4d47b61f486a6a3d716942dc51e9825204846de51e7817a038a8f2c1f701c546be05e81129fab46bc7e4431b863605a27d6cfad1fa9478e115828d005947868db8092a37701848dd51dfa15e0e4c0b451dd8c5a1a928edc33f049d47661f483f6a3af007c2f551d58c56474e202843ca027404c390871f200d404e809872521294006202806d087d216642588588e2b1c5c38a9000a3a30eac1de82b0a39f08a431c85eaa39b093c8e5c6ad0edd47260a684ca93af275c4e286d91385275e36d86dd13ad471e26f91aca38b023c3cfc79f238721ac3b847c390b61f0a8e0c64b049a1ab441c51bf90d21efa8dec12f1ba921de8d48877011d46ee202843d2373023c8dbc7ed10ef21a43b7480b90ee21e440551b5803a008c08951b38e2633828d8c3e905160b6a407c863101d46be7e787131fa146b62058473009610ca8d5c5eb0e621b342b951a9880a08843d487ed049e1c0421f486f88e219423b2c86f0eca209c2d651a790e6218639587678ece21828d2c4030835468e43487eca343157c2b884a6a33f087c11b519d80e202d2721c12b026236f25d2c1b9035a0714721498185b61aa24bcc98112f205fc4b94ba3a33a2e940d28ba2a33b06e40d68c14a33718b432851999b5a048c6f951978dce1d1a075c14502d5039e073801301d543661f790d8a32b162421084a6a32707bc1ee817703fd46460f783e101f608028c7c6e50dc617aa8c6c6fd0e99462e1e586730e79082e0f9820aa313160433690c2a30f14348948792a30b27cc1088a60a307085c10a89dc8e9316343a444018d2e421a0b9c72f0e8e1d24364860b0bd505b60b6801502e50ffe20083a507fd460602a842e8ec3003c3b0875ea2ff1984247517d80fe44f28bdc5af22f31d4c7edd0b910491e3e431878e9fab3f547d7871d1fb53eb68bc8fad0e363f628bcc7250e323ed28bbc607085945d62fa8236a2e704b40958f14a2e318ec364835d0e190c0618083c2a2df16242554e3985f20daa718ce311fe63fd438c8ffc9c6338c4832871d20ed38c6392871b20d9385601181989c2305140ce4e0f9c1e38e471987251c29383e7088e310e36383a708c71d0e3238428b6c40b044e015c016516b88ce4582608c28b056121264348848981f30446078572a2d3185402b8430a2cf208c3f4516590d61e7a8b1c6c90e19458631891588f4f051c1e147638ec61e9a063c1f7018d457e0668a76a2bb38648adc40d088945662068446a2af18dc31f82dca29f10348a75147847a00b23c8d1470f21455634982e0a2a70b4c1e150d38ed21e52402d0d31009454632d86a4a29f18fc223514d8452098a8a5c14b032d45260a28196a28f21e4412514582be058c01651438bc21bb28a0c28b05c144fe2c484f6a27b18ec225c40d089544ee89685aea273103489bc63f08951dfe42d877ea26b0f441fe480190f220023c3c84b0f0d211642d8844a2671b2437551318b0a129a897c72f0e911f9643587e28017002c00085f90cea106c422885b0fc9204643c88108ed31da440247b590e21ed2896d0c1104d44ae408887910d920664178818a2531d9c40a51278fd2208c3d251258b1a12b2891c3cf21e544863f1886b1075447e0f981f70225447636d83c90e75446e32d8688909f213c35e511985160b7288bc62f0ca144561c38f10a227181437685db0ca144462e78708a21f176c2f086a4a21b173c2e886a4a217167c86451098c6a1c22883c6bf109f21dc43c884e90a71da44295105a17221b2881c59f22031a5c3a650ff879e0fda87ec3cf21f70e4c1fb50f9871e42b287bc397069543d6115822d078543ce14582b6a1e31ea443487e0a1df12342b950ed87520b72875c72f07ae1a143a550e984760f4c15850e7821e0832872c14d04151f1e43887c6a1c7103c2088572a1c3130428650df80fe111a3b6c3cb0cde1af442788510eda1d94400886f0e7a151c85849c9939203ec4d050dd85ee0d2a86dc16503d543660f9818f0415435e30286508f7b1e74356c8690f511aae35585d90d59046607990bc822f045c00d81188ed71dac3de50d58d321bfc3a748318d2e167c37f874c8ebb1d7441885cca1a7215443f50d18ea6433e166887f0f7321543dc50cd8d32432e2d18752a1931a5c3a947b7859a213c43c87b6a18f051401650c583e60832861c6bd0e7a2144860c87110dd42fe43c8790a17b16840f7869707ca1d4c10090bb91021e5e4178796a17321e443b50b787ee42d61d3836aa16721dc43f876d0ed221b4402873d2163152c25d50af871a42b61e683f6a1570f4c15950a99ba236f43598dd2a14f164c2d750a5816607aa2d9c48b094916c62d985470b61428e33183bd0ae5) (ReplayFast.packedGroup 6 0x3db2952c06125163db4949808f0eea1dbc41188690f624a947ab862b0cb246a419c927ca54b01849458f6d2526023c3ba88230f8a1f543bb87dd0fee1dc443587e3080a180c1148633254a0ce413182bb1eb60bb414b886f1ece106c248868b0bc2196c7b98623087e1c043868f76a54b18cc94984050c0621bc7b3841d0836133424892a51eee1c5c7ba8f790e82497692e8686a54b18cc9498405254e4a940d181b3037e3ae47088e62a54b1014301886f1ece107426692a4a54f4a4c301863310de3d9c20e84cd06ce3ae40d992a59ef24a8c7ba86dd06fd4a8e36487410dd54a8638683671d710b4e7b7928905a51c3e201870ea3c318c420691e1011d1c3e01b841d24ae134c3878f750652398a94fc26d1ec14a6614983c2889318c420684490e1a119c3648f6725323dd294ecf672537119c22351c3a3861f8a94cc03724ad1c3e01b841d24ae13347ba86050e1d4786224803723c14a26318844aa3c3119c7b34779844218a41a3824e8daf18c4206846b088d189e0fd8efc85a73dc47b78f69080a01848f09293011e1ddc3ba87dd10461fdc3d882d3067219647ab86271ec20d6c1ac8f7724863ae2313cf6f00c24a4c047877510461ec416983390cb23d5c94480611ede4a4c04787770fba1fdc20286271d72490c0d9877510461ec416983390cb23d5c3ea877110d61f8c4198f771ede18cc19c840504a61de436b92919eea221636487068daf0dfc36e830f0dae107473185cd1ece4a5c4428607250b0154948462780c24a4c047877510461ec416983390cb23d5c3bb87dd0fee101494a8f770c4e1bf421f47798ca61954381c6a91ee51966110862b049d0b4e0309293011e1ddc3ee87f7080a02141698eb90caf490c93e42d38eea208c3e2877110d61f8c3b7886905a63d840ed86570e064a1232bc77510461ec43bb87dd0fee1dc4435875f1066101462f862f252a3d5c386819d044218ac8ea86c3004605042e6843f049a3d6c00786550cae19642cc82bb057e37f425d8115100604fc43880c90ef202ea169c4050e163ddc31391a90e2e3d5c7ba86050c6608a47ad826305760bc417686710ca20b4c20d8f66a52f1334277841d1ecd03e60c0800f03f202dc07c811b1bf94a561b3870aa52700bc01b803325251c0e7bb862b044210143b887770eea21ac3ee882310661fdc3d8843f049e093438182bb0b9a194c32a8f730c5a1aba949ce631ece13bc2058607252311c421951cd844206cc19e91cd01254a3e0e28efca3c33da47b88f6d25163d848f0928584da3d5a8f0cf6d1ed20184202862b24ce47849458f6106ba18bc0309265250a024a946c2bf04994a2e030840503961c7439180931eee3dd43bb87750c5e1b243ee88230fee1ec49438f570e1a0d9c75c8503087e4a263118f7304a61aaa943c2210c56093c19c870ca3c33ae428181b523c210fa942c62b044210143b8877510d6208c41987b1049a0aec94252679ed23db40308f7724fe1fb4434876f24cd4a1638685e10d861aa42e686551ee54a0e15d84b50e223dca940c04d01d549fe20286270a0210fa93ec70b1eed49ee00880210c2213b4219527989de05aa93bc7e50fdd49d6008801d24e713c4194816ea4e3208c3d8526f8ac61292936c22108a2100c32586b11ee649b43d587b310d61f7441987e30fee106c92186671eee173431a86c30e0d49b6110824f2492093419c8f7705761c42935c2210c56115c2028dfd1dfa071c09280930eee1dd43ee88230fee1ec48e9843f049a12d428082bb1ee63ddc388c6350e22001e2f086ae800b01f47ab807f1ed218ac03b8dfd000600040028007057e48dc12681f90f661f743fb843f0a02066c1ae8f76a4d300dc7b384711eda11349319267812649960e38efca4c73bf40988f5aa4c30b04126525f8d1249762f086eaa4b7100c17882ed0d660a5c7b88f790e821a2434685e109221bac2668418a4af100c2fe84d108390b5e12b825308f6120430382d39eb6354c15d844d18c6318423384711ed23db420280610396495c7b986231dfa04c404987770eea1f7441187f70f8a10fc8e982f105da140425a86b3052e3ddc6fe8f711ef21c3416b82d30bc21b3c344874307854966187815aa4af354c7b681cb00c23d6c16c8dfd024e024c3bb87dd0fee354c03084051eda496421f862724ad49667b6850124af3ddc38486c90e463dd292ac081229d494e36486110bd54946201806b08a2142492187f30309493e0d78efca49b184427691aca49706b477e5249868e48e2923c7250e3e3d841948f749eab00d40188db48307101421f81830fe73d543f95245836a140c51a52438c4e142421f5241812248fe4118774a47b18ec1b8c07508910dbe1b783af06e148ee0228133240548e6110922aa46f088415f824d01fa48d63d6923390b61e0a918c0150022065a917c011033148b6110824d23960242915c61f00d2093a914c40d0885489e110814303520cf41279225830a1ebc7aac84b0f190cde03d844686670cdc1d383329e03067c72981c11e39067e0df81cb1cb5066e0cf801d033535467aa8f01062639826a0cd171aa20c4c6a046f3828a05a2377c5830a6e16e2348c6f30ba61bba346c6910ba21a32911c2850599488630a8246a43f0d9c1ae827a8edb0bac3b6521d8cb61a9a90dc0bd01c108362d2820ca433)) (q (ReplayFast.packedGroup 6 0x3bf4364812f02521c346da8dfd067219643d5886b0fc6106424891e6a4e301146da812f1df913fe0358405023a09bc7ab862b067a19643d587b310d61f743c287f7087e140c7b684770a8602d4266802f008e398c0d4814302b111be7b4846f1d723bf40ec8f6d1ec204741378f571eb64a7c09781291eee36d46fe862f017a4a7c7bb872302263dd40c7916288df3d8403581a3080a04741378f571eb60884315833d049e1ecc3d787dd10961fdc3c6843f0a063db40ef8efd1cc604a409781431bfa36d49388180841b02546a98f6f041a111e206863108de111a27dc4fb0ab213fa94fc06d253d2886082802c938f0f3c15849bf9cc63d847ba8333061e2882106c0951aa63dbc13b820c8fd3398c0d28efc8867102c219420d9ed21fa47b0826f1eae083423b8f6d03923bf2444d1e1087d08360d18f611112028c927820d1d723bf40dd81c91cc63db41b080ea9113068c05a837b06fa011c4df89c6841b01b40d1924f1d7208346da8efd037607247318f6d028a222495cc65924670ce40ce4889880a1eac43587e30a864a5c277803d1ecd08360d18c6102663bf40dd81c91cc63db40a28545242a06741f7820c8fd322243f447f181fe48cc3f848898bda3d841378f571eb64ae4326847708ea02cc0588f6d1ece222444385f90bfa1c747b88f751eee1b242f5865b0cbe3dcc160897512f70fa416e47e99ed225ec3f452bb8e2e3dd23f4cdb51ec210141378f5700da4ae4326847708ea193c7b68f670e461c747ba8f791eee1b2495d87e910461ec494352bb807a106c20e8493099a4a8c7b852b9931e02b44f340938c5e024a4dfc9bf05f20f3419652b7a42e0fb41db82da92f725ec7b452ab8e2e3dda4bdc26f255625ec75c5291849a0bc48dfd1bf0f5125ee7b0897b0c9a11dc7b6871d0e464a447bb52b5a2123dca4bdcf6112f607647b6871d0e463ddc7ba862f110925ee7ad8f5712f604cc6fe82bf142a0fa41fb92b387520b6a955cf570c5601b47b08405067a19643d987a90fba21a43fb8799087e140c7b68efd08ee3d5c7b0833d02ea4aac4e392b187ce0da41d383f6a55702b409985451bfa169c0fd821c812b498c04a52a9867a093a2fbc40b00a217da1b0c4ef09e20d847b352a1865213c4378529fa4fe47848edc22123b54a6e32a8674a4e307e48d75269898e15ca933c5dd0bbe00b2932c3530785496e2028347248619648f0d2710fe921de6fe87d5824a3bf23a2c40d0c06014423385f7894210c224fc49f093215ca2e3c60725551716315840506720d7432c8eb90f66140c3ee87f7087d0d9626c8f7484c704c477e40959ede098c04a43618bfa3dd216bc06124fd098e2e385c30bee098c1b082d71eee098c36b8f6d04da1c747b042d78b8617dc13185c705ae0d867ab805f23c10b5e94f82630dae3db40e580010ee221ac3f182290bda17dc1318631081a318c630865108ce3d9c01b85fd1eea1b242f5865f05ae1c241b0836507850b5e2f685c50e8a1bb437583d3099a1a34248841884c7170c7b4806110ee3da416b926700c217dc949808f04c63d5c9548f5a84c717b494d8f5b00c24a4c04782290eea208c3e2877110d61f8c2fb85ed0bfa3dd43ea82630576496c7aad1511ee51f560309293011e1dd441187d50ee221ac3f185f704da3d84949928f067217f47ba85ed0b8a3de43a092650bc21a1c2488419099a3d5434852658e821bb47aac30706fd0b5e7b485f70bda49947b682d71eae4a847b3840b00c217b47ad92a9011e00bc7aa84a124d210c2954c5c70b861dd441187b1049a0aec95452a180c200dc2fe808f25423dd216bd29f04523db47b48061010a0b5a932c0610bee17b42e192932376023c3b887750ede21ac41188690ebe1ec43c492651eae4a1c36492b0a4cb4a7c94985ed24ca4ac67ba85fd253721bc7b352658bda171c2e286c90e1a0ce412983671d7206cc07c81431cc613c49518f788bef3dc42fc8f67081617dc318929a8bef170c7b480610bee21de319862f1eae3ddc933929310ed17de0308f710bf23d9c2fb8f750bda4ac47b692650eee1f743fb927f1eee4a8636492a0a4cb499400052a18b8a170c3bb87750fba208c3fb87b1087e4a1c28192a11ead4ac6205808508e213b42198051027e263a957c86b10661732956ce630d3b06e477e42d3804603a204acf6f05a6025434e44498cb63dca04ac4491eee02547b0826d1eae088402f862923c347843ba88230f62093415d86311eb64aa6160921d1ee54a76110805f23b718a48ed40958dae3db422480938e3a3dda000c09300020252224c6d71eda18c420684491eae017c8f0877110d61f8c9548f610e1e4a72955c4670ca1112694f86d71eda072c955800100ba025475c877106ce21ac3f18448a5571b5c7b691e10ee221ac3f192a98c62180c3918f791eea4a8c32884cd08ce3d9c201803708394a960e98e108d3b3dbc34e82d285af072c04987770fba1fdc952826305ae1942952d27f1eee18cc20283671d72140c21f86231ee6196c12986a8a50b102c942469d9ed201849528f6104da3d5c31592a90cb20ce434e92930e16499a34ec62b04420184954824d0576101404791bb0ee21dbc4358869106646a47bb862f250e178436185cd0d3a1c0a954c061080a1ecc3d487dd10d21fdc3b7843f0126023c29292a7a526) (ReplayFast.packedGroup 6 0xd963038f670bda0d94020841e85db0bb433882f0830f3dbc04a86031ee2181c7b385d70baa09641318d53001a07647ab8f5b000a11343138145008e13fc0c3802d023a04cc3d580b71b6a21ac01e829f09261df406746279ede02543028f750c0e173c2e9800d04b2098c6a98f571ec23d6c002844d2556398c0ec806d0a86151438685a70b060ce427e8659098e1ea40cc886903f21e6477e86270376047410e409584b2098c6a9800d03b23d5c7ad862b00da0884002844d1ede02546fe82bf049a1eb442d878306fe1944316862f1ee612d408081f9033606640a583e706d50dfe08e8123016a01146da409584b2098c6a9800d03b200142268f6f012a051402384ff0ca217742ef802d020648520c3c06d2571025612c82631aa600340ec8f571ec23d6c0368005089a3dbc7318095030e3ddc19f91db0f5221a43cc87bf0fa6189c08e8efd0ca206ec2ed862d06fe3dcc38b830705823de47ba86ed05e21d043598f708c4f02d400980451b6a044c0fc8efd037604bc10c418783b218bc2a185450b061c1c36486cd09f902567318f61249a3dd4199830f1dfa06ec4f1400d84b2098c6a98f571ec23d6c315806d080a00142268f6f1d720cf410687ab0f521eb43d7886b10d2216c42587e30f0a1f4c3c1878d0e1e17b430386050c063d9c7ba8f71012a398c27f811d0fae37f415f8627246e04040068439030d21de14f8493019d1f5e0998efd1b6a06bc01e849306fe1b7420f40958c0a3dd43038f6703520d9402080948e1f09647ab806d1ec23d6c75c820d0f5e212c3c687b30fba1fdc1318d530c561014002844d1ede1c3c7bb836f0a12489c2208e6303be011c27f87d71bfa12d48cd8f728faf0cf4002844d1ede194477e85dd0bbe18b40d78f73030a0b040a08a2114251c3e002844d222e3dba131c08504f109667b7870f1eda096403082628e1f00147b7845704c509667b78f6104b24a547bb870f0c0a4aea3bac4ef25091c3e7b78005089a1c0e31986508b8f21e43eb83a284c709bc6a942599eb63dbc1378eb91ede3d840028d5308a64a4c0d98f670c0e098c045877110d61e1412c9285000a11340f2854284b3133427784ed1cc63dd404ac14324b100167b78095000a171c03d8dfd00ea354c03f8eb901023d5c02c80211eb61c0c7b681b5024e096400083470ee21dd47bb886b10461f8c3d8922d0b861c3c1b08f668e0711ac31884428b8f01fc03a80811aa6016403d8dfd1eae3d8475c81b3067a09647ad43618c62171a12cc221024e0afc00091cb0495001604a8f6f04b209dc002419186c246b47b340059ede025412c8d5310ee3d5c7b4862b03221c0c0028f5aa49f0f4c19a400580ee37f402c8127245a1ea4434876f011e4a4c0028f6ca45b088494647039aa63ae492588771d723da47ab862b080a01643818f6d0a0610fc3f688690ede3d6c6a991cd84c6000250ac1f9022d1c0e6a9929300b202443bb87750fba208c3fb87b100b23ae47b4840524863ddc31788771eae18ac110824d250e3d6c15d85e105821c0a0c8c1a31ed2354c12c8059142a01dc0ed819103a637f477e8f6d1cc60494019808d0eee1f743fb927f24f928567b488771eae354c12c80591d7228549318d531ed218ac2028f6d0a0610fc3f688690ede068c0004a1583464a4c50a809086cb181c30283651ecd285675c84050eee1f743fb92431eee22261c5870a90ef09b412c47d586b61c2a12ccf6904b201cc7ab862b1ec201c475c840500b21f5404e807300de01c475c8f6108ee493c7ab8f611d720cf46fe8a2b1eb60afc95b8a148fab3db4281888884b33d847b480591aa621dc12c8f6d039647347ab922d1d7201dc6fe87d500ee3da47b68d5300b200043ba88230f62196419c926aa45b140c93851cd9aa601e46fe87d51ed2354c43b82591eda4a2c7b042599ec2016412c807d00ee3d5c6fe9293251e18ac9164259a5263d8402c8eb9239a09647ab51cd83664af212ccf611d7206cc949840500b2004400e80791bfa3bf4092808d0ee2096443587e3239a05aa941c6030cb61a2a8e6c361252d112631184b523a50966731814300f237f43198f61080a016400f80210ee21ddc43587dd0fc61e143fb92431eee09642388f67239a133420e815b061e170c2f685f91eea474c7b886c9096a11242f542598c6626fc36482590e1921de7b4805910ee01f403b81911eae3d846a98dfd257e3db494f8f770c5608840d18efd024a00043bb87750fba208c3fb87b123aa4a0c12652bf8c56068c949922da45a0afc7ad5271880a49c243bc8771ed14a9e1f58206a39b398c8e68f750bfa136420e51cd8c0a1b2437886eb0e1a0be41ea832c90ef3ae40d18d531ec2101402c91cd10ee3d5c315820d0f661ea43ee88690fee1dbc21f80910a064a9a8e6ceb91aa63d8402c91cd1eae01e46a981a300021dcc42d879b1bfa3bf40fd8218a57b02448e5820ca39b18ac8e652718c562226444820c90ef01e443b420d867a196204acf6f012a354c223820c89ff077c237c0470169083610680951aa63dbc13b8f6908de3d8427f8eb9023a09bc7ad9271016a11dc23a864d1eda4afc95e52c186721c2a95fc1451eae01b40ce83390cb21ea443487d31dfa07241bf83070de54af67b68f671cc6134c0208f611eae4a7c7bb806d1eb6101408e87231eea))) (q (q (ReplayFast.packedGroup 6 0x88421e40f7800a17cc92d8f770c3a101491c80f70f5649b44358f710fc6182c7bc841d099a4a8a07cce6302ea001407c8f548ca72d947bb443d85821ad48e040f982b23d6c7b68221000a1874202924d1ece17cc02080f9087e1fbc3fa886b104620cc3f1883f083a192c26686b71ef23dc4329860b0e821b0c37540f9844203e432c83390e0249f207cc1591eda49347b38041000a17cc30e8c5f0f561ecc267886b0fba1be441987e31082194c7bc40f78442001430e840502b220ec41c886b10d21d7c3c487a90fda003c0c08251087a03dc15d80f900de37f240fc183102b09ac0ac4183830628aa3fbc7251ed9096e2ca917a83073d840028f6902b2060c2288f67249a207a0c1c5131ec2398c0028f690c3a056462f81831d72076412d8f670be626847ab82210e363ddc26792c1049d133e02084050f561ecc43587dd0fc61fdc20d841d087e10f426b84cf0b32121c2aa88150a1926860c18eb91ec220f60028a21000a190c90f863d2449096e0ac924d08e626fa0c1cf611cc63da40ac883d1eae01cc731814302ea3d840028f690c3a056463089a1107a3d5c7ad8efd04b637f409481fb030614247bb863d142a27ec0588972942b08a490c820684b705647318f61107a3d5c7ad82290286001430e840513ce11cc058825a907b001430e840502b2496c92c87211eee1eac3d98f7510d61f7492687e310823d9c2f9804124da10747b884cd22c63de212dcf670be6010412d883d1eee18f48fd82d91ee61ad4325883b10d61f8c20e84d91aa520f61a0925084b700142f9833904b6094c41e884b0f1a28540c0483d800a187441e87858f0a192a4d0c159016602b47b080051ed2190c7ad827b1b6a4a1477e817518c237f409481fb254e2682942c159016602b4942870b1eee0d042848b7ea50b094c9034db59dfa36d4097898ea4e3209c406c871101949ae358864aa46f101491b4a2b94563db2003c0070e0d1e0611082c70499194e00284030be6106c2e6864b0922194c3338f710c161e02931c40308394986110824ea4b3088430f92a8a4974b0491c5245823e023a913c07d04520d9c8fd415982b23d6a912c0050e42354a8b1c60b25453846002871f1aa7458c7ba4a2ba44a0012426c7191eed05660ac840d000a190c426827c8fa700cc0e0809082b300146a981590a26190c7b48481244e09f403080050c3a11847088e630066070404887d30eee49fc3ee8f77108228aa708c00508c2492c9228eb900fa0d64708524b80c2001430e840508c2068c0e987d31d7248de281843ea44f00140ac92258e4a3d82907c22124c1473627781e10a85207e3908f74902b2054431881ea273187c916513780f6112a86fc5f30c321ad4325415982b23db27b7c12d011d3d567ba8b650e263dda5b2c35d0e1528ae31e835b0f0a458c32585f11ee9288638d8f768f0b001435b86b51eaa3dc232bc0050e421c6c7ba8f770d92150631e870682b30014321827d0cae3ae403e9139000a190c14086571d7209f46a981591ed1086e02a80ea82b305641ac81db00fa28820acc061000a11641ac81db00fa06740cd8141028a07e4731803301221dc43b9886b10b61e143cd8efd026205642a085a7043505662668158944306740a292ac8caf354c92580050c8609f432b8a13881a213604091369087182c3ebc65b0f031d0434346578cae11346a9805d000a190c140827d1ed210143e992430faa3dda3bac777241e192a32bcd53000a190c140827d0eea0ce43c0805d000a101422c86570fa7001422c87ed10d21dbc8e647838d6e192a3bac7810f06398c0a1803300ba001420284590eea02441c8838b0ee21ddc5b2886b0fba1e143fb92431eee18f48b181590dba3dd23c1c1e10eea1e0692a8f688eeb001422c838714551c3e0a181ab03091a768e5808a8c4f18c4271c44d22b1110e03f86d684b3138c2b9400d881a437a002cf6f001a18c42068259000911062c484f886e310341b84259889a110a006c2591aa6003413b8f6e801b3da400682591aa601cc7ab862b00de37f40388eb900b210147b78f61041a1ecc3ee87f70c4e18b43178f731eee12d428484408c4f3d6c7b0800d00b23da412c8d5300e23ae40398f57041a1ecc3ee884d00de37f415f862b1ede1a743018f710c4e12d432a86b30d451a76002844d0ca23dba12cc00d00b23da40028f6f08ae114c7b68f672526025473182590c2e18cc316862f1eae3dcc7bb82211eb60b04049824d1d721ea403b88691bfa1dbc093869d011509660028f6908a609621b2c86b108500367b480051ede00341b28f6d08ae09dc6a946cd90d21e021b2cf6f04ee0d921bfc29f0bf2124c94d43659eb600147b78d5300c2114c9498f67012a398c1b286170c6618b47ab8f7304420b0412687a910d21dbc77e81310372022a049c061034e050c04943659aa63dbc002844d08a63d9c303865085db46fc17742638046046a049c3470a12489432c400d9ed200347b08f6d1ede024c7b68005089e09667b38f6f0c0e1134328418784424a42006c00d1ed103fe2768542812b181c3ba400d84b23d5c315806d04421014002844d1ede3d6c1318d53001a076404a85d50bae180c7b881871bfa0afc1bf824d0f561ea43d6886b10d2216c3f187bf0f060bb41b28e63028a011c01680b701fe12d4313d10d1ee5) (ReplayFast.packedGroup 6 0x384602482b49bfb18048cf912724c536d61e783f707620ada223c075088d354e3c387a2895f1f341a544a98952156c25744eb85b218e48a6425989d60962631c06b246d31861c483f68fe3141c2d6875b104d019e033844905861fc262fc2f90659317614985ea96ff05440164b658dfa28ea581c5d90d0d2bfe1f583fc86a70d4c0ce4a358c6e112a515c58309ed28860db83410a0a28b250ac65b102927ee0b08150937f17f493149a193422c0c0bb8b7e934305ec0bc8afe90f3012c438c607086121be2b185bc90d70fac103486996b205fc5a348638b0a129c42dc5630b7100e60a1803901721d8242bcc5b18ba15ca42ac8410be6010441d87e524c5213628e85331469212e03291389087187c12648418be6192a080c065057e093491a8100907b1e2441bd1e10cb120d6301865090671834218482f886213f2416d10d23351d7e887875e90470fbc410c5a52189207e3169150883b187c20e40078c6a001a40ec7332145206e02d913886ff1acc1bf48158816494a403c06d24b51ffe2029242841b01b4106431b828e0c6a38ac7130e291ff610f9174833f07140cf47fb8e5e465a3fcc59b2319105e303886e840307bc1004235843e08d2119c21f046508e610f82388807100c20b44198806106220fc403083d080e0f7820283ff07bc0ff425184420942125c221049510fe202843e849b088412647df87e2439a05dc7df01751f463ef87d08fef20bc41647f5905e201a3eec82f0ffd1dde3ee87768fe7208c3fa47ef90aa1ff23f6c8550ff11b1e43186c68f93218c3e4475b90e21d6a1d1c87107451fa643887fa8ef721e43bd47cb90f21f2a3cdc85b0f351df6435877c801f21a400746c790ae1b1a2e6c8370b991f6641a85cc8aab20842aa477b903615523adc81d0aa90e8e3ec83a281771dec05d400f8eb6003a3f1c7410c16497a3d9c5e10d11112603384488f5f078493a465980da196216bc45705ad0cde20683368f53089c91042378bf608da3c6c41123911e2603691d48f0b103c8bf47498e5e1d223a5c5a123211d1e20591808e3f0fa487f46f9881645da0a8c1f502a11b4e39886d2852b08ac14a448f881e123a123c227048d10be205842e886b102c21a46638e66198a271c72f0e8d0c16116830489971044265420983e60822107c1f3041d081e0f98206888b1cbc3a54431881610c2216c40b085910f631d800c86ab102c8b4424f8b1a43aa07bc3b707620daa002c0051ed203dc036824f1ead0ae60c4802c800b056415c8071081a00147b6846d0889001615c80050e4a1c6438f8f611eee45c47ba42b982b210f40398eb9057201ac7b4863f22b2001437c8f6102b23ae415c806b1ed211b43fb42b98df2056421e807301ee0d5431f84e2856b0ad41d482b88f07054c0f346f982b209ac21eceb91eae01a407b80050c3e08840ac8783089a11a47b385f30df23d6c20e922b1ee61ecc31b87dd08791be675c8f5700d203dc37c8f6d06720d1c7bb863b1c211e0e03480f70df23db40ac807522b2001431d884c8df301a407b81590ca711b42e2c07522b50d561aa8a2a899f05a401180e086ab056407b80050b8a06447bb861b099e3dcc1aa8f57083a3d6a267c46d00ea106e31b915886ab11b403a914e832311b407cc40d247903de0ac80051ed203e407b845508a23db47b3924d1eea1c8438986531ec103de07c800501ee3d840c88f6d0e32194a0c8cf5b01f203dc7b083551cc617140028f690c3a10140ac81911eee1c4c7bc8f75249a3d9c02084cf1eae10748d48f7310d21f8441c841b0f0612444218f708caf196c34344cf81ee1be20c8c0f71ec22d9407c40f781f205d407b80051ed218740ac8c5f0e4a1c8438d837b1eda3dd42e2924d1ece20f47ab81910cb2133c73140f981ee3ae43f48f5b01ee068c7b4800501f2113422a84510f0a3db207cceb91ed200141278f5724b63ddc32b85ed0be217cc07c8f751ece3db427986c9248e1bc232bcf6924b6195c7bb46f9902a3d822fbc60d0bed17160ac80050be217cc7ba924d1ecd03de7b48159000a03dc7b684550e4a1c647b08f7704d63d5c2e2870a81ef03dc7b48159000a077c37c844d08a21e167b3870f89de150a37cc0f701f23da41278f5703223d841aa8eb924b63ddc7ad8657800a187437c44e78fba1eca1aac15903be011c0028071028a49cc7ba87131eee0d74952419181f2001430e87210e363dd47bb8f7909e21b248b18f7103223ae492c87b30fba210432586b10ebe3dca0c8c0f902b2077c002861d00e205140c8875f10d23dcc41c926a849f056432b826b1ec1064611087a92466093a0c1c48d095506061a883c281f3056400285ed0be6064207bc0051ed2398c0c180f70e323ddc385800508aa1874202833906ba3ae4281870f0fe610fa07bc81f1eae060c7b480051eda03dc22684511ece00140ac924d1eea3de43898f770096102c0f18e6318c631845b28eb902861c2c19c835524721ebc425878d0302150c2a284e709be16d42b981511dfa07ec6fe806f018a00b42f485df0e0d03de0c18f6d103e3d5c7318f6901f203dc75c475f8c6a1c1a07bc0050c3a496c7ad8f7701ee3dd42f886f9883a3dcc31a86f90fba1ecc92546f9800a187421ec8410f0903de92d8f770286001430e8159249a1b247b385f3008203dc19c92b5083b)) (q (ReplayFast.packedGroup 6 0x2af41e88757252e2acc96d8a7f22160a1417380fb219d4d0e2d183cb0cde4d0c43d887d218244a439e8549156e05e429286fd0a194d0e8648ab2a6830f341fd533f8e564a8c3a8533d82fe1d5499dd0bb04054ce63808ef4a2ab03b48aa5337a6660b3299ac9e704262ae2999c7970f754cc612982dca65f054c28981eaa65b18d4353532b8aee149c2d55329871e0ffa993c52709b94c962c0918a892b121c24a5323872207aa990c4c10a2e143298fc6970b3e213a98ec80f09b94c6e0ba850ca633028409f50098b364022630c60b0d0d08fe11f8a5490a30f9c63047e9a4be14322a7c84f0d7a153c3f48850a62f0e1c1fb5315904a42e4989c59525154c4637f872a9017130428b86fd09ba202c3a8530f8b3a42e4986c3e520111e0e0ba8782a61716142dc530581b24c12984d0b9219316841f290c8a60f1a643a9530581aa00b2981c23b04f14c062b184aaa5ff02b40f552fd8c1a10ca97dc5a325154be62bf872b24e61cea97bc56909554bd606e813e8f930bdc3e452f384920d223e4c3c90f914bc61ee859d02fe1c04101834b0f9e1e4a394c6ff0ea24a8c39452ef898e0542974c10905b543de55b90098dfa1d427d7c86d223937ee2d080fb04051f2618a87c9059f21cc39d423f859e4ba41e792ef059e0fdc1f383b1075e0ffc3ac85a307ca43dc55086ff0ea221f43e786bb15220de417b823f0692190c124827f015a263a35dc23b06220af63a082b2847f0f3c55d92ef0e3e0fdc1d883e7154229fc34c85a307ca1bfc3a8887f10a608fc43e87670f9e21ec1d790f70e5a1ca428986d506222a4415e900d0e224022188c23b065d0af60f782f706960d240ba81fb057a07a41d180ad04ea027418882b1240a37ea11fc6bb0cca0acc11d823f15220de47d9919b1f5d4bbe1c990f6a5db0f3c94b52eb84760aca974c21515710b3e87b927521ee0e4c55d871f0b460f9416792db0ea50b3e9748699059d4ba638f8a7e859f1d5c1678abca5cf121c25d4ab190b612aa167c2cf15624b86056813e956321fc3dc887b21820f941e792e1131e03c417482cd05060fdc15b83af0cca4b92167c87b21821c7c1e783f7075e0f9c9738ab101ba22043cb887f0f72168c1f2898f154203c41748203059e0cf43558fb2a5cb1cf439c857f0daa1b6c97252e187324b844c752e78b0219b488e87370daa1b64972cab515224b8e0b28330a5c30ba407882cca5bf1a6442752dd813a0a0296dc6990d2e2d3a925c5d324952da636c86db16d143de87b89e6a5a321d43fb85aaa1ef084c1e790f725a14b4e06e82b6a1ef43dc06e8abb07ca168c969813b01da1d4c4408797040605e455b52d9957a4b5e2bf911ca1ef2ac455c8abb25a6168c1f2875310f621f444090c10f9e1e5c96b83ff07ee1d5c1f38abd15421604336817706f61bfc87b873ca5af0f941ba92d70eae2af42c0866d223a1cf454883971ef22a840bb86ff06954b5e2d183e507fa4a5c1f38a7f154205dc10192d581f62aca969c69715652e3e07d8b8e909f213c3a952d18422263a3f4c7e909294b3e2d290d8a53f1c1417b929ea59b0f4494b527d87e249f2965c51d0b614b261f28751258f42ec10052c58c7648a2402c805096d4b0e2cf92c1890e4ad295fc665056d4af63508752a577176432852b990f64ade860911ca5534aa456852b58ea6201425d51f7a3ee0fda956c57f0db21cea955c6ff21414aa63508a8aa54f441439d52a58e564a8e3b3887c8fbb1f74440529f8fb61d5294bc3e907f94a562909052a5270fa417044e189c215ca948c7050ea14a3e37f817b06954a362cf928b87be4a1e37f8750a50b158427a527d8216208293ac39307fd1dae3b58808a4e71d9c439526d8ce62b9a935c0ad0269497e40c8880a4b71f7443a525985620a3c343525380aa20ca928c60b0dda492e2f08686a48f0f941018751248b05d437a836c9d7f094c16d4d5580fe456a69ac3e707120fea697cebf1a6a01b40358d2e9a6b3afc6aa80691a693afe02e805f00c23afa921c601007548560e89214a47b25f44ba80fb12e548e602d8127011548de0df8f730f3e0002863c077218d48d6315824ca46700ec09691c489d701e4275426380ee098c0d0522b806a04b48e291a8a2e745cc0005225809a03a2910c07b08354866192816ca41f013c09f49bf89b226fa2aac4bb0ed21552119c30b046545c630a9170a3f71ec4226923f011d47862ff8313011647563cf823885a70b4c0b851c9852e04f407351c18d960c128dbc051085d46a62fa803aa32f185402b8434a3230f9c87c478581821e128c6c61d08b200d48c0c5f50ee945fe2f085d10de145ee2fa86190d6a3d9c01d51778062016c922517588ca453a8b8c05708651dd63ba808e82b7056c11c4efd8be615f23a3c4ef0e8d1fbe3008efc8afb498c8d2857d098212543f78554a2d3189490750eb861a43aa89cc07f22c1448630091a4a1d717fc11c4d5385f20db20adcd5302b5439e04791cb0499023602d8449236e0232851c1d923393de61f390ae9eef01943de922c9eeb4694890864a807700ec14d919e9ee7010418582389ee301a419e92609edb03742544f6987d242ba7b3d1651076192a7b0c5610b713d6e02186011dfa0c2c7abc7eb0ec608e27aac06d0c56483a77ec4d324c53ae62268dfc9cc7019415f861f030d) (q (ReplayFast.packedGroup 6 0x240679379180e32e4233922090ef157c1d584450bf600ec3d29167053e00bc1de82b7198a21dc2b8855f082e12b464f8493083e1b6459b4877998a08bc1d5855f077215b465e845d193e015419a8c1f09f20c4c26a8b268f8b17ec01d87a10efe04b414f802f0f8a033c0049233089a18148cd48479972115c66547c58bf600bc9bc80550f8a1134233923300c232e23e2c4910bf600ec3d2923f0df213b46108ccb038245cc91c8457180e488465c4237853e0eac1de82b703ea07dc002916d0abe15c425682368eeb470c047469f83ee07cc16c811a8c7f211c8b391a4846f4de4536400b877a0ecc34f82e105764dfc1d582b703ee07cc005863f005e1dd43598237173e012c0248bd917ca2f3c2fc82ef233e1df68b287c0846f1acc14f82ef0f820d948b2837f046e1df402b804b17511df65d7804918b11dd62b8855f17d22efc14f804b095a32bc24980a31351002e1de83b30d3e0b7417082bb26fe00bc0058be50eea17ec8cf87a10f861df417786b319ad1df61de83b326ea0b82005c3bd07661a7c16e82e126fe0eac15b857103ea157c0fb81f322da12b4005863f823a044a005c05303ee07d48b682bb005e07cc005863f0d661df443b829f05de1f043e28365247e0dfc0458c1d0346069c0df8c3319222c6e1ac923090ef2f642298c508efb1acc0fb81f522da023c3b887730fca1f0c58d463f97d232bc14f84930482094c1328b2516620de464b400b83ee07d48b680090c7e002c00087710ee61f943be87c318ae2fa443b8cae98af1acc58dc2ef053e2f642fc93792349002e02e81f703ea45b40f981a3163606643598655179630cc14f849300152c6e61281bf04ca325a31fc061089a314458d863f19853146226863f17b52c6e359829f05de1f041b2837f193e18fe31f83368eeb00bc2b885670abe15b45f28bcf18d604b4359877505de1f043e28365247e0dfc62c805518322e848b9808b089a018458d4ba183ea07cc0d181bf034e315c6168359032d1a7e9c3869f00092c762cb935696370cdc42b47758c2e18fc3198c5b18ca01842f784590ee91a7e34f8b1d07560ef415b937f270e31443598be503ee07cc11b87a10f86319c58d811b17412c6e34f9387163a04b45f281f703e6046c1d583bd056e207609a89868d3f2c741d583bd056e4dfc9c38c5117ca157c2b385710ada20740178bcf173e17ec8cf879d0d5a1a7c5e9890580be45a234fc6550d662f3c2fd802f233e1e84422867522ca20ec3ce914f17c618cc136937917ae2f3c10f801700320eac1dc80550c0e2f2419685eb06161b0c4828b1b0d3e1d728a7c6190c96113422c914f17b52c761d583bd056e4dfc9c38c5117ca2c745e785fb00961acc32a802f2712467a58ec55f0ae24dfc02584ad07560ef415b938718a21acc32a8be5163a17ec11b93898f4221149bc867498cf0b0c09182ee963b012c0fb81f318b2124c58e82c3014604445fd4c5197ca31ac5f4802f046e1e9491f8c67009601545df8c250ae2159c2af856d03ee07cc62892390236303a628c1b918a1319e5f485710abe12b46338caea70f157c2b881f703ea45b425683ab077a0adc5ee9377270d46fe160862500be0bbc8df824ca70f07dc0fa916d19454dde14f8c67892629b25f2cc6726ee2f92633c29b053e319a9c2d38505860afc63e53858ae2159c2af856d17fa0b04607538383ee07cc08d537f990a334c9bf829f17b94e060fb81f30236447c15d811d21cd472e8e5808ea6ff0eac1de82b726fd4de69bc8bdca6ff07d40fb937d917622f4016537b80c2023a7b3cf670ff94de62498ca2a6ef0a745e75375823a447a9b9c1f703e6000491c811d02262f1a3fdc58b07aa1fea9b8c253071609fa9b7c60d0c1613d29b6c22b04520b6a9b5c32b05c54da6205840f09494d9e2bc8494a6cb16549898fdb0b594d7e14280f526bd4d8e2ed85cf0de14a26241928908f54d861f7818f040d4d7e17283e30d4243429aec3ef032a081a9adc21501e608049acc7910b614d5e10082a78f2216b2152c2a707320a929aad0251b16114c81f53538a62148452253518cba123a9a7c09902794d36260851909b94cee1f2933aa5d30ea41d2825525d10b8e309824685bf0b8c1d882dea31715e4968918aa697032409b534983f61432986c59d26194d1e129836ea687094c07bc0f705b94cf63048246a5e31bf49904b958db61b745ca423f847e2aea972c2f725e143de2c39342a19f15ec88e50b38b460f9407990b297270f443ab8d3496fb0f448974b5587a21d5c1fe4b518b460f94382933c847f433c52a823f14d649d487b8b5116fa1d5c43d90c116aa19bc1e5839307ee0ebc9724b55a5b62d541738b92a5b70e4c8ec4b7da5b60e242d190c925162df298ec43d229e0daa96dd0f723b24b6c86552d5a63a21ca87bc3c507a20f3455e866f15221b6c1f285a30e7221b485c90f6a1970f948654b938b460f9414286990ea621fc3dc82cd01f62e4a5a8cb5107260f445c7c75907fd2d46535839323b24b545a883e105ce0a142d186990ea621fc3dc8b8f05994b562cb91d914fe0f8417382850d321d4c43f87b925aa0b32866c3e1219942ce34b90b322151dae07d82cd0ed612ea9a2c3e921f14d0e3ab912ea66b160439e47db8dfe0bdc3ed8750a19f2aec52a823f13ce0f9499a8a6b2686) (ReplayFast.packedGroup 6 0x21a616384b510d22bd28a3c011008a002a256c1f503ee12b28a1c1f503ee178c2f2802c966f13cc59b415b8bfe0c4c0ad4ce5801e1dba65ec7bd233d329e1de83ab03ee038c073804f05651b3602680e08b9707d40fb8229010200b20bec601008647148cf40fd8ae2157c0fb80e701c20144252400f84421b34356824d049603f42e5817d001d326e3e291589923168c1004c6d8022046a628c5ef0c95313603c811a9877321466b916918ed2fe60f9813f022d2fce644845919052f66291817918752f560fa9278978f168c97d90bb23252f0e3be82ee97571acc176c2c105da45a25cfcbc300162e7c5ea812b02422eac0378bfe973f04c40978129173e01bc5e34bc38016310c5e68123025a2fe40378ba696631ad44ab41679662059c228845b19792cc664f8ca908aa329a0b3c167197d12b62ea85d70059064625a892682cf113c672400b8016059c114823d095a064432d85710abe129c64283bd03ea0eac0fb826b04ce0ac45dd8b31005a2f062ea868a9663001464a83ab0772011c610832d0616299a0c8c00b02ce08a411e8c85166209ac1338bdd1946335c6678c95000a45ec22d8451199632e40c8871b19bd2eee5ee829b00092cc60b3826f0015119e2b885670abe15b45ed829b10ad08f60fa81f70816012c0164233877a0ecc8a14167801607d40fb8233197210340b38227009200b20b3c46717ba321488f8c070246059a119cbdd190a08cc0978c48846708f4119489389fa136446c423d801607d40fb8c4908ce45b465181f30479119e5ee800b190a0ef40fa83ab03ee0ac4002829b01464df211ec2750162333c228823e8467447c0b3cc7717ba002c64283bd03ea0eac1d981f705b6301c15f8893112200b402482b1000a0a6c4d3400b990a0ef41d981f703e6059c5db8cb918a2002c66b823305ba31dc08d82c10272301c25a89b684672edc0b38cb900c22eec6428c5117ba08f466781f503ee08a45988005053609b464a823308ce00b42058ca308a63242233c061178201542298ca284673254610916308ce08ca5e0c29b011e48cc3b8860122ca328c1199172966308f41348cce80172f04256865b047a059c667862d0d522edc65c806117760ef41d98b3105b6002c63b4b31895a08f466783bd07562cc413482b09663180c9418b3123412f0611e8ccf095a11345d64bbb83ea07dc5e7916d1a0d2eb6301919a9663102c31681f503ee08a401684230ca110668e1841882cf08f4667914704da189c0b34245999611746514167990a2eb4628916108d645ac8a3816717e6326c12280010396071462642458ee2459465a924304d231b20b3cbad22c211ac2b8855f22d6129c0fb81f5081a451c114802d005e3214256856d17762f5c5ec8be116621dc43f2925717da1d04122925102ce13da5ddcbad22c211ac8b59147190a328c64a8ccb16621dc48b2924304d200125d6d16108d615c42af916b094e12b48a383bd07562eb45dd8bc30e462f041348741229f0ac43464c47847e311a8a3cbb717ba453c3139146a2e701546105163984206fc64a469d80be1a748b45147990a31448a784ad0c0610342b883bd03ea0eac2af81f722c6129c8b9865b0d160ac41139146a2e700c463b805f011e1dbc356916919ad458e8b5914f847a333a5e9cbd318fa31d45df8bfca2870b749c14d07806200dc5ec4cff87560ecc1fb4cfba2861a2267bd0a726122092648c6012465320630192bb0d15319e3de9168979f00d40188bce8837014c9b542d780c246e416b423d976e08f4633844d08b2106c65c4c67847a07d40fb8c6722da31fe5db845f1945319e11e8c85176e118422f845918a2328c6658bdd19ae001465c86b5053646a43d087c305de0b048ba8c7698af08dc6104c2f823604d211ecbdd0c8607d40fb81f3185e45b411e847d0c2f08fc624423d8ae2157c0fb81f5185e45b425384ad0c1e089c206802d0c2e196c11e4617985e32145db8c5103ee07d48b68cd719461ad430b4c2f990a2edc6288005235245ec3d2923f185e335a420cc9f1866316230bc40d0062185c41f923f18ae45cc11b81a30fc630da30bc8410c2e112a62bc1f503ee089c0168053184130be018917322ee023c0d1805f00ba1f8c617869f17ed31460968bdc986701848c64be580da10725dfc0b90246019e25a8066975f18dc8a84ba9975218e431a8c7e975333ec31e8c7c966f0cac0b84b31806e072c8b993728faf1f5c8a88cf68faf182c5988cfb0fae341a598c60b0d92458c67f8c81164f196c8e7435b86b61c223f1c1f503e60662122c741077a0eac3f18691048a0ac243bc0610396024240ec31311851f160fa81f724cd08f611e868a895b002464244678f3e022a004c00919a508de02e81a7011500261d583bd056e4dfc0048bb717ba0a7c0258237188e04bc0518986846f157c2b8804b095a4dda004c00917b9002e315938080130024096829f010a4dfc1d583bd056e002c9bc8ccf00ae1adc00291a90f421f0c17782bb27062072005c5710abe12ac096829f010a0eac1de82b7027e26a2004c29f00164dfc01783ab077a0adc1dc8237045e17ec3e2800900c248cc2298ca319b6015419a8c210626299a004c7c50c5a04b414f8085005e0eac1de82b7001211344c38139244221da004c5fb00761e9491f87a10efe04b414f923322ee))))) (q (q (q (ReplayFast.packedGroup 6 0x44005806718ee0134027815900a209b46518c21000a32547ad8cca82b3004436b40678022189c007c08519a6003c033844d0bee31fc667406780ce333a040c227009e00b2033c00f010a334c0fb8067005e00dc01a815880cf019c00782d901021a7c20685cb00a2328a040c0590102119a16cc06705b21fcc02c846780f632142338c768fe70b6434fcc7700be321430f938108cf301c09391cb10350b66033840d001e02042e5804d08ce047434f812705b2447c5fa469f823a020488f8bff024a310a16cc69f023a10342e5804f010217cc66b88410c321ad441d883f10aa459491f82d90122447c3f9469f81021a7c6428815824e301a3f1cc1b024e2fd2233c00f00ce10342e5804d1842019c20685cb001e013402785f30fc602040428cd3102a1dc43f2916508ce210434f800523921ff2420ccd721be321240ac40d0b96013402785f30fc60204047800103721fcc34f8cd721be310a3f9c05b180d1f8e008883b107e1f948b2923f24c6023c000805d03460b643f18c1485b32e8411bc1570471019e007808519a607cc0338c8505b200bc01b8035006608dc2508856846f07dc07482af18b2306430685f7086a13bc2404159846e03a4157815885b3021466981f705b2205408e80e301c2119c14b82af0fd61fcc0ac481585b2032466981f71972018404787710fca459423380e9052e1ff4420881488cf1244233485788fa311a16cccd30cb600440268857137e124406d82d90fca119e233823690af013c0268051002203242b885670abe15b414b80d905b21f948b287fd10ae31644208131187d0b6616c81f503e61dc40478091024e068c88f819917ea069c5fb42d983ee07cc030805f00b631d460282d9022126fe027804d00a203240f980e7023a26fc3b8808f0002018402f805d0346327c60f8c5b18ea30d42f992371636324a4dfccd322ca26fc60e8c590bea08e434583130c1632c24dfc7e519a6210460f89bf198a182c345484183da018430e808f23761dbc8d18ba9087d1fce3b187fc80cf003c0338c85023a32e43f98cd68fff004488f47f38c3a334c35a87f3046e4794073802f00a2013c14b8c590bea3d9a3f9c61d00c203240f6803721be20ec41c87e52346474c21f84b309623bf2033c00f03ea07cc3f98229190a019c4208cc30c321ad43ff90df0be620ec41f87e5247e498c0478001099a016402e81a3186a065c1ac8c93037e4a0460f47ff99a607d40fb8c9f0816014401687ff00b24602420c0c919a607b40fb80610c3a46ec04787710ede48fc3f29165234620fc21f8841177e2ea46578a1509421ff45e5c29701d12ea62cc85f3175246925dfc599019207b4028804f195e31ac2f991211753121c2be484199a61ad486f8c33102a01440278840902b08dc0fb80e9055e0012033c22919a607d40fb802f000600dc01a8a150ffe019c40a8079005a102c65147ff8ae2159c2af856d03ee215c3ff8c9e942b07dc65787ff18d520560fb8c030ffe2fea3f9c7f319091ffe25082af01d11fce63b800f19ae017c66981f70d6a45a420e82ed0f6217cc14b923f011e00bc3ebc0e9046f1284651400f846e003c3eac00b077a0ecc03c82dd0fa9003e669865b001608dc03b8079001e32343eb87f3197e31ec61e8807265a33ba3f9c00f046e3234005807700b200445cf87ff0f6248fc3f9808f0002341c018803303462f6c5e58bc917aa18746318be08fff003c11b8c8d0fae334c32d800b00ee01e499687ff18ea30d49248cc68fff002c11b807700f231dc61b880719bd1f5e005807700f2016415d87d7197e31d43ff88428faf002c02c8b9f0fae2f8c63d80310c56439a3ebc00b00b22e7c3eb47ff801601645cf87b1247e023c000803117991f5e5ee8c770062472c42147d5810a2fe211bc00f197208dc007800b00b22e7c66784590c3a28545ee8031011e46ec3b8876f0fca468c603800b00fa12d461b8059003e1ffc3eb82491752334c6518cd719be196c40a8cdb0e421f5464a47d784922ea466980210be646949318491099a1f5c1328bbe8faf2ea466987210fad2efe8a88c96942b28540188bdc942b0ecc1de82db010a002c041845900b22e7c66985710ace157c2b681f3011e1dbc3568a1517fe2ff48b48659181e0ce40cd8bbf182618d490e4bbf811e1dbc35682d723b6302c0ed8c00942b11640058059173e023c3b786ad190a212c63b44678be6469211bc00f001601645cf83bd07662f3c646808f0ee24594233823704aa0b6a233ccbf1906119c3fe8c5a846f002c042827d04ba2e7c02c8bcf001e3234047876f234628545df8bf3186608dc91586b517d12efe90e8cd2942b002c042827d04ba01f45cf8059179e334c0078c8d011e1dbc8d1877122ca007c6448c6517c6303461e924324662efc3ff8ca90bfe33ac6778a1519d9323665c8459199d2fce5fd844918d508de5f98c8317fe32246468619017312d48dd400f8016020403d807f00b200445cf8c8522ee301c226808519a6333c63f8461186e2f7463b92fd199600c405c82bf09de003c610876f046d45de02c808119cb01fc03d8c07186e2f7463b9177006202e415f8ce4a2ef00048bb8bcca2eb44ec39e4c7198ee0afc6034bd397a631c28b9c5b90eb145b602a8bd4826f013409b516b84262b3a5e6cbcd035a2f2a8b1c1330015) (ReplayFast.packedGroup 6 0x1acc31182c30caa1a8a38cd0130e261c6c38c90048c4f07cc3ef439d8c1e0e72190c3210c4d211e1e890f6908711d443c47a980ae1ea2420c3550bee0ac241fc3e50ea1206e1ea81650dce0cc240ac253242d1fbe2cd92908fc7461c0ff47d787620e9415947d58b3a05e40ff47d38b2e16bc12d88250d2642fc8fc80ed04011dd62d68fdb0ea11d2628a90e08e8b0fb475f46d7a18a08fa354c3b7074e4baa34fc5011bd512763428748873b013c1578246869f125c24e8572869b0d3c1ce834c85a701341694627828e470230bc05f1085172e021860124c5170e038814503a206722bec5350a6614945cb408183ea07dc04044b38c164972233c21313310cae1898238848b00448ac41eda4f6456205cc077034100e603b811a801f003c01c8bb6811b01bc8b1403999a600e404680b9013211348a3800b0f8a17dc8ac8cb91946113c66540b9811a07cc0588616811b02e4005914719a615f4046844d23ca12840fb80e1052e124465181678122001205cc09f011b00e4046800b173e0ecc03983bd00de0b6c122807103e626d44dd899f013a2f644ba408da28e00e466981f701c215f42fb8297011a1f1402c807500e600140f681670c5a02e20f6c1f701c20a5c8f284910122328a046ccd3228e17dc2be808d03da02d4195840d0b960e4c13d432ba3ca334c0fb80e1052e12442be803902ce119c6328ca90123180404841eda28e479466981f701c219f414b805900e601bc0f680b8811b334c8a391e503ee038434186508073023401c807508da451c64d42d981ba1a1a09cc0b503c609ea01cc00f176e04e416c8cd303e600e400585f70c2e32e42288ca2807332e40378c0705b204e464283b300e60ef403782db00e201648a38cd303ee07cc01c84b301322e7c2fb80e101c615f4651829709220caa01cc40519a611446518c77186e18348d685f70442212c2778bdd0f5600e461044b3813227244da41398272333a16cc139011a11cc8a38ccf096602c416c457d83ee15f216cccd303ee0b642bec2af01c112ce16c844d0162119e0fb80e30922038414b8ca3065717cc00280918086024216cc09f001509166388c84827302341d583b304ee0fda05cccd303ee038415780051946019c233879c811b003c5db4067808618048cf400f99a6003c04680670c66113441a406799a6003c046844d175a0234033884718ee321466b82c119a602340338cd7077a0ecc16e844d001e021412285f7012a002c5cf8059017204e403b8c3b0f6248fc16c803100662f2216ccc57186d02e60f98117136e301c25a8cb880cf3214033800f19a60ef41d9840d0b9602e4005807f00f60b6c259938518ee021409c83b3077a0b6c5cf83b905b20da44d98c37067a325216cc08502722e7c13991d11776269a05ccc85017204740938c0700f6447a05cc08d089a103403385cb190a0ef40fa83b303ee02e403d922118ee335c01682dd058222fa05cccd3081a019c2e5800f077a0ecc16d84b3011a113466985f7001e0b6489c80b885b300dc65140b9881a019c2e58c8518ee335c34e8c37035a3122046c0b9011a32e20f6c3bd07662602046c1ed00ce003c669840d0b961d142be82d9223e04741958ca3081a172c0fb81f5005a089c0468037011e1dc43f293810b86469424880e9052e05f4002408d811a31ca195c05f18ed0b6620680670b960b6402f805b17f90b661d9840d00ce172c1de82db190a15f48a181ed001e334c3a286310d520caa046c1f718aa0b64046817c8afb07b40078cd30e8a103403385cb190a0ef41d9805900f60b6c19584b38c624872195c815194630ec01b91ca85b3315463980350eea44820f6c0b9190a019c0058b9f00b2008465c85cb19c902e6033800f03ea02e4018803303da341c5e78bc9012a09cc5f08bd7096605c419582d88967003c0f680b9006200cc5e48d07012a2f845e7827317ae13cc16cc72317d907b605c8035000a334c03380b9006e07dc15787d681730b6405c8061190a019c007862703da2054047876f2346301c2248cd683db09a411480c903ea07dc0f98079235e00b408e840b00c2023c3b791a30ee21f940f68cd71946001431191210c0246ec21f8487096615f2313c061077a0ecc0f982dd0d3e045c08e86268d3f301c34f8c7685b3003c31686d6846700848eb40b999a6003c40f8061173e023c3b791a30d5a321400787d5017208cc2e1862317d248cc1348bf2846746ec66b84b5180d02e621b8bd3270a48d2048d1a5224e467a046c4911795019e64280110016013c0268051005e003c03382330fde0b6440d826d107e01843e980b9037e023404888410ede468c5f9408d995e300c093808c81730044005804d005e30943f18bf50c4602e23e9cc971802188c3e9484182b206fc92087a4907f327c60f8c5b180a324c3008127246d206e0078233002207dc0f9811b04da1fce1d591d88fdf003c11986330daf454466942338dae019c669800f103e0044005805118e631d4229802f18fa08cc3118bfd0fa7049c05c46d780ce334c00782d9103e092401780110466301c34fc05f0492049c313c08f0ede119e3568c3a85b300440058051048b328c2298cb880cf0044005800f00ce1b5c026805119463084028824500be013c01782d90ee21f9400287ef19950b663e98cca82b318047b94067801e)) (q (ReplayFast.packedGroup 6 0x48b2162c2f7058948b662a8acea42b0f245db51cb844e08a413d47458e8a1aec54d474590620f3c87d92150e8a472c54489f11eb62aac17b8acf0d42167c3aa887d0f9e0d2c0bd8adca4571a5c5ad521d808a038a87dc3eb21f5485e0bd91cea42b20c41f583cf262d481e17f836ca3930fac620c3cf07f90b1637f82c4968742e480442838dfe0a0a418c83114e92b161d4918690632d0c8e486bb023a2a6c57183c705d631044188ac485070f7c1bc82f703de168c41f89750fb621f407682830f9e4bcc16d48318b1a2aac1ef83791eb62b8c1e892db13e22b3c418931f062a199436a8444a3cb0f441fb50d587d24c5a620c3e917b70f4498b4b43968629d25b1c3e7070e0fe25a1cc4117b60bac5a18b6298fb18c42f54c5ba17226fa620ca7523921aec54d8a8915c60f1c172828507c6316c1c38aab05ee435443d8c410745316e1e88c7c8e8b0f8c1ef8b4a81ef0fb412983870e8a1e5c440883f21961bd434980f68e8b0e1c1f285a3192207fc076817523ca1d125edca5f15122f6c1428c5b15c547f607682daa3cb0edc40a44cf809a133a8f0c4c7098a0c128e4d1c915c9475e1c383fea3a30f6c34c859b253d47263ac91c907fd2186439837d10c142de12983eb216d473e1ef870523e61fba8e5c37d06f228ba8e4c6bb15360dd41c98387239229d267dc60b19f547261e589f11eb62aac56783df0db60c54946435f86be0b6a8e2c2ff078546ee34987f8a37342fc85c8c3d076e30ee1f28c3a862b0bdc43d887d0f8e1f3c3b38315069606ac3954bbf87ba2efa8d7c5cf0dd9468630286eca333009400b80e2a32717d411c518d802205aa8c3c2e105ba01e48d75181803600440725177804e006407051638b460f940ff515587aa1b9c8a3c58b088932461f28c908d770e3435d5143889a215a35dc6bb227f0f348ec51218a9214323cac8530f292c4e0bd81771625447e210913e9eb3182c34448678fa2219a6ddcfb11eb20a846dd5111a1960f942d192c6a1ef183c34450e784ae0b7a870c7050ea942b63999298a02717643444345a1720d1434990ca868b0f740f790bf217232441a280ed0b8e0a0c1705005832a064c016434587be168c41f834503fd2fa63988be89ee7013402783329eb71bfc5554f038022045208fcd5d1c0e047c6de4efda4be142a75fc59b0e0a1fbc28c84c102f61fa261ec5a307ca42fc85c8c3c9bfb0cb4309833097f30a145fc4caf8b3a1464657473f8b0219b439f4deb84f60a04039914c9a0f03c44ba4bcb87ca2f2a676c04702d532c66588af699d722043cb87d498b72fe456746bb95121aec62d4ce580ee065a3e5c87b19850b161ed90b90f960b142e34cdf87c60b3634c82cc99b70fac8564bf98d362fe266bc7010982145c0bf850c999718f43844b4385d20b945a14cc787d643e23f1c59d0fc5153e17483e30d32153a662c59f25692e3e037807305b51aee1e98b8f071a0fdc1c683d3075e0ec435d83fe99870f6c86a4cbf8bba178c3524cb987d60fea658c11916b52e3e1c68b8e995f13043f14ca988a235ea638c3e518e1073e0448535039d327e105807721892f665ec82b099373c0c6f882c71e31325e9038206992b1bfc4ba4c93876e0ac2646c0450169322632486be971b2e345a54c85899615ca623c59d07ca1fbc0bf8c46971b2e346398b0099070f8c8044c7387c231ca63fc07103390d363e7834c98e30a2c16d911901da1a4c6388c9098fb0fac1fb4c7b87d642ba63bc28104f601cc8fe4c75808e0cca639c699040231c685d90ca98d7166c4df4c658a324382631c177069531762d19192958b039c5628a75019a36aa62dca7513662b3a62cc59f159d0b16162874e98af0f5435d4c558b3e4af2628c1db0415311e85d81fe987b20fc92281fe9877432c8aa8c90986f155c9804c35875e0cb2619c733051e0f0a164c343059108062d182008573063415c4c0d981a2d8a612c18925dd308621c84b8983f08ec13d42c587420b141a44c03821e300a297c6d90a5e4be224ad32524b6125260ed0c5017a2f5a60ac6eb06612f3e2c48bce892b160433984949827009c0894c0f8cb60aca18fc3d3076e0c7c1584c0d81e22c52605c48d17ad07360bd81cc980f0edc1d483bd17e92916522817f140530161db83a9065d300e086802c9803082c872819c97ff28bc5c4817916012ff617d802c97f716242108bbb09e92fe63a583e1266d2fde2af857101fa12aa5fad0f518ba0f0a5f9c04f24352fb68cc8f1497d30bf41e14be38816103423c420181e208025f0c5d322212f761e190f5051e17aa5e4c3d317912f6e5ed8b5b01e62bda5edc0f101ea2c225ecc28d02292f5e10590c500ee04525eac05108692f4e011819c979f10842524bcd81860a525e5c0f30b4208025e4c2b306330c641e14495819a12525dfc17f0b3a07fa5ddc56909492ede3369334975b090c1404ba985160aca394c3df0e512e8601f91e09637187c6284a158b264d6a43bc45710ed0b5e22b82d6939315dc99349bf87c64c1a3a4c5910e91119e1088466865717fc19549bb8a6a4d4a4dac109269d26ce2cf935e92eb168c964431187a60c4243cc0431bf90d4e0a58352909b14c442641f180ca48b205dc1f1017520fe2d1883e8fdf0f7c3f748578086448242ac06d24691f7e03892148d470fac4104623896a) (q (ReplayFast.packedGroup 6 0x485e1f5820a9edf01bc05a403180623dba800c62b200118fe249803d0c7e0dfa8fec0430fcd4636186902aa24f00147fd904b862639c2667c3a5074e10f492a836897eb165c2d78fdb107d15a62b4855b09e9216600e918c9033037415a47e7a24e107a392c5330b611b863ab84e28d9b0bdc90b46c385f20e149714575879e2142201c993133615dc4ca93890af6412c2bc85750e4a206422684210d861b3431686ab0c6e18d431c82bb132e1bf483b9047205a3e64323840321e22152366c99b0d2e1b3483485a91e7d1b364cd86970aee26542a485470a96144c29d89970dfa1fe4842887d10fe220438591290ed21fdc1f3850d097616c40ba80ed040e119a361c995084211344cd89930d2e0f44372888b111a1b3433c87410d4a17ac84190290d8613142fe84f5080614ec3f38971132e216437e86e1210a0df438583871ff120664c9899b27121a5c2bb89950aea412c1e886e50e5e222c446898f0a6219249d59065199e41cc355910f07d220642f58bf50cc2196c8fe84ed26e920664cd86970c9241cc31b8819207d4eae4c7899b0d2e19448cd86312086206621c89968e4b4e241e8899b0aee2654445888d209615d45be84e30cf2463c392898f0c9241e431684008e4b412c9c48577132a1fec446888b07a215d42718b7d0cf2463c4c5864d103241e41be872512e214ec83748199ffe4e241e8857509c61b542a4854707260e1c4b8898d0a66265c380817b0e56143440c8864a75318c491453a78dfa265a9d2cfdb0b611b369ba84a90b6615a4246918f09fa093c36651fda712412c1d38575088a19e42bb89950dca223444585eb0d262c9c31a899323fa0f7c1f2898d216e26128fec54b076e0ebc8fe8cc48dcb19fc3728444a747164428e85aca5ab4b5c36f92d4a7430f94101450f8dfa143a9cfc3e30ee942de1c390b699af167466b4beda3d22fb243bc03510ed4c9e1ee932698b3165462c4c2582be309262ac3e318a90cae01f832a89930c0c26442b7877a003c33283ab056d4e7601a80048fa70f943e952478b46491a405c59b10154a7e1ef929e8fb70f7c3ed51758af645d298ec07f26394e6e21389fb005949260fa9248a73322e410988a0a2f316548bc85aca72f0f2c39d53958af623ba1b6c3a506d94e4e00d801101d102fe05f83c29bfb03c46fe53919b260494716535f823e049c0918d0c9b2f006c00880e096ff12845bf4d7da6be37ca6b8d0171ae235f46cb538f875e0e94197538d829205aa901c22724054e2e06183c2a71315ec4ce44678b4e119a4fdc4c713f54e1e26381a0a09715e44c8503188be408a80bd0172062114c825520384560aca6bec4511af9405e22c845f202d3dce7b99202a70b19940075383853a0a6c6e853818be62f929bfc60708654df62bc85771581119e2e084670b4e17044c2446788ce25c29bcc6ff15512c3e28e8527161d4dde9b2898c8eeb16543ba534d9c864d3478a53758b1a1292642c2fb07760bf464250a5872205948525353844e4d4a9b9c0db005927ee17d89faa6d7066c0a8535f9e2a049c6a444e98af615e456444e189d213825eec3d317b94d6e2bd857715b54d5e058813ca6a708a413c534fa07a419422c8d8897ab18342164b7f8c1a2f52153c1dd03ae2dfa0ffc597054e07fa191c0cd14ad0c661918318a69b36b40968d48a6831aa41c8831097fb43d45fe83c2a66f01d409e4c1f8722307a785c2c3057e3c2a99ac5db0b9e1baa6fec3e1163930566fe8c14a65b14cc3964bd380362f4a993c59d02fe080a98fc0ad02794486890911ca613303417b92bb0f994c1e4df9105176d4c06882873c97ff0bdc95d435187860d4416d4a45948a2ffa0acd12702b1184e30986eca5030e1c1c6830484674a0411985eaa5f301dc0cc51f18c1e091a589c7a9048e183c25240b9a3e202e2522cb131489390e7218d0d025e3572781c0131e054bce0098011022547c6011801d022108ce119802702213f8613d8279016619423a2d2750e893ebe0f78a5e8e8b1d147f083d123e10b161628faea583167c34b92c09fc30ffc3a28fe1072617027f0d1c91fc14bae951872c8e531b6c3944fe1a4ea3f828e8c28523a14b261c483fe9fc31d147f085c0a58f05fc8e74fe187d63f8454d92bd871a4d027f0c30715c62b9453a866f05d61b6c7f050e187be4382100c3e30401434e86992e6a3730fb48dc4fe19fce33ec7f04c638cde318a2a8c5ff233d0b161e490b9058a154494551ab8c7646aa605c563181531760ab934c8f2731743c98ceb8f9e33aa95dc285078e0e8a675c6ff1819318e36d8738981b0bdc1bb8c62971b0f946759008962b43045db4309971a303464a8b1485471ed41d1830905454ad688d865b23dd195e8868656893b0f5c24e50a58a76429294cc3d707854a46158865b0c1e1a1a940c025003e044293cc7010a2e1caa933c023003a045292ec3770695496e2c48573093213f20e6c52503991b2e36586ec8da7094c1f6911889931324369525787be4384382817b23e5494683c8721211549263988303078549162ef85e50d4930ee011801501c520c685f90b918751d1641883cf0e8a1aec96d8a9b13e20df49208aab05ee485c56e5241879e435291bc6930e9948d63ac92ec9c131aac704522d87ce4c5a870c59b21c11d163a28a8907c6297c10087971102) (ReplayFast.packedGroup 6 0x339e2c484fc999315e44674cb78a6614744574cb58dfe41fa269c4d31cb5327688290ca98df0e341ff4c53879a24ea614c0ad03c9309e1d78bf092cb103c205868501ba44924b1c5091ddd257605781ea926f1aa418848c58db224da45ec51307f623142c1858b0b1222f47a2493b85f20e0419848d985f20e041f38368917b233c47188ef12c622f44ae918a918b24ec462802b003205ac74548c58816236445084d90376055c7f5838d1189258e8e493ba9277102c796802b003205ac46c84d91cc1224e1f1917887f724ec871889307f6258c62948df9142237c0bc88b892c707cc2de93ba9127102c65a841109ea339c26888d887f724ec87183ab0766224c0f083fa9127102c65a84111126309a49bc6db126d24ee1dd83ad0062258c4b28bc5127600c4637840b196e104461484fd276924ee0188c6f03c23274186893a978b0cd40f0832e92cb2594266802b0032102c65b84d902d630a24b2c031075a0eec0158019178a259449b816b06692f162058cb7006231bc02185fd075a0eec20884fd19d20c1c1978bc5089a3d5c5d94bc5919a1034664840b196e11445e2827719e133a6015801902d124ee2ee85e70e0e342449d4965806231bc0158019060e0c4c0b78c2892c7102c65b841109ea33a42688ce9092a258c4b24d03881e10446818d050ae54f4e7ed85aaa7a31bf47a153bf8b0e1cbc2078411277d4f1e34b869925da249a24ac4951fb31d5c2df4495892a23a25f1c0cd1b5d125647785e30bba1a942ea840f081612548f58be323de129c34480dd0227009c010811311a622e49e8888c97c7178c2ee86a50baa1a1c467866d1fb2234a24ac40d08164f1c23d8be30162178c2ea85850d0e009c90e82771b6a223446788d3092a22f29e8c69701e638a29dfc1f3277d2f8e5f193c6a79f23f4078892ca79b4f344ac867312314f36336866f12154f2e26a8eaea7930bdc963435786ae3f029e3d0171199304e0108c12a78b15d48a65017a02e46ce20691b3278a113c22d903ea78b1034205901508aa40929dcc3d1079a468280bc40b277246cc80b53c3853a019a9e0c29d233d4efe2d28572a77b12d44b053bba732238a7b8c6251ee14ee6206903ca02f408c22890649ae7405c22b846108ba40624b5c44f08aa35ca4a1c96b0dba250a9dac4d9062624da6bfc45b1afd3c9e7938f3108a6352a9d9c8e911de178c2ea88cf0d0e19b483f4c4b87e2431258dc5e30bba10346258f391e5e1a9479f8ecb1e86140458d51ef8b0a4da28eec5b50b6e15ca8d9c44d21ef17742ea86509953117c6544c4b9892312c75b8f449fb31a5c83d4f378a6622ca23fc0b308fd3b2e2ee85e70e0d3ade2db85b521c525762c9859112b9258e28e89628ceb136420f42ed8d6a0bb21abcfd90a123b2a0acc0410c02056420f418186ae060232fc65b0cbe0b82325c5cf0bb21a2a2e4c1f10b9219d22fac5f50c95075e0eb8c7e99eb1b9c3614cc1879619bc2bd873c99674b3c3854cab995632866508f3889ab135475585051e6d135628185011d6d134e2698e5509a2397a269c4d509a63caa4edc5fb13b532ae65581fb1c4a388c22a8e1899573b8c76e84551dc1328679d84551e5d308e2c185b897e30ffc1fb8bef87a21d625f5c65b23de1a1a5d9c04324c51b862c386e09763037409d4baf88d217125c8c05f175518f639991dc8c731ccc1df83b50d4a1aac31c82da896312c43bd435b8e6218f41ad4b1b92da1a5c4ae48398d421a645c8469d9772114c6524615984631e466c8c87189600cc0dc81310d39184e6508bb308a22ec22e0c5c108ce26622f8cbb908b232ea128c2210d8a0d1c2e684e704a110761618b22806300c41328cf2864f1cc41934031806231e21e0c39d027d00c6660803117710c9e31d8706806333cc30993b3276a1ab441c83c108b20c9c6438b1b0f6248fc02f80310e661cbc2f8841d0e262fbc5d78cf4883b4ecc9da86ad10720f0422c805f19e60c9c643841d16361ec491f80310c2a2fc43858635070632ac1ce8bea97e31ccc397907f17e22ebe15790f68c2b1ccc3528cb319f90c9e64393b3276a1ec491f86ad10720f0422c805f00622c6c30a93b319e60e0c193870b2365185666a839d17bd0f069d98cf3044e184c5d7840b0c2a0f028d5c71320fd0f06399856f078215942ae8cbb19ba46ac8d94baf99e6184c9da86ad10724ecc2f88baf08be32925d7c05f190e32ec20e8b1b19b22ebc66a53b799b232ec9108c088c271cc43978612a76b321c02f916919b24ecc30b82bb0d550c9e30a87330e5e0c9c11d8cf517de12843474613864e184a58dc6b716354ece679827319a1342637e8d08a677168c99d49458dfe2512800c33f0dfa20dc8004c7d8e661cc42068c7c966f05140ea819c80af015c59b4b538d2e2d4a9d8c4ed0dd5328622c845f19414ebe37e8b48978b32dc2298bc492971bf44a54ccd999a116c65253ad997611446524cf3875a0ed41fb47378daa199439b4cc1876a09c41d683f699671cc43834cad8b9e1c1a655ccf321be32b25deccc11956114c5de45f18be617c4659519f8c5607c43de80668dc30f4437049db853a467a4e7c1291cc51df614e80670efa0bca4e6c9cf13b619cc4e649cf8ce219bc4e74137808e04da1afc3b706bd4eae34c825a97f303ec5fc5175879619bc8ba53898b4a)))) (q (q (ReplayFast.packedGroup 6 0x3d5c450463f8a6616aa309c6970ff117be1c08d5288933f6c9954411a23a1474968440b880623044748c7311710ece1e892da852b4c4c4a841878af64b4466040e5879a4f745e2403b81ca044c93a8759030e039401d80af027a008401383d125b643ec08d403ba2ee00ea072c0e5052a22840898f5711c50a5608988e301ca4e640c3829502164d5a14ac03b030e03941d985e3004e0a5408988e3081a4e6420a887b21820fac0f9802b0032179c20580b1215e11f40b48bf125020f0c1e283d1277223bc208857b118a1cea20ac8d318aa2302207c4b51be5039601d9177007603940c3844d092232fc2ea840d0042006420580271e4a3cbc79f840f000a091c058838d215e44fc309813c881f047442b80430fc21fac8d18777089237cc099937b1a91061e0c388cc83231bf48424187830e43dc7304187807645dc80b8113015a1512072c40f0816129c4b784a88077102c0728415204e103482081870bde17742f3803b04ee0e1c6c6870908a6251483f403b8816039420a90270c7e00140218601081a41040c38019004e00ec1378d8d1f96114c030923301d2374201dc0e5082a102c813863f000a180465f907b081a41047c9806d0d623f2c16091690f56459401d8dd12476389c16f81908d6309e431fccbf01ca105483d840d2082102c81381870bde175400c824704e609a413a8fcb079a3e4c6c682c108a6476449244158bc62f020c3c5e30baa1a2c07285ef197e1034205904120f6409c838845116623f2a072c8690c7e199465f80e50d6e4802072c8690bde32fc332891d0d62398431f85d5081a0064205802712b224649e688df053e0014123826722aa482c4b38415205240547c48dc900da0b04072811d030d21a62f790f68c7f17bc65f90730816409431f8fc88d6324244aa867112ad18fe48e86650baa0064359895912ae246420a829d12ce00148aa82468bdf178c2ea840d0032102c013844d0d1621a423e88a7000a099c05880e5117a1ac42f790251b9e18fc7e446b1997e374c7e6829f121517be2f78019004e039420686b112b2246444e80cd1b9636f45f28db8917b32fc206840b208241ec81390711f264e047e548a790d232fc45388bd20e6252c48c8697121d252e14e8fc8917b229c65f88bd11be3f32485ccbf081640a400c80271216124c05880e51ba5237e14e86b7123122f6453840d081621a423e86b112320a8414e8dbd1f7e48ec9de8e06914f21a42f185d50d1641c465f907b089a00640138fcb01d245ec6e848698226238c434840b081a11ec13a80050bc61754345844d197e006401380b30162039445e8f372152229c459c2a105363f2a434c86908ee22ca45eccbf0816408c8338fc720d218fc6e648a78a66229a459c88d0032009c074934c8c7f17e431f486988ee4f7c09f461387d6046a1d9c55d0e5e178c2ea868926d20eca24ac3e30d4203d466243fb8062001414e8c868767178c39785d50d1e247466a41138bc6175424a83fb0eae16dc2da81130d1247bc48e8cd319aa438a089c3b3079e32fc24a83fb0b6a16dc0158021004e21a4332800f21c60ed46798113271231445eb911906b20672089c4950042006408988df0c25044e24a8cbf0a7a044c45946138bba1754206840b0ca2184c4664869a7ca47bc653889921c50ece1e7849507f616d42db87570bc617549f280dd0d0e226475b83b310d20fda44cc3bf27ad21a624a83fb0b6a1d5c2db93e501ba21a41c3894a90d317742f3870727650fee24a802b0042009c43483fb079e4bb48e483fd02360ffc1f3813d03c6065c71f43fb87f6161c4ad486987f61614013801901c6161c2c185d50bce1bac24a855711323e9c43448998bba00842f38027079e4bb41fe811507ce2fb438488990dfe4232434c5e30baa1a3c48e88bd21390fee778894b00560fec9df8021034217742f38707259a21a2778c3fb07a22d8a58dc3e716a9237e0f180b487f70fec2f185d5005600842de85a503322c6c3438e3f123a237c7784e3f8bba179c38383cf25da0ff41f38e3e963723a465f85e30baa47bc34493c7210d0fee24a85dd0baa179c29c853d0dd619441fd85a516364f3c11f506381ba129a7d3c5dd0bce1c1c2f185d50d1247bc48e907f2592252a71fc94b10d300842ee914d004e046c65f840d2142418c77b8e3f10d23e9a96ad1052649340e2bf84c102ae4b521fdc3fb1a054f96010800b21c60eb41df803105614f8e28a85aaa36716bc2d591b3047d4f861c4871ea7bf006401380e88403085410053dd875e43e29edcff51fd211447f653cd881a102c7e48fb908a23efa980c3cf21f53dd62f980431ee9312e0858c4aa24b4c04865494387520d6416d48c5918a250a4b7c5e30baa4494345495b8bc617543448585210224769e6896f123a19c44ad431f871a0c7c1884c4f801e310c35b8c4ea7b30bac35e48b391fa2274459896d04222e324a5c6ff12954f5e01882b2a7ab0f948bc53cf881a102c9dad02f2092114483c4bbda36209ac38f46138c262ef295bc031077e0eb415951778bc61754207840b22ee129c25491258b1a1a227f5c88d042a22e27abc21711193cb69e7889c9cc310342058e6126aa1144777c4591add3986206840b202a32a481f4d09815e04f2682c5ab19e34adc4134ce9904a16c247cc5930b2e23e2208c40b0822) (ReplayFast.packedGroup 6 0x16142de469d80a22dfc21a861108891a3e32e80c1091d006600c90c68c3f00649cd461d80322f7230dc01917f9186600c90048573006415c46178032300a30ac019180d17d600c8b268be300648a245eb80324c122b5c01923c5129600c918e82e700640b9441d803217aa016c019005910362068d47089e3512206c45d08ae3c8a1dac04b085d0d6e1ad83b5164a19b459643b58ce619bc5b9435b96ea2cbc3388b7a827304e467943278c061a22153c40d14e9083e398872f0c224ec209ccc870e661cbc153835b0c2e0a9c2b5835b077e15941da813900e601c40378c79041e0b6c04c8c09057e0fec58f89a701e62ba209ccce3064e0a9c1ad856b04d622340258031027231e420e83bf076a129416d8c09057e0fec53244a580961ccc2b7855d026612ac21885cf0d4910761df83b505ba334420e85f10266129220ec5f107f6336420e8c088be31adc66a44a5894a2c8c1608cd88ad70a9c19380310ad6185430c800519a217c42fa883b22ca1ff401a8bb88beb335465d86b70c3a17d230cc35b0e661cbc30bc60d0d11185601883fb0bee001414d8bde8ad70c9c2b543fb87f633522b5d2550c35129601884a50c2a31a2252c29d05362f9a1adc031077e0eb415885f711310a9e1938cd1094a00c4399872f000a32940218601054e336430c86b506b615ac86f8f75107612443f291650d1e2ecc11c860b099a2e5466e456b994a4eb422f85c517710d6e35a8031000a329402183bf075a0a5c15887fd0f4245943e1883b21be4eb4666845f1772011403a81e304d602d463c811d05820bba153cca500620014399872f054e2ee422f856b052e1a3495a8f5909220aec66e88570fc21ab430b835a8ad7117c018800500861ccc39780910ffa12443ce8beb0d0e1ab415d860b0c2e33741adc71306b50a9e2b58733076a1cbc35582a70bae4db488d868724420a5c24893ad012115ae01883bf0ade0eb42ae872f094e453a153c61f0c72006402283bb0ad604cc05e82a70169187e03786388c3700c413e44a5994a335434e84a50c36187c1adcce106b631e234ec32719a112962fc855d0ade129401883bf075a0acc35b869d08a2117c00283fb1772010c3fe879d0f421ab4422889d09262f7c91d8c0903e209ac63c489d87f64a6c13593b703e231e234ec031000a1adc2fc8043053a3d9a193c26d064d185614f8bd0864f338c39983bf076a1854193863124422602193c88d077e0ed419382dd190e0eec1da844306e61a7463c88a1113a3382450c4431871227610f8cd90c5201a41a3926109ce0b04491892118fa1bdc2f685cd0d2a2d3234ec031000918f614e8baa8c2b227413b8cbb0c7a228434e80950c2a2ee2450c3bf076a0b744058cd8913b338c446c72f0aba15948b9483990721a8434b8b6090732d6434c8b98901720e45a98b4e8fab011c03881d101691ac65ca8b6916d9183e1db83a90659179e346860d094d177600c80d726e512c62588ea71a86069c72944b1974a346c0d28d32883300643078b2681030064040800a806f00dc20c808e882b0054917440fa0ce37342499022881b293410989de8817315485d874a852b142479841d782164d82089c6fd0077166c26085770b56209485c88110ea21d34285839f096100ae36c857f1015009e79f840f1e5d00869e989be8033006408988e30b2a008200cc295003200ec0898cbf23f2247408589252775008647488c10042316c41240218226238c0eb841511d22494460803b079e2144015840b0042009c8d9844d02361a641c985dd0bce1c2465f840d1c3a381471e90011c2510560eb9301007500ae015892503ad00ae46088cd118200ac0ebc40b0226238c20a88810fee32dc2d5402b81da00ec1e78851005623f434c88f7197e17742f387090dfe237a015c03b079e0064428802b07d621ac1fb81d7027917be07688c8852b102c08988e3052a23e42d78825217223a401d88b9137e1f4c460440b803200ec08988e30af615e4467896511dd0a5608988e3003216541f5803b079e0fdc358872f12ca33242d78825217217bc1c38295081623022f7c9bf0bdd1ac6089803b0eb2472200cc01911191aa61f287d50a3e4d622f7cc5512c108ce17483e325bd006600c823311a623a408988e30b2a1ac445087251fb644022eac3e70bdd006611985d50466044c47186b100321aa2369c3811c711aa608988e311d21c9441290b91182178e2ca89be8bab1bf44574019846617540f9803b051632fc8fc83e9079e044c47186d3113a006439783c28bab32fc01d8c1323f1102e1f4803b079e0fdc65f891d051600ac2f3928104da313c1e14233807632fc1198925123908ce354803b079e044c47190fb1fd6102c119892d11e633dc49342338226238c2ee85e30bce175411989191e5a25161f193aa9233246437e896c92330ba470346a9924a246200cc02b0032179c18290e90d521a148f3492580760f3c96d803b0bba00849e249199d96246248ec3e92231246608988e3197e178c2ee85d50bce24641f483eb04663fac2058f0f1ea237e41638bf511e5246687e803a921f427c7d182c11fc9242e7c282c71fc524261e792da91bf3f8c15f8fa0919b03ec46948c99e16326a462c5950b5d22f61e7922c914f4f4c989489da72a1ac4450853326ca2322434c10b23f11dde3fb87248d63)) (q (ReplayFast.packedGroup 6 0xa8c9a983fb09c60cf419f8ec2867b0d1c19e8f8089c73ed419e8ecc87f7007c01481d1032d0a8e088857103ba0e941168227065e0fa42af82a307f62404175889087f70b9c174888e8547245c44d429983ba0f9c463411183ba0f9c1f484e31242241c1fd82a30e6a0a642ef85d7045217a411386ed0dae0fcc8e593531fc2194405881108daf0f2c11482271fce3e9447582c1193a1ce2271c2a30e6a0a640ee83e907ce17942ef85d70bd21a9c38486ed0bca175c39a868909c62404495866f1969138e11486ff121d0fee0ee83eb11690a8e0ee83eb054622d2088c02903ba0f9c00f83eb032e0fa4012811107b2177c2f4870907f6241c44b88ab05ca03c41088df087f708a41fd80f109c60b9448188a504221e4a271cdff1c160d1c6f243fb83de225444788870dfe4c22151c1dd05460fa445f42a3854607741f483e707d60f641fd85e90bbe1c242f2801f004a1abc08d84e3128e252435080fb0dfa38f2271c1ef05ee4aec48682cd12250fee498893312720b3635080fb16a10a8e2d181dd07ce0f6443d82a312621bfc3aa86a112650a8e0ee83e707b20a8c16688c70f9a21ec2d186ff0eaa303435088ac859b07741f382cd10f6168c0ee83d9250d0b362eb85e912a61b843ab86f10a7216fa151c87b0b4607bc1519313118d0a8e48a881d12990a6636a81dd07ce0fac1ec83a50bbe175c11482270dae1b8414c890311e2241c48a86dd0dfe4c4c488887d0b161f3c2718c0d07e63f8445242998daa1b5c0ee83a505320a8c22242998dae17a40ee83e70bbe1c2433286d5074a0a6427182a38b16230c36e88d485330fac1f383e90daa1b841fd83d90bca177c1f991ed0b2a0a644a7893111ea248417389bf078e07bc14282a310f50a662ca82270dfe4c4c43f87b9059a0de464c8298859b08a448f893f050a0b9c48582cc85331bfc1e383790fb63ed414c8f6487f723ec4a6892907f624f240ec285078e1f6a36bc1dd12360fac1f383e9103a1b5a451c4df093d207636d88c28daf250447f8953125e0fee1e381ef0b460a143ed41dd8dae175c0ee872f0bca1a241fd46d7a15e175c2f481dd0e5e1bb448d8cdc8ae30e348e541dd903a0f440ee838d07ed157e2ef90d7071a02c49a941dd903a005c012801f045608b41e883c3001603a42af800f0cca11142b885df0bae17a437881dd21ae10849ba41dd903a005c012801f045608b41e883c3001603a44d488bb0452089c13e8227001e25541e883f70abe199422285d70bd21bc400f800b0ae2159c2ef813303ba4dd4210924d0dae45641c98227001e25540f9801f00520e1c0cb89351956228a40ec81d12d223924aacc3f053a310a49ac935053a30640d28c2c926b306c0d28c3083bb005c01481dd02d10a8649a82a1053e3d7a49acdb7053a36fa475cfe7053a3dfa46dc9550db624d240ec00f21ea207446d83f526a5236e1e685d70bd21bb446188eb0bca175c344909c903b003c87a83cd135e256c40e83f51116005c01480ad070e477c46188eb0bae17a43768ea1113e177c00f80290bd20694463819d11b61c3499c481d903a222a454cf631f620a6c6e3481d8bca175c00b80290bd2089c45491cb015a1a248d08169201e3d8c40e8e749153472c2f285d70bd21a248d080ad002e00a41138169115226c446148a9844e06ec454830b061e3df24adc95b139926c673a8e97061a39924adc3cd0bae005c01485e912b617941148017045617a41138025239626c48d0832701c204cc78b8f1f1dfe3c247a782db1bea0c3415f891e939b0f342eb8229002e00a42f4822704f2256e1fa91df0dda089c4ad49af801e43d44d789cd002e009408e80e1269926c62f289b0939b27348e583f51e89273600b8025023a03841e685e504ee26c619385e9044e36bc78f8eff12b24684481830d1e9d26be4d78fcb0bca175c34449af802e009408e80e10bca175c344812f1ba123ae36d88ea9353005c00f802501c2002a4d3c22b045a0f3c90193850785260634283d72405067e0cf81bd038e072468d419f833e359c0dd8d20833f067c0dc8e7292df25bc4c081ad037239224c0c96f1a42069469c496f837a071c0d88d1492db07140d68ed2881b1034793495f8b0a2ac248bc91712be26cc495496991d619bc45d494b8e0a252a4b3c1571185259668f8e7b08a639da4b0c29d1b55246e48186db1235256e6a888c292b3255c77f829b1e2d255e150829f1df525564a086dd12d125461d28368926b1b6449a494b85ee4972496c631226d04b61298e38823f047c9af8d13025a368a493c9cd135226bc33689b0924b25ac6b649239d8a3ef47d48a211f75246620e888d0c5a11e247ec01b0022038a47cc3eb16a923de0bf83790e020f7486e438585f20e1419848f388724a52477c5a50ff923a61f8882091c705e428f81fe897f12fc27e48df87e2042c10348d397961e4485341138a2a044a467c5911075233663f8015214523269c4889d0d451066145841891830a2c8a0841985b643cc20c82b088c7142423148b98b4a189a457d0bf0e9522860bc8cae855b00d402f8cbd24c10aae15582ad0785016e02d8125038a022a19ec341067a3e1219fcecd067e3af2067c29f019d227605e804d003118d631a912f0cb605ca44cc07b22b5223632d86370839215e25487a9000920ee2bb85ac8ffb) (q (ReplayFast.packedGroup 6 0x2edc1e48f69153124fe35180ed159a200e34b859f090e4b9c4638803072a2c523dbc699073319b417491890d7a0e641ca87b6927b164c56649398d5624d641c8f52926723445c4425b84b62b72489c5931475096e12d89ee8ecb0f2c489425b84b62b844cb82170af61654299876526ca2324554493186fa230a12dcae1132e096c4f747658af624ac299876484b72a1c2bd821704b62b32497d0c11257447454c492981da05d443542d987e223a4105818905b1248e1f7841d017a2082490c6a12585247e956910526251d2e2d0869b01f6434c3a548e78296239a470c57b11c10fee956912d07f5239e03e819c91c344ec99248dd8eae4bb2468c70b1215232e211928891930e0489f4405881243121cdc39b080a147446e4569884215a425348b7850a024244accf10b59205e2c9918a900b190c3964405880a2372204c107020600b2203c10726b910162028407111a44a443e84088abf15ec2af911c8a231bf4490440991ce1bf488188d087370e6c470440788120e7c402439b880e0e6c46588dd116e0f944644407923e1a8c9c480ed02ea237428888170ed223741cd88cb080e2254468492186fa1caa48fc59b11b91de632487268813102420284070b361de224ec7570939246624582268b77161c3ab85ba922b08b4016842b09ed23b6373824e91b716148f548d7a452456c2e78011086123262908804803f0ce400f489d809601d405a401f8e16007a402c409080a1bf4804859b1df912e61f18cc4873720141cd88b711f223b21cdc805073615fc45b85a50dde235a1cdc8d10b3e0e6c44e88031192239a1cdc59f0736236c4368801122a1a8c07684b8922b201445b48db900a22dc2d286ef255a235a464c59f080a101c34b84b68a23102420286fd0a21231e34b8cc4900b168c202840711a2239c8648697100912e620284070971204e076813c8ef31d6c4098778868f0d1c07a80f116150d1e5ae80f315f10ab61a382ac85530aa418c48bb8daa4e5a3c8c791259522ce12d854b0929227620384090eb522362a485470ef31bf42854675a70619d22e5c06d089e49fc93b85ca883b169420e820a8e7315ec95c93128e130fb41c393428de30f9c40a934704a60edc37a923705b918d60c7936103ca040c083822c84b70f8c350825a8c3f14142808ece8c33042c16f4617a20e442a2f8cecf1dae140476945eb9522279c0ab8ab48bd30afc032824a802f005c45945e5802e22ea2efc0171139177600b888c8baf005c48c4571802e18d227dc0171191129600b85dc8033005c00c44a3802e187a20ec0170c310ae600b82b885b3005c30b423d802e08f2116c0170be108ae00b85ea8453005c2524173802e05ca113c017083900b600b802c83bb01a43bc4197890e22520b3c03f118d04462bd85310b263412048c3e321a100a612c8542804b158427e4017802e044414b85e5188a1ce42b886f0803f1c047a14017804a175c00b822b003e00a42f4822705b2044448a83cf052e0acc8cc84a3092212840b38393070e0e3411681690dda113404884fb09fa14dc2b0819d242e1702048c5d70bd21bb400b802902d2089c0ee88db1cce024473c416785b204441e7822704560acc48a91990942124414b85df0bae08a400f80290bd209ec13c83f707ce0fac2f28fe10ca21c240cb844d08ee059c491491b8a72308a16cc111079e0b6248bc7091e8524561158227138e0442489c66f0af6430a488c0fb121f0a1466f490d8af6429a485c6ff1e85241e2bd92d125ad240e953930c92031bf4804852525d523fe13f804904f523ee03f844a91eb013c8f3431d863a1b2a478c741096523ae2f0868a919b076446648778bfe00d443b830d23a923962e7843091ab276c14e8bc2918f050c0ad48c38af61b6c8d3911c918313bc5bf48bf802a00440ce48bb83ea17ac15b48b387da0a2c16d825f0e5e0f5c45985eb03ea4712459c3d70e5e0fb414582b70602230233ac8b31b79143e2cd850e855700c41554041808219d245ac45712d50d7e1d7835e915f0b9c5fc46cd86ee1b32369c3e70da51b961ea8cf48b1b163437248ad8b464e8230ac3b10c291a3e24d868e862b0de418a48ab993e30021a8c3ed06a122961e391d0913f166c94f43b98772321244dc3c718c5225e1bd928e839b0dec0e648958b32308218cc031063118561df861491234b2c9878824911f131c27b488b915e2092443c3d70d0a4b4a41dc3790f99179641d88bb0bca22fa41dc8bb079e009416c888b05d2239240ec72f253117962f285df04521a9448e47cd85ee473a378d2451e7d0b662f285d70456089c15882d9240517be2f786f08f2704cc15840258f2600942ef85d70f9a0fcc8e59353016219423e6c72f134e04423c9c3d107fa4b341f385e90bbe1c242f286a70ae24aac4634025804a222a39cc3e9134d1bc66f78df7058237c236bc59504650096012822b044e0f441588110804b047400b802501c226040714571917e1a64472412d870604b22afd12d274514a661185832509138e4ac8daf12ae25846d444798a4a1c0439543fb8a4e20ea19fd0c1219d0b0e16382c31f050cf62ca8752854714a441d429988f609dc23c422d8bbe175c1148017003e089c05a865104f9077644f896711a90446088838d0bd207741f385df0e120a6408883eb074a08a41168227065a) (ReplayFast.packedGroup 6 0x294a643cbd3186132163f78c8314f931f610986fd1ef21c2c0cd8a5302f60dec1c68ed698f315e454385330b2a4f4c1cd477b896e0e7c283877a98d31c2c9e848e387ca238a631c6fd273d316e8608cc098a30a446184c4f8796247a622c0cd182636ba620c6611882123a378c3870de12c662d3923495df03dc4f2467395de19cc58c4c43931a03345344c0d981a261a620c29305b930fe0828109005930e640b8a58986304ec09e804501d11eee3fb87ba9847308c4f44c2d930e267440b8992984b2b4440b8a769847084c52b47dda1921f749b34c218426293a3b5c2e7050a0f84243869b0ed5306e2c98752983316549e9874c982719c49364c0f814609f25ffc3e317fd30368c5899c981303345264af3914e2bca4a5c0a3027d0b0e4a582c31c0e0b047004c079e2a3cfc1608f06980b19b43388a1095e319b43388af09807484c8cd4c01a172293c8648a8296d31a5c541496b8d2e2bd24a5cfcd1f2a0afc71448d3842a234a490c3e3124124461ef896a8ad316242b4425185ce2442034c06904a1067e0cf8b68921f0b9c48748cf8a2a233a44ec59322e910761f7841c8a33146468145fd87be252a234c469113904b61f6812c808317f4020465b871a1a4218cc71f05160fa415b83cf0631175e32d85d68077145401d42518c5209425e4d2b71791252e0bd894a88f30dec23c48e38426238a0adc03f02b51df635b877c97fb14cc8bc428f8af2295a146c28d051e123a5fcca8d264a299235ec69b0ce21af25f5c5790ea70f8c35093d30ea51af617386bc97cf14cc4534be5a62a16c25f1c9d30d3226da5ddc27b04fe012405a46af97761aba5efc6a113812f7638c908e97a315e44a24ba180ba069c5d0484199ee26da33ec35510820aca0c0c28b04c219f40c04bcb8b1210a427b4bc58b264b9a5e1c56b05612f06389908a97770a3c607430187ce0c025dcc30d20952ece1c9827e91eb0a2c1e788f4974b01dc8a5431986320ac25ccc697142d2e560d98ee08aaf155c9374b8b824e38aa5a3c6b51e7d0d061a08b468c1f08ec30790e88cc7012c02384f68453162c08684450cc608a25c1ca8d223a29ea5bdc6b320d12dd623d848100a2193c21a4b7384fe09e4304919a96db117443c48f5a24623d41594123824638ba33ec7310cfa4ada5b4cf011a2e350c0e18d4a96932d2457c4b038b9e2c0a5b0d20116b32d6483886b520f52d6635986b720e51e9e0fa87a696a7496415a4b4f81e203d44ff4b4991662c2a599c46108b635ba445c88b214d2cc62019376965f15645dd4b2d82c2447a593c5310a4e2ad2592d13b22392c8e08c8aca963f012c4194b15a4aa3e3a4dcc0fb13710ab63148601055919863308ae9818a123a558cc33091d1a0e34b92e68cfb1a0c33e822682473f4c0918dd889bb1b6426e4a39a6aa32a47779014944314cc2938a38935f0e3c4d749cd90a226324e3d2e3132926be8579275075e0ec462b47118e223eca4d4c6dd134f4c4c37f8379254926061f080fb124125ae37f91f3262525a629885aa92c32584061895507a2265c5b18c4107d2297454393791a0d25868e4895581861d5c4aa8adc92b71bd485b495592c2030c4cb895b14e60f444aa92db150d259e1e8885092b7265c06183d1245a256a4b0c0c30eae2b744b080c307a24b6c4b3924112c1259e4ad899692c3030c3ab899715ba25842ba870b26f23d0c980892a92c32b7c54389ef0bc6085c4ab495b8e1627bc9bc82171e85255e7ed8724857b183c15e8332929308ec87482b50e82301249cc68f0ae523ae2e988ea91cf291c34b8a3a8cf7108429b847a8cd7239c16d42a581ce25246d842318cd608c4152425b8d36488a086c6810cf6089a061c997021a096c06183cf25b604344cb8adf05d22a1a497c6ff1715096e12d8ade9257085452e48a78b2a229a1a6c34d10f904360868ae08f67174c3d948c580e20682087c53d2615043608680c3132e043c4958a5d15be0f9456680f3118a4322495c6a3259e03b45668aa915be4a341ef88c5918e21ec2a590c1268a24aa087c10d0186265c0878a8714ba03c408b8a87159a1a84704410f87d61a8c9678a8715be03b45548cc310fe1ee448790fd14e5043656e892f07d2231406189970af6085452e859521f22a64495873910ea2aa43fb818f071221449b085ab26560e9c087810d0a262b54612802d02c6079a211c423095124be4628add132e0854543895714ba0fac06183cf21f2214454c87391551231649c8add018615ec1f490f9118a24bc41349598e722d224abca7312ab26cc56649538dfe2cca1fdc3cb07f5253e37f93ae929b1bfc5c149499586033453949398eb224e2061c0c315c10c063988300928f08ec85547d9908a1f624a0d0b9073731545664251873609423ecc39b0fb124fe1cd92ae8b9b0e6c2e6475d87361d723b0c39b0ec11db637f8b848187030c4f7472d8c921cb2375c3e9079e0a2c932871e84b70bac53940c395be096c4cb893f0186297410881191599030e12d8adf132e07cc2d283eb0d464e240768077159a1a5c3b68a73079e030c145871f06a60f0c3988139256e1bbc3418ad50dd61b6466e40c3879e2b342cf899707d62a1c5eb8c1d0466030c95f493f95be265c561866d127e297410889411586265c539868d01ce2f8a4a0cc73150e0fa4145883110da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec5fd47cb96022ffc3e5494587a248b2499c6992455242e0c68189094a49aa396c5210e59239e25484ab08561234016489f8dfa4a94641480583d209fc289880490072e1c5c088f3171118d6350889e871702b41c586348f331a642d1881301211e26555801f1265171e46f810b03120634115926a868b025c016422587620ebc1c88c568447088c11285c682430d144f8839702411ae61748090858b0de4162468b969e285c07989f68b43166c37e932122564ab2090c9e913e616844fa80c3100627744b88121261a278443d90c1176e3da435c460b8db60f2448145e193ba05fc4f245558b3215522d0c9e911f2260c3ab85a125da1aac58d87888b431b84423860b11f21d5c1e8864b0d16178438392970b411dae37e908c8d07161c3ab85bc89730f2c4ef439793e21a0c1cb81f90d4649f447c80ed13e6230c4f4894509721e643b548c38b36167c51d4799872a230a3b5cbb7260e21b4400890a872f27cc3cc876b0e3e0dd44f489dd13de27d447383970d724b1c46489e491cf19b42c08bb7224a21b434b90b913fd1dae4f489dd128a0f943b589e08f332e0c3ab8b550d560f9c3c48a47140a28fc50e82cd14611e26385894517d6428235cc3c913c51a0e08e89f1068a239c0fc86a3271249f447c821d01da1a343cc91a313d21aac3418a47141e292c50e83e318591a0e60289ef128a166c37e87f920fe21fc913917d0ed2214c7cf905b0d061ae43c444b9928a290425c8a1e91cf27c44f48be711ce291c5028c431495239e4ee8c05188a282c52488e7079616048924c45988627d25f3cb83108e1b843ab864b0c161a2c2f087070b431aac4f9894521421bf45f38bdb1402168451d49ff93fe4c3451d4c4387ca30b44ef44dd898213720cbc0ed032d30b696a9008906321b485c8830984b1bfc51647b78b461eda611c69713d51de698686fd0a4221f43b387788d73192435c476b8ed627aa4c1d1851305303634c876b890e1daa3dbc6a101f6024239bc64308f90d0e1a188ac8a9f08ec1c690af0fae1cdc9c741218b0219b43db81210a9d1dae07d8cc48b4316843b54beb93ca1c144f74be78dfa282a5edc6fd14312ea637e89ee9733160c27c48c3a58627aa40ec9e5003e27ba1ccc39924511bae5df86990dd519ae335881c868b27c41a289f317061d5c4614b838eae4b32340c3d70d0218142224b19a04a419422e8d8a95df456419b9336924b131c2a1439991320e62461c6ab128a3d4a3f4cd711ae624921ccc63724aa0b7a1a2c9f113d227cc4fa83990d1a0d1433687e8868b277c1e5932510da42e41a289e1106331544f5434587d249f44ee834515dd1fa60738daf12e203344ef439993d227cc4fa883111861fa44f0869912e20e644ee80ed0d45230e3f488311185251634c8b989187278463989708fd327d43f489dd10071a8c076880313d51fa63f489f4906327a44f989f51062230c4f089dd07c61a6435189eb01da4b0a485c9f70d46285c076859f0d05230e4fa883113c21d2c4f54831a4fa27743f4c28b07d219b400783cf18e220c4436921513c623245f489e51996242a25cc48709711dd638088c2854b147c2ca83df0e0a0a942a487748ef71fa4130877b0a3e0fac2ca8ac70dfa2afc34b9103183221f443f854b0a9244a43b4850d097605d4076820692631bf49d291029177430445d48f58d2e238637e8c188fc70f7438087e2854b1fbc0bd82a48fe3147c49847e98ef609846118b8d14ad1dee1308ac28eb705ec3828c6487f30ea41fc46eb8f2e2204870463f8702317a283ca9902ae2b521cfc3e706a22fc2152c7050fd1098628382a5073e1bac15285790b2a147c2d6882521721fbc13080e70c7e1d6c3bd8c4314d22ab4175870b0dfa37023bdc3d107d64c5a3adc5790b2a147c3bd85ac873f141c13082a50a3e0e7c10b8c2c873f141c15285790b2a147c2d688252172209c400826101ce3034346875b11c229dc1cf8a6e8eb7311453c4261854a0984375c2170fe1098615285950a3e15e42d5882521721fbc40088270eb618fc0f9894504c21bac556426185160f3c18091bb23f2247447a82610219251615285950a3e15e42d58825100242e44138b19128a0e7c5414b198b2a147c2d588252172320c54547f18b2a147c2bc85ab0ef7209440090b9104e266c1cf89928eb72c6415285950a3e15e42d588272182209485c85a70eb2320c6378b82854b265c10b82a48c7f119c3f882a5932e25544b082a48c3305ec380850c8a0f18fc3bd851f0b2215e428386190b56209441390b910021fbc375c39f154918662c88579155a4f4c3f7450787d616440f985790c3216ac41288272172200486085e3073e2a0c62588df0aca1bac537932517510e7e24386972206442c25b8507073e1d6a30cc3eb0b2207cc2bc8ad117d616ac54588251896237c85c85650dd6309457383d107ee0d643fc86930c312ea65ed8ad28c7f1dec2bc863f17ce2aa231fcadf159a16542bc8c790c7e209485c895b2205238e08583cf0e3e47e48d8910f221a17d41328ba88ef716542bc8ca70a3e238c2d58825217220045308a592206442c34b84870ef51fc62ca851f0af2238c2d58825100242e452c8a61090e440c8858697073e1fc425b4ca7994e2b7c52e857919ee2b32653c21314b924c637e8930993b1c1401d4c9b8d9a) (ReplayFast.packedGroup 6 0x43e41d883cd10a2221c3858f43125e2f444a6426184c2297453d888a84c329741a2849104c2291c3a58a3a868b28dc476834510722e1c44948af862e22ec52e8adf14e622bc56649cd949a298c52d8c4f14a50b4616889cc97cf04f409d8097094928864ce8a2113292f7e2058ad094430fec4c3434591da102c51040a181420d125e3c5df03d12ede2ca8a5914b615dc3a94b0b8d421a64585488b91162b3251bc77b146d2e264538a5285a307bc62a887b10fe22043dc879705a12e1e2bb840b15952de62bd8a6296ef15dc52d4b118ef6280253dc57b15c1289e2bd85771621288e2bb8ad8917729ec198ca23062e289c1e6857b149e0cc44288a7d25f621ec860854e8663293c1c783cd0af62ddc0b28a65232243e453e83af25f60cc445d887a96ef46445428a65189e29f25b8c51d0185289e5118a2715192da652782151311289e51383cd16d248b453e4b69871e169c5b48b6b984e206a5b4c8a716cf15dc5424a278a3a2a1a3f1c17f0fc5288e5118a7a944b4f4c9864a23862e27846108a4f0a66288c1f382f9070230f46744a23978e29f24bbcb6918310c5e18b8c7b14f525262ed91ae862f31ec18b8b670b9b0f4487d431798f6165418b877b1446289c512857912910c5e63d85cd12ee0f3c1f583f72392169c06e91ff062e20624bbca951532299c62a887f0f7221f4894859513c62a7428f890f0dfa25da5b3ca9515322a7c350851d0dfa15ec60c49498a3a1d4a2e6c5cd260225222e6c5cd18f6262a368c6d10609173663d8a6713662a52273c4e70b992d7e54f8a6722ea2a7259ec403164125de3a980ed0a924c6c435494998f62d5c4a4897708060f8c5ef8bfc92932d5c4a48b3d15292d6e7818f6e96af278c10b898a969f09ec47f91f0929325244bb4b4b871a0cc2427c2e7109d2d1628d85aa8feb1fdc3fa90b10b552d0e64188810fee164428e85ab0a9615dc24a8aca966b315459a4b3f86f64c4259ec21711652cd62f18ad092d3164c4b44b3399062582595c51d15af1bf456b48e18a3a2382590c51d18c5213e2ca86990ce2213a58dca7d15da2a1a584c5330a3a27ba40bc51d102d2bde28e852715a92bb628e88a695af1a6460c4a4b8dfa24ba211c1070812129421149138b22244a507c5e3155a1fbc56f439b990a0e6a4a8c39b25aa2b0a4a4c8b3144924662bd8a9e922b011490d48f3a7462d0c412485f8e0a1fbc92f874890bb1fbc5344137826e1bca187ce6f06160c3c7ae82e31fbd12be17b83db257612ba395c6db0e56217442f881121824482473c3e11bf5228647b886724f1220e2c489148317062c9034569884215a48ca425b81f6096a2b4c48b09523d642b447d7895245bc21489188eb70ddc6c4474f9ad23c7c0dc8e7486ef2ccc58c431180ee385401c42fd9cb639040da8d16857b362c9a784551af5015602a843084bb01fc0cc40a5802631b204dc0a5013600b2112c13f0276026408d416b8eb6497c870410d8e9e31bc3a78377044a068c1eb823b071a252415e80d902d60bec086416b871a315c1d890ae821b05ac8aa86e712920c4411582fd0132043412e93028e9f2a6c112874f15561b3456e47c7917e1bca3a7c37707ae48b229fc01102d10e5e0f381e5015e14fa112c22506ee1a1406e82b51b6a0c5e138813e844b0e5c93a8377072e0c5c11290f8862f0ddc1eb839711064b6c47383168e230f94606431786ee0f5c4288393015a4c0487e83d90fae08bc5718aab14be24cc37f874f10fe1da443e87cf0d56168c18b8b57168a2d6c38882f725ce3c840fd834a862f24cc37f874f10fa1d9c43d87c711e60c5c45086d5228d23ce5b88c0d16ed239e1bb83d7055e4b6c06a8393015a4c0413c8c4d0279228637f83170dba2b5a18bc2f706f20c5c997872a91074b841cb4343815e04fa168c3e5050a1a8407d83a306860b423adc59b0eb5200e085931e8fa30f9437e88a08c6b0f1c14286348f970e9c4a844e389521ea42714799894a239a2fec3ef080e17f4103439f8f5212a21bbcae3073e0f4496d83768e9b02bc29d81ea873f0ddc1e88393245a43ec1fb83af073e206c3a68b2115da2cd459e90cd10fa44a466b8b3e8e9b0f4454490fb015a0b9c142879914bd0e7e1e88377072643ec91686ab12663ebc056839f14ea0b9c5a28af716961c4417b92c716bd0e7e7d98711073e2cac1bc8b348e232d141bc8b4a873f0a143cc87cb15f90dde1bb8c7b06ee3da450782a706ee0e341cf89f115560dec37f8a8905ce1a643888fb4873f3de41bbca4b06ee0f448ec83750216312c46f858f02ea0e7c38593570a8a0e647ad880307be1d4444187d106960bdc5bb8b7911e62daa1cfc37711be042c1cf84070bfb064c252813a86ef17f45068b2b1266251459a82f706ee495c59f45fd928a1aac49985fd168a2d9c17386ff0e163f8a2fec5fd13e11af606d894a8bfb24cc3858f5b18b23f8c3a682e710fa2d7c5a587cf0bf90e7e35e8a4b0216237c64386bd1496042c0f983d10e5e0e7a525ca0f13e2251454d8a4b14be0f948658aab19d621f2525c69722d62c221cfcc51073d1af64f883d1245a1af45958b350d9a2cfa35ec3d1245a24cc3558a8905ce322c5558cc310f621fc5ff885316e21af45bb4315862a1d42485c10b1216237a518c2e71e31283e1e8922d0f11282e292889e93ff)) (q (ReplayFast.packedGroup 6 0x21ec44090c10fee1cf439d86650daa27fc5a28a7e8b531734570890b0b9a2a3418b870b0a8f2b4c53c8aaf0dfa0de431a83931931146e28e86128737315419fc33f10f50cc634c86b883ff2f8c35086971379063e36e854682270e6c6428a86807707fc01d937d0a3500ee0c781ff26fa00ec57b86d6807700ec0c781ff26fa164428a81130b52259c3a5918b133a2a344d98ad2807716b40ff937d031e2bdc1d9803a8227044c55f42d38a3a0cc20c7c18f03fe4df456a8acb0a3a16543a985ab150a20940eb90b90fc5063e0ff80910e9a063c1c480ad25c20b4c0f245a98b2a14542d4474d83fe4df440185270e991dd6076931e8e9b16544538aa50ea629f23a5ca6f0ea629920ffc09103fe15dc9ad8a710e96100c1e88ad525b62d0c5b3474b8aee2a5c2bb8acb26b61534485896715aa2d9c31a8aa68c271a5c60c41ff83fe146e56c8ad50a3a2b542ca85ab104a42e43098aca83ff2bdc0ff403b8076030a0ffc1ff0a361b5e4aa80c307a234d44538aa88a37146c2d6c3eb0b4e098a28dc1ff0b5a146c5698c9d155d16b61d985910b534f4c642454786f249e2198c3790ee9098e1c48bf083ff0cc448585cd166a21ec86081ff15b229c46608ada83ff2cd443f87b910f6430418b81ff26c203b496b8a79121e2b9a0ffc263073621ec86092d715a607fc570433192162a145438515150e2a2c37e897684c7164449e41ff8a2a1d4a048c3070b5a0a9c2bb857b03fe0c1c0488403042a3da4198831714c6296c8aa86650dae2982048c307268a0c5c04883cd071e21441314091860e098418b833103fe0a9c2d485770a92151c5bb8a71050a320c51186fd10fa0b9c34c912926920242372c1650e990d361a687ee854f0c1c2d683cd060e0e3c37282a68a371cd4061851b0e962b645568c9d15a11d2e39a80c3198221b443a90b90fee1d2c28a87e38fde2a9a3a5c5910b55146e2c8885d11021fdc9f18a70854f1d2c9a2851b0e6a0e3c1e682a710a2098c4e647918eb249d23a5c2a7060e4d141988985149a26cc52c46e5a3b20c5a28dccc70a3500ee37e88a700762a9228dc1ff054e0e3c3728307268a09843a585130a362c3c86d80af047d1d2e1538a61060e4d141988ad704c11b961538a6303fe0a9c3a586e50a3a153a372ca5b0dca2e223a5c2a71ef2149c5c446d38db2240a352d2d525150f560638be70212129498c802c854f0f540ff82130b2e07e418385a70da6222c4fa8467054e3de425c89e5123e4a2c4f6887b110243043fb932513d2031c4f58969047e2eec35246d3879a0f540ff821503f20c1c1c793450662098436988510e96098c3c88aa684c7059461480ad04c604f23c8c2cd15951d2e183833104c214542cb86c30ea62a92369c3e103de26744c3900907960a1443d83a312060bd436a86d9138d1b0e0bf885e87ab0f5418385ad9ed2222a1eac5a7071e2dac183934506621b0c28e83d515ae2b621eac307268a0cc436181ff0b5a0f54641887d10fe44a43dc86d319ae1d269168aac8da70a141f0859705ce1a6404881fb05961d2412486f50e0a1b4c49546c3871e0c1c89f82608b5b07fc10989df07aa0c1c1c791d9066209845958a76872f48b453441ff860e301418b874b03fe2de459041ff860e3014130851d0dd61d2c0ff857b23221e420ffc3070dd60e3c1cb8c0506620f840b281ff02ea30a41838c0504c216442d6882721820cc41f08b1d01f637f437583cd072e1d2c62286c30daa261c9cb89d48e971bac1cb85a7071e2daa1cbc307180a0c5c13085910e960e5c5138b0f188616b21cbc307180a098428e87e3060e1bac3a5935b180a0cc41f082610b22169c2d681ff104e05d40bf880d072e054c8c88aaf09ba2a9a3f1c74b26b62dc41838c0506621d2c13085911bfa28823a5c307180a098418b87e306621d2c52d47e3860e301419883e107aa09849168af711e615242bb87e3154d31161f081ff1bfa05fc4c64c43904a42e46418330872f0e3c1cb4b21860e30141308b21066130f61f088f28f232abc3c88ae0985b1994007834e984f33dc4c94c2195b245d456d4c0d91a62b42604c52714e1285650a8ad2980b4d14375432398120c8c5754bfd89be0d3a5fdc10b02791dae385876a97d331a44b04b118a3a2c425dfc8a713c92cb62638b2c9777066c4fd40c78522041424680d7018d1a9604d813d027e042425245b38b661a9245ad1b525f109561f48bf08107026412a80828fd335c43f48d73116a35fa5c3d06f1dd6140c8244a7ba2ae44da523c55925ed09061208c74946f3b84284903c865f099c197494d803e2aba497ceeb1ffe06a4745464d8c9a193c1134637942618dc16f492ba5e22a9a375c3071ed21baa476cae705d629e2434d255177518de16d910f221a18dc30a441982160fc40f9828b07a621a406e8be90831222e13088bb062e1bac63e888b1ef22794457c2cd13d5222e63e89dc8dd73de4375468b8d1648f2375c88b04c222ec18b86eb13b9224e28e93a518d51e463c88bbe9117098418b8b8d1ef20a9452947b78af227a23a5c57716411bae4f986eb13c900de03080368a9f24ac4cb434594ba084c4f7426191760c5c52e826104260d144f78adf0bc621ec86089af14f6153c570434594ba29cc56f828505ce1edc566426191760c5c2d388af04c20e3c1ff875912c2) (q (ReplayFast.packedGroup 6 0x18c01280910b4e0f445f8922d23b20f6412d8155017e2a745568adf03ae2a2a05fc1ef04620f8405f884f14fd02fe0f783e1109e2a1c05f8a7c846322ec4278a92844702bc29d858e83a70094530802503a6297437e92cb104a42e48818a5883a70094031822303a6169c2ca83930462095452742318b260a142f1869907c621f443f91290f72214c17382cb191208fc29d80b303d205d41cd854f0a3a1bf4287850d107a152460d42238892009453083b300c6162c1e88091072602b4916825b0446144c11881ea84b702b414082790c66453400e801100fa01e418781350ca216349c9422387a248b403180250122055414782228463058c20d91f10889088e2ca802115e5055605683d10b1a091c0098011009e30ba031c06314e2088c0aa80630122299c53c92d710da42e41f2900914e5088e031819707a2018c60486dd134e0e5a0cbc09114cd063e85c90c914dd061610a898682ab00940318a4c8197165c28e8a2480c700940318a5b019608540aa8b23144505564698aca8197063c4ca806380c6063c06185150b22024401280cb02aa241c2c880910a8e1a820aac0c30a2a15dc2d68a9f14c6233c6fe838b1049032e2c88577004a0244065899d0c162612077cb0b12d5032e2a383fb1389018e12d8577004a018c6068a6080c70244012818f04b6065c2bb81a30d4a165c10a85af104a209c3da880d0a4e055485c90bf042a07bc17583c707ca2fd49ea88a722c6324498682230dee1bec34a806301de06143c58761127e032c11846a5804a149c3528bb7149d1a962bb85270b2a4cac5c4882521722044378817525e229720cbc5470aee29442cb81970b5d096e0c7899b031e1a941e885770a4e4b6c4c4825b13251a960c7802513090e2e546838b071246e2350c09107f62a7a0c3c985133626742cb81868cf303dc5564197904a42e41f281968c6b4b6c4c445cd90da4b622d6ca63042a26722c9ca61042a266a2a3ca51042a262a0c7c18f0a26151c057858f9a1204fc1c984c28a8f2c9c0c744e9815a4b8498f84db978e07aa261c0af178e2572246c13d0bbe04fa224c5a70f210e2e56d89a9155d063e0c7838b0892165c8c585970af228945704449831e0e2c0128c3914c5063e1e8838b0af2063c2cb84490b56209491692db2172283c54344498b2e15e4512418f87a20e2c012809114a229740128a5b004a16442bc85ab10521d9c0c7854687170244012838b09864d6c2248a5b15b6182c56a4449812200941c584c3089229745618ae1219e21b485f90b90e722aa41c483e710a20e9c41f848d248d112604880250716130c26d859108924c3226dc59126b600942088a6289874d6c54f8a51152e2a641e586d2871713a426183d1245a0e2c5538ad506f24f221c5c6dd0716269c554438b8dba15dc2cb84c107162ab498686fd0ef221ec43e8aa1101a44a43b380af09b6142c3938413086e1cda274c4c3004a2ddc1e88a5d14b613a42a3d22d14a513a60c788650fee076c52c44c381222a5c54c8a9d0aee1bf43098a94891b03b437a818b17cd0f865638aa31586229454041558dba130c0aa89c887171b741bc88a0867f0e94562430f83d2079429d8170860b41c481284931b9d075e0f7817f03ad098e1f288c6817f23dc43380be807707dc01d425b87c20b9c0ed87bb04b5074e01281d283b7164c2d541d3812229420cbca9522162a72089c30f1f6100ee2c48573091a220a012c11307d600944aa9135018500960e980250226039c2c8803b03b62b44563857922be147445385ab1b9a2ab4412853b26c220040cb8aba83b7076c5368a6f0a3a1bf42bc861283b70bac0ed80cd1b79076e55f851d0dfa26cc3098a81076613a20e9c113031900961f580250226169c0c681d304c629a455289b314f9074e089818d07d600942d3826314d22ab455282eb0d2e1d941d98aae831b100c4cd89930a3a23d205fc3790e021cb2012c0250672169c3ac876a804b044c19c803b03e60244397802507d60f441d98c0b07fa1d048b78d97192e06240c691c1017e0ae20c6c3eb002610ac5eb8189031a0f442b0888303b632e43a08556804b1cbc08983390e1600ec2c481f301220ecc18b81d307d60f444358705181600942c6844524ce486c1238679179a0f0c18285db226e0cfc1c584af9dd241b428190468717162427784a6867f3a2400283132111074e1d983170e5e0ce438581f307d60f442c68025048e0ae438281d30ac247849c590c483a7162419f81d503a2074c27a84211aaa364c836800521123ff443b9046867f11040ed800517724222012c5890026058c215802517ad0b4e7fb829d1f55075e1bc8701095d044e19f82d30a8e044c55481d70b1d0cfe2a385ad062e00ec19f838b190916b60eb82d30a8e044c5348aa5102e2a8a169c54705a61ce418b458f94e6254454342d385a6151c08980911896237c2c781750b5a0e6c59445ad87361a945b742d38a8e200c16983168a8f151c089803b10060e2c53e8a6915460f8c4278aac8a8f044c2a383df012216b45398ac3150e213c56f45ad91be2a640ba839a8a8f1fbc43d90c106721c2c0898803062e16a42e6854717f116a62e68ac887370de417b8910822700ec4858317071616a408989590e720e6c5c2411380760e2c2d4890b062e044c19f8c8282270f242c8857b0226) (ReplayFast.packedGroup 6 0xf844b0420184020fec5a4840312c2080452780210bc622043bb89dc880708044498a4e87f7165410089a5133e26fc44087f707f62584010872512e50fee1008b3d133d0f8620188f28403080454583e102322a0c100c3e104021e5c4408c731166104485f882507f616c2208cb3300410fee2998a3e87c30f844de840310810f861f0840b13a6258420586990d5628c44d543e1880630f2151ca67113a2a520b7c14902dd0a0e4138c5b14cd073e1f089e2839b157c28f85b110521d9c3c7882b0fda209440883fb0b22034c4768a7906fa0a8c0e78c21157a162421081cd222a2aba0e6c479039a0a0c36a8153097d10061c38faa87f7157c57343e18426294200fc57b003d073e04481cf0c92118c39640fb932603ec4c443dd8dfa4de21e3cd9719190ece7168de90a1238621cbc07103310a9e15389f486db0e9c1b6438b850a0e8a1bbc9dd13ca22bc4f04207a2b6355403d8206869b154c25b41918d560d3417e83170b4e06444a287590801064638583770d3606421bbc6cd14f90d463428f6c869b0bf418b87f105fa0c5c57386cd07a21d221a4c0170832024218cc0dd0d0a0f5c879430f821617f217ec591000227cc5d4851d13d6184c34b910305a3152443e888122521fd4494850c83a7005c0008a5103a6061a153c21314c50a8e2c882a30aee1b749388c5c84331b3408585fd155d074e153818f81ba0c620c2c18713c503be00089e0802f000406989ef0002005c0c780ca802f0004077801701a6277200bc0010b4e005c46f810b07d21d645f892ed252e250c64340178002237c08581f307d2005c64388df00020fa42d38bf103e6042c00b83d118961594628835081df000406980ef140a27dc06989fd0af228045888ad681df000406980ef000208640e98001031e034c48981848433063c06983d105a208645618a3b124203b44358175073648b45164219831e0862168c0d3143a286450b8bdb0a35005e14580170cd50b3620889f484c3041c43580710279074e0c78b0903a5086628e81d387c6034c48985ab104a42e43a98b650ea106160698a1f08222862077c187062e27e204bc1e703d2025c1164025961603bc57c401f8b221042000c449004215d40008025155a007c56f4025800200842ba8025030a09842bc8bd1129e2fd20c2c021004a0bf400087350aea0c3c2bc8bd11635000601085750002074c55683dd0dfe4c4c43e87cf0ece08640c28a9d05ee0de41cd834902ea09241c980ad1009061687c838f030a0ebc361881b15b108662ba8aad262621fc3b4887d0f9e1bfc1ee828b0e3e4d144438375153a2b1c17b839b069207ec124891d0d262f1456841d38432008401280010aea09842bc80cb03a61c4456641d387ca29f40e982d084c3008417e857515022afc55182cd1585086601288bb00420bf4000857504321c4454a82610af2032a10cc8bb15262afc55182cd030900964848020800300840d1811d04321e6c3b9800126022982000c021004a242417e87350aea068c08e85950d560c3c2bc834d14a6293c52c80ef0ea60de42988001072602b46b5434da6020082187c5a914ad0bf606e8685072636d2012c025135e2942168d2c1150500ee01d888285971c141a642838a4a186212dc5890f3109564b782fc845315fc26e42238b262b8a041c1090105075e2cd92f0832f144c1bb418f81a61eda0c3c3071115061618382608223053c36840d383461dea068c3d70451018e34b86168007034c00180d0804b171c18b4021804200940c38063149a165c0eb818f14f206140cb4063804200940c38063149a075c0888597032f16bc41390c1223a065a088c021031e29e2031c0630446063c012823f004202445338a6f022229e20c2c1851499063e0108187031e075e2bc8a6c831f09540c781d70b2e00842d7882521722d048648b3884ab063c44881d78042063c5378021030e29b4243809114ce0f444288a7714d2098c0e9c1fb0735063e01280211499061e010809114ce063c53c8187219e21d43fb890d14dd061e0318021031e29e40128a4d0122299c0c2818714d60444537418f804229bc010818f130e074c53b8025023229320c7c1d30042018c53b8025149a061c53585310b62063c41241d38042018c53b83d1004a29340c2818714d614c45378021004a29342cb809114ce432434b88810fea07ec428839b14d1061e68480af0a76108423d892d0905055629d8569072602fe26193568043169c3c8802103a6009405f859311222b7a05fc02107a2074c0128091017e055408c8c7303ad05562018c26817f08542a38993078e0b4431a402187a2018c0128091017e074c0108ac715a2260496d8a8a8043074c1f28021015e0554338884f030e075e96d8a82830f0f9496087dd01da4d2a0aacabf219221fc3dc825125b62a0205fc3d107264b6c0aa922d04b500860e98597004a00840eb80210af61cd40e98597012202fc5928b5e817f008439a80bf03a6009410a8531030d08c633a8004804302fc0e9802501220084548823f1576263c1e38c7314fe0fa407b82831541008605f81d3004a00842988231133616c441290bf2172080454593130cf108c629885b1104a42e42cb90c9137e4c4c60080f7154900862cb82150b2616b420183d125b614c4010898883af08fc8ba8aba817f169c3c8839303a6)))) (q (q (ReplayFast.packedGroup 6 0x442406186fd19de1adc647408d81fa07d41d581f3187e0424046800b245a01342528ce50242146e5d18c17174e069c61540fd87261fca040c00b01020ef41d5800f0cca0acc07e4515877600c4196450f9e7a04ac6e8430f88c60c3c4d984668a1b3d0c6b181ad1d99142e7a18da1038a404226ec74f09ba353c0dd8d2289bb06fc0e28e5c89ab0e9c649447588ea012c2194001800224ca086c00102190486000812089a700043c444cb80022912261c0010e8912fe0008fae896f000435d447f8002280a233c0011419118e0008a1a889300044ec441b8002272a20cc001170110460008b96881b000456e421d80020872205c00114bd100600089a287f7000451443e1800222c21cdc001145d0dde00089f0869b00044d64349800229d21a2c00115710cf6000899886330004567431780022742187c00114790c260008b1685fb2f8488b42d9a66a435a113c6970872148411342d189020a9423e42cd8bd63962162ce8108a239ea153c0a3187d0a9629b919685473d0c20685eb1c9e395472b84d31cb6172c728429f817a04cc90e429585164a44879428f8872410a141c3e50d2e1bf4113c5990eaa21f443f91290ed20d3428542238e621ccc113421980022aaa10bc00115c908560008ae284270e4c87e9275075e0ec41098c570eb1084e00089090aea0e4c980821306120004658800105d23c446398b0106f22bf2109d3010aea242400f870b023a088c10082e91fa108060008a8883b700045448aab15ca0b1454d41d391520a7414f8db2839f01ec51a419789aa0a547a141918b0a418a0c7c00115350636289889e830f08ac09f418590264b020c0c421179e1d0427a4137826e2f7438c900b0e3a426209bc6d50e2a1c648488723201903de3ad819720622c62077c5a505b102461f2809081a71bf41f2933e812303cc960402191d6132a00fc0011eb5005e9c88f42800303bc07b857b0002008400f80d3002e073c54a8a990822238c54e828303b5005e00b818f0121034e010801f0302237c183810b026e034c08580ef07d21cd42d3875917e24a5c1d482db26ae09ac42685451d2206e46ce418181de034c3f8834481a7007c1fd89dd07ca16540108739219e279443690b90ea2432c37a80cb8d261c2200fc02107d215ec39a80ef0b4e119c0f9801f16ae0244464828b0e3e4bb40618bc90a3a47fc0698bbe803f007c2ca857b0e6a0b3406140218af603bc01082130196060418b81d2830300843f88a87219e250443640cb81de00840c38b57003f1cd400f402193c20f840c2401f8fe2030a000c0f70af61cd401080010186007c9a293e103022bb4547401f81ee032c00087350186007c18b40cb80420f3c0008735018615ec077818d0002261439a80c30af6032a0c6c21510a22bb4529418180021cd400f80c281ef03bc07b82170302460c4f989eb0d2e16544f78ba91612238416887f883030084980811d004203bc2c9818112122da20c0c0ef042a297417486990bc621fc42986bf0c8621f489480ef0a3a2384644828f16ee223411f84370a76108423f40f781de06044ce8001002e27d415380f7153e063410c8ae0831b2b4c57080ef00020644153418187a2060400b8201063202440c688df02ea0a8c54c839b245a2aa2151c1810002063408585a708220a8c38586fd26ae151483642a3831a0c3c00b418d802e0c6404880ef07a247641ba8001039e48b41a2818d13ca4f244ee4201928a08041518adf128a080415186ab062e2a1c2f1887b0d320a94554870b26f229cc67c8bfe854b0fac19e801685470c5c17e86cd03222a92100c945000203bc1a2800101de061c0e78377031b03bc1098c9a830306344cb40f780020d240c340ef81ee1bac9a280ee81ef03dc1008a9f030203bc54e82a514a2238c15142a581ee080448c8cf71529080607b84008303165410084190af61cd407b80ef16be278c4b080d30fa6147c1528a51151e07cc0c042018402102a20cc0f7153e100620c85330a3a100220cc0f707a203bc2d8882521724c4c86a8a8e8303060448e869312b63062200c40b13c503de2008b0901ed104628f82fc880303dc28e840a81ef03dc0e6c8d118d22aa207bc1cd002e03bc20080f7061e2972200c0ef039a005c1878411171a29841be86fd0b62209441490b90ece100207bc0f701dd10460e6800113de000407782fd01ee27720e6c41b039a104420c89f5155e0a9406144198816157c4a6840a839b0734208c57b0b2a22520e6c4190836104406189f5039a2672208c9f501a616540778961089207cc0c091b1123a03b4349841115a506061e781810e3d11264ce8a6307ca285220dc41b16622fa45f28aad14d20bac78a444592aa2d8a20dc3d121aa03ba200c7f9265a1ad4200441981de4f840104403a1e2107a077c41901de100c541851f12622a2a20cc0ef150d10463fa88810ff1100e077840313c2102e010800112c1100e07789e1040300841e7820081df100c07788b313d603bc01083cf023a2584100c85118d103be077820112e20fee17e89ee87c315ec1e486db10621cea19ec3d101ba1a1409f83f704e22062100c3e3004200041f040ef81de293c10083e301de00944ab833c840303bc100800113b903be07783fb0d522a1a077c3fb01de08021fdc40b04020fec201c95716690fee00089ea87c3) (ReplayFast.packedGroup 6 0x172e2e581ad034e395a2e5ceab03723912103c3e9257a05b42c185bd07d20ff41d483ff040e171e16d826b0279081e2df83e9257a05b41fe83a914f604142c4870b07fe4bb45aa927d09de14dc1ee8f43047e156413b8207027e155c91245bb94c22b7c9728aac839b073411f85b387ba15622d8c3dd1e8516be2a185ad013616aa2d6c6db0dba2b6a2d5ce4d035a349a2d4c1ad1a45169e2e98cac8b1316241f4838706860fda2cdc9491109165e36d86dd17390d0e1d4875f266102fe29e80bf068516568eb810d0eb1164e2c3810c8b231cd491a458f83ee02346184589870e16222c6d33b2191162e0e98dba8b130fb42bdd1d9074e094c1b5430980020c222bcc6250f0115de7d58f15037639b22bac38d065915a637f8aa68abf3234708455b9cfa06e46c24559a08e41dc228902c8a9f09dc1378f868a8f3fa47f684531ac90b1620d82c51cee06a476c42c588a20b140d48edc819b0334048453b9da235940da8ff2857b0af49a7846108ae40fa299ceb51e8e06dc79045318a6207240d78eec8a63400c0d88ed48a4f15647b04507a5fa257a10dc4ef043512f630f8ff0892f3acc6a781a71cb90a961528354835725bc0d5425583963aba0d5c2550356069c0e08eae8357352c0d58d2a88f3173c22542f589e604da15cc55b10dd0ad62ad885a85472a740ab8ad8844f0df417a400187d60434000810b044e1d645f883fd04d64aca113cbfb000304343ac86ab0002421a103c449106906263ac92bc815f0d14050c0af0d4603b41038649044e4c040508188844f49f435582070c920a3c1f590af0d46040c07688f9271202bc2d281f3054604cc05880a30b86202c1138409099a160c0a58139031222ac14b83cf18660fdc2478271056a125c002887920510a8e93e86ab040e0a3c1f590af11f202bc38582a30d221a6484187132109089e34886ab10161ac411342a3a7121a8c083828f033a052c103864907d6040c07680af0b4a07cc2c1816b0272062445583cf25ea2ac2113c5eb1d35081e93e86ab015e0f8c34c828f0e160ae410383dd1fc60b9c04842078e1649f435583eb215e1a8c081810711f24e240f991c9079e4c041fb83531866081c13b83dd212d081e1ba87c7117e04e4103870b24fa1aac2d28227222609cc13692f50242123c48088ab0b0616dc21785071d1a0a8c0e38d24844f1c2c7a58d9f1d26425c11381b918490ae6147870b24fa1aac057869907d642bc3518103020e23e49c481f302d602c4050813f02da1a4445f819d0992052c15c83cf25ea30cc090864d1e96367c0dc8e9285731c2c34c85a501d216141ee8cfd212e22ac245864c83130624559428f815e169486c922d079e0e1c34c927d0d561a8c081841d014603b404882e71ac23c647d988b7038a230a113c6fd212d075e37e876c8313315443f87b9121e0242050c6a30206041c9c481890572028429e92890303014409f40af815e05ac9c4927d15062a1c0c08a7e815f49f454380af24fa2a120c0c6970d563554147416b8b4a1bba057c0af0b4a05ac0eb820a82d749f41f781810d2e05ac53e4181a4fa06044f041d782ea061637e81d724be440a0c0d27d0d564b3c54186970e16253c84240afa4fa2a0a048c181069206140488a4d0b4a16ec53c938902ea089c4ef80af14e60bd62cd86fd0a4a1caa113ca73030202445268349259e29a417b80af239e05d49c441858a2602445268349271205d40c08a7311f202bc2cd86fd0e5629e20c0ca6703023de45344181869202445268a6714e61bf42cd86a3271201dc0ba83eb07be1fbc43e87cf22521d9c9908a71030243e44ef418186720f340d1889708f2067417a86d502c22d2a057c091149a0d241be837913be4b3c5344091812229c40578a6925f621f48948cd714e502be0488a710a8e0d243ab8a790afe3de4293409194e6151c1a4855f07ca4024440879710fe1da429d89df069214e42c185a3015e261c39a8a7714de1a5c11380f3012229ac10184bd14da140c985851f084241a42b087b326de175a057ca770a76277c1a48547015e0e542d1875714f20f245339345071e29944df887d225229cc0c08a710056075c0a9817518510606539853b13be02bc2a383490eae29e41e48a67071e0e54372854e815f14cc0c08a6d0a76277c05783e5030a29ba0c0c53b13be0d242a385850a6229ac29e810f0ac2158c2b48a71030205522b4c54707ca29cc804887b21820d24956855f8eae29e2298c3e50a61153e535822714dd152609984da8a8f14ec93a89de8a770d2429d85470a6e29cc5388179261a497c0eb454794ee29cc29286fd14de1a5c834875f20d914ee53b853387ca29ac298ca6f14e6089e37e82268a4f299c3058a72838736946e381c31bb5147e5e785630ddd144629285108a3b1e3411185728893173c809441b9dc63fd40d48e80880345442d943ab94da19bc564434d95e22bac3378b06862f19cc58242b794ee304c56340fd924e211c20d834d0ce2112203cc0ed03e603f40078665011a01e45cf82b70756249c42385c10802112485e831687570adc007866517ed01e61de81f703ea03f404687ff005a01bc03b800f0cca0eac6cb82b3047605a428d80fd011a1ffc0fa81f7005a365c03c800f0cca0ef41d582b307d20b7438f922d04e63124007866503e617044238983221e)) (q (ReplayFast.packedGroup 6 0xf0c8a5814f01050416090927d0cca1a1c00787330cbe19748568ba502660444041d1dd035500de041802f0b6a05242268139006e1c7c14583cf0b0616241f48f69136a171c2f281cd020a29ec1e192f523c219f42b98a3904da3102041c5830292113409c803705160f3c1f48b5524fa16240a8815503363da404185e5078647840e692f502c219f488984f4839b1c7c14583cf177a09c43c94161889a4bd433e87e882ab0fa487e8036829300dc1f490fd006e1c7c14583cf07d22d542c481490b0614dc37785270aca159c1e1815509ee0c842944155884a109c18d831d09f1054653d8636829349f40aa4037a4fa16240a4819b02c214dc0a881610a6e07342e2802f07d200dc1d483f702c2073413b85b50b1205243858291077e0ef4149813b186209ac16f910d0b66471c24f429384ee0edc93e82a703361c2c97784ef0b6507360b085370b1249f40a4819b07d200dc1d483f705260edc09e813f01da0b541cc81cd147213bc02892ef187d07361ba83e916aa0c9c7b481cc84af1acc79e416182920fa401b83a907ee0a441498b5524fa16240b0813d027e03b408482d5056a05547b48256856b4a24213842101d1095e1ba844d07320af419381cd8e160f741fe85bb1539058629385830b1249f40a4819b0e160fa401b83a907ee0a441db8663136a02c41358277005a0e64977815519420f742ac8ee909e6132483681b1024210a430a864105aa32ac4ee41558336054611f86171039052601b83a925b5013e385823f0b6100de01b8583005e0fa45aa804f0b1e05249a285391236149c27c84f70aca184436583c307ea4bfa0a4c04f006e160c1f48b5524fa16240cd8149004600544fd84c725de03a41d38303027e0fdc058826b05ba4434376882e8293162493e819b009e048401b858f07d22d54017868d0b0604747b4814902a20fd42e38a7b187e028c09f81ab00a214dc09c82f522260f0c36884fc82a349f40cd81210d1a054426e84b106fa0d6a0a8c14924fa066c090811d0162028c61f82db05c209bc92a910d08620b3416293da8293031c61f82db04ce04f2063c0a3241d013e7b480c7006e160c01783e916aa14e41ea81550a4e13e40fa8139009e2f2c376895f2492443c1fa854905c1031e0a480c7136a12944a5802c8293162493e819b005e1c2c01b84cd07d22d540fa801502824bbc26383a707760c0c1fb85c714f6013c28f814902a216d40b0925b07ba3ba442b81cd045b069474441cd9d12056c8444161833604744a482e309da444c3eb813305e905462208bcb0dd90526027851f03361c2c08e881d1e8605442718133029216d40d541498336496c24f82e322260bd2027ccfb0882339c2da834e806f160c01783e916aa49f42c4804f018e1c2c01b8047171e00b40fa8161029208b42248cfb04ae13d42da85370272456412c848b064e073212bccfb08921c2c277920d0852108416e865104d604da116c0c707d22e3c023802d02c21624017870b0b062d5428f81390f4e0fd4116813305b60b8412b826f221a443c20086ed09de04da116c4a909de257a01bc04f018e1244266802f07d249f42c4811d027a04fc04681090bbe29ec02684a5045a058415a85b509de14dc09c87a704b20fd424d82f1048e081c30484a7147208fc4d08d2b1d5200dc75542f1809e04fc01782b50b6a04f404685370272096424d8109094a0fa43d383f502c2031c116804d0bbe162438584910576047410381470bda129c17883dd07f90bc638583dd20fe143428582f10f820d9494d829d0009129e38583dd13e60ff683f90850d663f4217aca39059a08fc40e42b5809e04f4084813f094a05240b0804d07d2160c0178b5526160ad42b28b130f4e0fd417a921119f613d217ac5570a3e10a40a3c2810e0609e2027c3e9009e051c0848b8f0269051e027894b028d054637e8952828f013c09f804f07d216240a8813b187e051c7b4927d229204840058b55005e1a3408e80b1027217ac1e1870b07ea081c16e826f04ce0ff427782f487fb1c2c2d982cd847e26842f18eb2840f13ac886919b02c7091c13d415182be058c61f926a809f01340748023020a3da498f8168805f0ffc1c983e907fa0e9c93e8589040e4ba42eb802f0b0a1ff415c85610336129c0a884a4805f175c2c483e9040e0ff41d492bd07fe4bb45aa927d0576047409082cd089a02c42df813d027e066c29b810514f61a44074847d002a00bc027826d0d1a172c2fe85af06b63a622e5c68d1a5e125c1ad8d410b96023c3b786ad10aa3c3472883131df117ae8ab9158859b04842eb83e907fa1624974820707520ffc9768b5524fa171c08282cd027e03a4918804f0bd609b48b082dd2506184c11f861793423ab2309c70b12ca16c42fec1a50372024469d8d31053a34b22f5c13f0b8e0414074804f24fa48c4090811d181e495451c868d047e125c4d085e39d523a94751877d1d610b361f483ff07fa0ea42c485c70bae081c1d3927d04ee028c1358c3f05ba4884166819b25dd0b361f492bd276a08fc16645d787d20ff42c492e9040e0e9c97685d724fa02c409e813f03360414028802d01d205442b087fc8baf0fa41fe858925d2081c1d3927d0302175c06387fd005a15849b545d7830216241f4820707fa0ea41d383ff24fa10bc0cd92ef187e171a0c0c0a30301) (q (ReplayFast.packedGroup 6 0x29e22692cf014e047466388f92712030c0ba93010a460b9404845238a460bac0484523953a20ec5a6444d8292029c04882e50401029e05383f1842a0bac22640a7a6024b3c053870b029f3d0c37e852a821f043c79484531e65043e22c845f1e45029e29588b90b4a148c087915b025e04c41f88b5521f203bc47492cf014e0e4c385852d0a721a440a78d650e2e3642296c4db1a1e342c2808d108a5704742954523823a148c295c95524e9148e08e80e70b4a0fc4105852303b24d32291c0ef023a039c0978e431b9a02a423045219aba013c7dc451f9aba115c7df4515906e10fa08ac117022a01dc9c44011802210ca286c5c50a0f226409e44fd8dfa030a1dfc3bf04a113de804887b2182132495644bd8be212f47f78509200d12f628184bc89eb350c78e81b51d4d122e4f689ef0bc216821b2c48b06c9138e820844f204d0c260868309042913261e580908507118414144c3859a40f2141c2cd0505122e2458963212913065538a5b15b6168c39444b786a2266a258cdcb1b9a140c6d344a788a240aa247c50710c5122e28185011de911360a48090811f11340474483889a498a240c44d234910fe226843e88bb11348e9404f88ba013a22fc45f009d116e22d804e88fb14ac0274087810e013a23ac523009d1186290804e88b31164027445788ae013a22ac455009d114e229804e88a31144027444f889e013a21dc43b009d10e6230804e8057145c015431b86364bca07ec66501f90d36238834c88530f342ba40d981b2252a10dc13312290196032857883ab075410d428f851e0002213c3ad0a291096303847481430284000441997060432089c3070225104600888ca8803088c30e43d7834a06ec76840558c0e01521e2c01d0a7d0efe99988e6877b45c4153417d82fa14ea1ddc52d009d0e7e4aa8b7d01850e56261833c870b0a5c1cf858a86af0d5c28185011d99065e0cb93ca86cb417c8288edf0a0a1b840614359853a17ec15f82ef0f821efc1b286ad0b910d3609085390df10b3e76383570a0a3f0a114c28b079e0fa41e140898112013a015c02b04521b642bf8395101e0b3a18bc34d062d067e2ef819e864f028c04c802c833301c463f882303310ae661f82de826b07ac0cf812081a31a3c24780c50269016602c80ad021a0c9c02c80830eae1b841908b550d5616fc15c86e304ee0ec41f3853701a21c2c2e2826b0c810c9e02c810d0eae0c9c2df43518c92013a1a4cf3b168e3c52193c0b10a850c560568542860708ac5e142f5818a04ea0e5ca8b17be29820dbc1b516da3b620bec1b703962e5202cc2f5027a0434041805881f3151c027405986060d4408685930e5e016429c853711320a9c34086510bb203e403b83110b4a040c102813f091e439411540f9821a016429b804f06060d4429c812111f21b8407c84f112ca06940dc8d3681f31aac79f8ead01ab00940bc883880b301645aa810c80b3016406a813e80b30c9c1818351021a047414b80390236313402c807b062a1d5c423832107ce04fc3d782af24ea1d5c38586ab0242150c22680f91e861bf449a40f98e1603e41ee817c81f306b40d280f882fb3aec76d817d1a7d0d16011801d02350c9e47c810c864304343ab83fe8637036418d431d89b604fa18dcc1101490c0e18183158dc20432181c59307ae0bd427692f50d3a04fa17acfd9021903de07b8483009d0bc66c78f3f03723a12171cf151aba0b860dc8e6c85ab131c27e41b79b1206dc69b4295821a0a52166c439009d0b165e988bf01c10af60a78f42856b22fc8ce42b389020af4027410ba4fa1654085870b003e4c7c09e80b1009e15144dd906c854f11f451c804e852b12dc19e429382a226cc18c40d38b3a034a148c535009d09962608554847f137c597422787be0c52109c89b0db621820e6c98b019a2a4a0b0c0cd158103e668e8d151a32201c694404f82c2295411f834501f22af40278b9313ce2e3455b404f809e05861a280f911f22af207cc0f914aa0fac0b090af152105861a280f914aa4e240ba8ab702c2279c967883b154105861a280f914aa4e240ba8227156d03e655b81f9047e03e46238aa081f307e411f8ab70e6a0d141f2930d171a1bf443d88812172279c86087970712458c7a1817502c22ad429c81e903ce03e40b28a910b361b6c7a485031e69058655b86fd1e86169c39a84cd00561734956913302a62a441e2838482ab2d844cd40af942609b41ac824902ea0dd40aa826b090207340b0826d04d612040aa835900fa084c0f980af0b7e47ac2ae86a307d60fd41c9819d06a6454c933421384da09ac240815506b2013a0e6c411059610620b0c26d04d6120455d815584da09ac15e4151823a0d242e081498292084c19e414f9b2604c47e84149821a1e42088c3cd0c7d04262cb8a9c820b0c644d98090811b0e1c1ff8bef2459020e1f48b55079e0a2c38f8083056209c413292f5052a0b72041c0370e3e0e4c7b4816d05160f3c01783e916aa162406e808316fe0414301808d027202c423e8a7b0b8d02361f4858916aa00bc1e78f690e3e0e4c01b816d01ba020c08285d30cca003c090828b07860444940814b039a1994007802f035616d42db893881071c7c1c980dd0242036401b8f6902da0a2c1e7802f24fa16241f482b3256e09c413282dd05b619840468109187e) (ReplayFast.packedGroup 6 0xa541e8818f07ee007c17b837907be0c64885887d0f9e0e4c1a5837702f610320c4c1890b2202420c4c73507d2085444d8189031d09467fa8fe908a23fb2127c08d09a508ce36d8a0a832b08640bb840a83233cbc79284511e7506362289078830b3654229904881a727ac4f98377030a034c0009389031a19bc14b84b912e242cc4ee418d93e60ddc0c280d313de00049c481210d2e1bf43fc887f10a627d43708757108e19fc33293d912e60a0c0c681910baa42848a8910f0bea17749b1836f0a6e108414c419187a20ddc3ab81210b0a15c4843418d8e1625e477b40d3830a0ddc000938913e61a5c0c690cb10fa21fc89487b904a2034c4f08589006e06445248a3319ae290a0c8c2970972122a069c3770dc21d5c20c83210daa16fc50c83750a26034a0c6c37700024e244ee418586ee00049c489dd13de0ddc0908195030a1b843ab849d08320c8436a85bf140e0dd40c6418586ee04840ca83e500024e242c28233030a020c06e813b044a04fc05280c50306064405892fc84670ddc090819513e61a5c0009389006e1aac04880dd0276089409f80c5032246545d782cd20850656048897106ee00049c48121093a030c4f989dd01e6098c2c685e113ea152c30583e7215e278a0c2ca1109ee2822000c9ef000227aa031c311027900064f981210692000403186ab01ea06140ca828f01ba0c4409d4195879e03d41f386970242161411981f30b4a1a8c0c9819518161bbc781856b06021e3466c857284671a5c1888232830b018c09089f3069200041b2875701ea0f9c0c283110d564d5c34b82338d1638a20c2c58503e602842d286ef1816307425585e70f66112428e40f583362f4c1f580a10b4a2f5a031c9f300020d240ba806301be02842d286ef030a03d440e8beb058a1c2c6eb812f1fa103d61f490d5068642da06fc5890335018e000808300c6066c45a835f23f246c431c825f010208a2031c28b079e00041f489f30d2e04840f985a50c4e1c7c196835305560f0c1588cd901be248c3af8beb19c100060ba89f300020e741f58063074a0a541fd83d117e243541ba87cd0735018e4f98001067a0c3c4f98001067a118c07a82e907c216640908491052e0e9439a824f0daa31ac119833107c6125403186fd10fa0e8414485530c8e191436387d90ced0e963ac8364873b27cc19e817508fe03cc2c6400182ea0484000819b08fe16241888463077e2ec42334365824227cc1b28395a3ae066a0c2c18512fd0d9605088ef07290d261668d5513e61a5c821875f1752411a196c71f256e0d4c11442fd9abe114c7dd42db88ae113c6ac42d9874a4aca113c0b32699081e00f83190432063c36d859f0792089a0afc4af146e14142808edc829f053c0af85050a12386a0afc69f1bcd053e70f8e330a0637b2098c1291a2502767118e2508aa386201dc13100760fc41c983ff0eae0d2409780e5014e04740af809d016609d417e84eb03a2444c16c87d5029e0b6c6e282071bb90b6e321847d154e2a5c1bc84c085b3030c22384bd06ca1184103c7171bbd074687c83cd075e4e3c196816505b1057e098839301ca136c9a64131869204c4094815f0166344a0afc03b07e20d2409480e507260ffc3ab811d02be1184061415f85fa0f74719403b869204bc09480a7023a074448481171b46074448480a7069200ec0af8c1f023a045c3558129073a081c7018e351c6e0b043598a8a840f074405380e50692242408e81170252388c0af81d1014e0d241c9827f013a02cc484811d022e04a422a915c83a30e4c0af827f016623fc0e883e91ed24b6c1d482dd040e0b6a0e8c393069204a407280a7023a045c3858e0e82bf0e4c072803b04ce07a403e80a703d605140d0403b8e160fc41de839305024b7413d8349025e0394053803b026d053e0a781e680770e4c1ff87571ed21a442c1890919f602cc08e80c324aa057c37686110076079c44781a0807704e408e81d109ca00ea0afc11d07260ffc3ab80c31ed21a444848cfb016604e426284fd03a213cc01dc15f0076039c258403b8aae00ea27ed2db07520e4c0f381a1236a443c94943bd87e20e4c1ff875718ee37ac1de9335129243e41e6816518690ef61c980e5026d0d261a483f107260ffc3ab811d09f90d263858f42829f4e1c5cc410fa21a10ca072c0e50a7a0fc2072c3f10a7203941de83ff0eae053c2d3870b2266445c9168f79021e0e9c66781d9235a205429a8007069204220a7c0e5029d0ef6072852b11124f42072c12f0252029c08e80e503b2078c1ff8955077a111c13792b105fa0ecc2758da71b9614246eb43bd823a078c1ff89550eae076429c83bd09d638942e28e19076611442d391ad1c2d13ae037821b121248121ded1e91b86373c6d3806f077a372c22885091b92375c2d391ac877b456499a87211ba9039609481310a7204741c983ff0eae4d34689853b1b1a13ac1de82d91b220424072934117e50ef61c983bd176514ee1c985f70aaa14ec5d945558c0619440a382af089113ae35986b71b1e362c5b98c0304a613aa2a4d02d208e114c6c9453f9e76117c792410f84fe0a0492a9171021e14fa2a3c0bd22610ef61409255077914fe6a28d4d08a2351a29dd255054d14d67958f3508a23d32296c6cf0e0d148e8de8f40889b113422a844f207511368488451206d))))) (q (q (q (ReplayFast.packedGroup 6 0x2de08e8f891f2e3e2c7ca844f061a188c3598f8f1c022a7407282411edd00f638b8f98803317b430286030c0e01043048005053a06dc3d087c30f3a1ab42e7864f04f20dc400c899b0d6644340ee902920863e547fc82bb0586113c1068b5b20d2076477340198bda1814301860700821824002829d036e1e843e1877f0f3a1ab42e7864f04f20dc405680a3221a07741618133180e12a4090801902b6153a00cc2f3035e06ec35990a91dce3a14814803d0926033c05b801883bb0bbc359904310aa3e520dbc127046a46347f441858576484c83d415b85823fe20a1c2c51f7104c60c2902e824f010c03382d321d63f3c14e907c823f47f49e1410d8086107a045c08b08ae013c810408b9b0e113c6bc408988a64152043c3e907ee20b4876405d853a2e42020c1dd04da09dc30486070c06193c00281ef00ba092c4ed879d0d5a0ba4327860704ee09b40ee8609000a04c4043805d0c0a093c0f786030496276c3ce86ad01161e948b384531cf61364020824d0922047c1f880890241022e6b78f89202a241442a82e52051017609880870c1200140ee82770c0e1814327844300ba35bc8158e771db2050c5d081a702b603940d5405d8262110c21b80870c12001430186050c9e173c0db805d20fa04341658e8280bb09b40988443036e0174043860904ee181c0f7800503ba181432785ed13b61e9491f9167024e022c0d1811f083e06ae2668542823f06ac08f833c80bb017c02e8ec0824f173c2f680e50112049c0908491083e0cdc6f184d9171506de09880870c1209dc30381ef000a077430186051b1a364468f8d3713b60c4c26c814302bb1e8c3c3815c8263182413b860703de00140ee826d0c06181432785d30bda07840db82b703e236346c489db09a21e948b3841f092206ac08f8215067a1acc1f88d8f0242488409841f1836e07840278f8f20ce276c3ce86ad120a41a49108e230bd207c419c8629221241b20dbc1e12046409c6b78f8913b60a743ce87a50d5a48fc48290292442385c0f892390c520eec816843d036d07860f090231ade115c80a41e183c2013c229903c83c335ec2278d88810f078414482ad010d0936304800503ba09dc30381ef0c9e180c12589db0f4a459c2f6811f083d021e304800503ba09dc30381ef0c9e180c12589db0f3a1ab4043812084970a64813408783ba09b413b86070c9e0ba432782770c0e0774136808705ee2414131921305760934125862906720bc42a442ad8512182413b860703de00140ee826d0c06193c15684910bda133417e82f706021eac482826324260aec42a9041202a1f9c4ed43018fca459420f89db204d0bf62f68d6f08060ba217bcf8908a63e2a178c5d3120a4424131c26320510ba66b78d7b1aae0a5442a82e58576484a156c1e1043f0e340b641dd84da09dc30486070c06181432785ed000a3ee47e785211f8e3e0c6ae82c508863b241658e6d03c207740d68f1483bb110c7648fcb1f72087c4f992c51fa21b1431482ad03ba19a427342cb89b2069c0b342c985fa3f0215bcd91009e41aa098c0891afa04c46ae411f835609b413b86090c9e001408f829700ce1e7435682b7275220b414a42b79aba114c9d48fbe852b0a546bd8d571eaa363a14ac45304c624147c5411f8c06173c15b884709261244493811f01ce0a52162cd5d08a63efa08fc33722b2460408f42b7a7520a620d5c38d03550aae17886b305c50a6682084531b190a5668684531b950a3e6a484531e5d06ae14784910c9e02841c983870242066c0d585450afa132c77041ab87260a3c050838703361244090864f04da09dc30486070c0618149d48295006e150c0b681aa852b174c2e7870d0ba217b4353824f000a0ff410f86c5052619c433380670f3a1d7431486211f290a4e7728f3d035a3632147c2770c0e193c14483870e16292c2a442898c9e173c91442858546042474b426388a6410a12fc4531db9096e2d39116849f41146c884532055086622f8d8c842f40d480e84571aed081e37e900925461c9a101c2031b0236642278d748407080c81984572035080e0278453209908062fd8601204d07be002939d008635ba0cac1950b4a4c2c1f78407259e082c2a1819304b5076e5e988bf01d1067e22c8d48832b16941f788210416064c211418f9b4206b40dc8ef31d3a216459b4189856e024433883aa82ff125c0bf81b9034a34ea0bfc5a91c9505462329158829314fc6a4410da082003477241058c622bba078d1b7076a04fa046c133033d007e0468219031208041ed824f003e0de41bd818f06ee0a540a48cc7042e024426484bf08160a142d192fb10f622041d1879701e20cec19e87751159007e086833d003e102c1f58189040242bc0c78105011a08640a483770d9a1032086c01f08160fac046810d06120c642cf815102920ddc857820682a3023410c8189040202442648285215e063c0ed854d0fb5007e04682190b46065417b818f251622043cb801f03120804206870b02fe0b2c99382bf071a3ed2078c8810f2e21fc3dc83a103f20f6c078815105ca0b24101419583f20624100824f032a085c0868293067906562d181ef03f2023410c818904020f6c00f928b10f621f43e7834b032a0ddc0a4809109920e2a0c4c25f031221b485c808d04324a3418c425f87d2023410c8215042e) (ReplayFast.packedGroup 6 0x18cc14b8b031a5e1d043a1828f0a9200f405b824f0e2e03e4139814318ce07bc2a88004851f0a9441985f718223c0a009c013054e048419d8bd483bb007414f8b1f07ca00a40ee819103c640fc6e78fc9025e264c166895483c70a3c2288fbf03c6372a147cdc91f72078e09784b683bf411c83b8451205907760378c81024e09d4581829f0e8630445ec401d87ca0dc400e8ead03ba2c7c0c88603222e20b4093863304ee3d0c2f7802721ce0dbc1a08f1a83bb3cbc1478d491e4a11643a38f3b1cb2069c1a6401d86e200a41f2801d02420cec4aa8bd503ba0a9c30191170dfa15220eec3190d1a077c1b8801d0242078c19d802912aa0cf410483e50a260c641e788bd07ee2c0c0ee870b07b20ecc4848deb055e10645f6835113ae081a0efc01d02420c641fe401d803a065e0938319160500760d18371067a00a41f282fd0272004c0ef80b5032e007418d431f9f1611447c4422ba04a40fc7e48f91233e389200ec01d11fa21640b484f1063d065e09c837105fa0cf41f280130052068c0ef80b500e62c7c10483d704e20c6c47e8437032e1aac821907308a240a20efc02902720dc417e833d07ca004c58f8209008e01141eb826b17da0c641f9899b0cae1a3488c8351032e41ca009c2a70e8e2f54419851b09be004c201402986e20bd421183e5085a0a9c332800f067a04e411581df00510bd634782f526a108ae115831b86321a32115c37b08ce108c1f28371085a0644153833d05fa04e405681210a860f5c11582710276135497783f506070c6c181422b8cca003c34792690455119e21183e5085a026415343e587ca4b144aa88d70b8a4ea437e82ca88ab04241518e8686e3115418c8b03024e119c1b880f688cf0c64581812708aa0312231c50d018911561aa860d0bee115418c83f516a61a3222ad253163e04d2221c415233910f62309090886f0b6460843d788360f5c217ce7b08a239da216c1811065108e1728126848b1be421683b5085e173c12282b2881711d426140c5881603121e3c0c307c20f1a210c4531b35107620e904e85e30bc479c441d842e013c6c14419868e266a206c09105ce2622205c40b204a113c81f440b818a115422d901481f703ec4c2440788f607820fbc2f303ee43ba201d3510ae50ff658180b3024d0fee7f98fe9089e3fb21f8d07320d2115482143e585ca2bba062d023207a1144832401f818a007a0c1c183003d06560ca801e8117022c00f43e39456007a07ac0f5003d045608a801e87c3127400f434d869a007a0ccc199003d0f6e247801e8107020c00f4037806e007a05fc0bf003d00be017801e878723e400f42a5854a007a1e0c863003d0efe293801e82d705ac00f43bd9236007a168c2d1003d0eee46d801e81df03bc00f43af8d06007a1d5c8dd003d0e96491801e8747107400f43a1a616007a1cec95f003d0e6e294801e871713ec00f437f9966007a1bdd389003d0de6370801e86ef2d5400f43658d46007a1afc847003d0d5e967801e86a747d400f434ba3d6007a1a4c6ef003d0d0e898801e867b16d400f433b8a72007a19bc537003d0cc62c1801e865b14f400f43218b4a007a18cc757003d0c3e2df801e861316f400f43018b72007a17ec5b7003d0bde2c3801e85e7161400f42f19e5e113c79242e99e723cbc22a8f3a85cb192c02c8b0281a3197406842db8ca6073c09e42d3a286470c05342cf97fa4bf2165d02d1b26117c83b42c988b2364a0cbc19703fd03f69d380fc82df15cc12c816e858f3b6476e84511dc50b160218eb8858319ec00f42b7834a3a0a156ca13054d0a26164828905b63eda14cc3e7216a2142144c2c905b6013c6ad4263878209f212ac7850cc204ea126c18126fd09066a481af1ac9014e13c827f00a64cf211ac235038e25b211ac08509ea06cc12a4197842200920a7c197036e04a40a740c5818a151a10acfe1003209ea045c53d01a50226045903901123672106c07b054d03f607e868d20fd07c6298853283bb0f341c690af04764e3c25991f6836f0d5c1674185854e230415941838b0a060a0adc4e320cd049e00c8650819f017c8fd8904814f00d40474069a04e41c4228904080cb1acc0a1404196f63f1a00cc0410c12181c30186050c9e001400c826f24aa050c127824b01f20c34416803d0d662a749c790ae80b70a3c792403d84c6363a00cc609000a010430386030c0a193c2e780191fee409c83e8f93008643ac3ce86ad007a0dc419b8e27221a019201ec0410c0600647fb860520fa18240028607204e010c875879d0d5a3e4c820806d10aa029c8b481848033443400c8609000a010430386050c9e173c2f680cf06e20cdc89c81ef00b600f40328e0d1c523dc46f4403d9f0e3e5c962803c80cb01946c78ff9253a4b14842405b8f56459411c87b1247e016c7fd8f871ff238347688655058e01a49628ffc80b70c346c88e2b00b63d02067c609000a010430386030c0a033c3d59165024e3ee2067c041014d02de17b8d56814f3eac7c18fbf00da19648ed833917c23f4200cc609000a010430386030c0a193c2e785ed04f20dc400c811d221a02dc15d82c3022e029c5ad40b7853a06dc3ce86ad016e3e1c42a8fec816f047414e81b70f4221143ce88490d5a02dc42a9015208a410c18680650d660dfc94d8e19153a372c24889371ee5)) (q (ReplayFast.packedGroup 6 0xcdc02f816d014e09cc0df40a7865a0cdc02f80c702da04f40538135054d029e19680d3066e01ec0e78b6102fe016423c824680bf0cb4069805f02b60b8a02fc15b065a034c089833700be029c1af832d01a60cdc0bfc69108a9017e15181b9027a047435b817f000a0aac79d803504da073c02f80611e09029e09e811d000a0aac01a81cf00c239ea01ac03513b61e7c05341bf82fe39c40e28e5882ff06e40df8f1a826b0b4497a87a88227056c04580b1027e02c419b832d026a044c0bf802f00c5056e196833702d904d619b832d01a604fc089816d09ba05fc1fa922d0335044e1af8691071602841424011826a004412581130df20bcc9bf8051186e08640ad830884333634008904108ae419a0adc1350022092c08986f905e64dfc02884ab0ade363466982192082374479e812b13260b341cf41139b1a04d4008824b19a6056c22b8cd520ce044c840833d047e143a089c15b0662044c6c6845720ce0e7c1668011049604d404a8e8306763cf40dc897c82b700448204113826a056c008824b19a6335410c8112847f0144438937f047e127a10cc33d049a04fc0c084df093e21c209ac0111b1a41c422c904080ab015409a4011a752004410c9070802300449d4907084671ef419540119b1a409c21c9067002213b483e92c5235500468ad92290b9e0042103c20709de0cdc11980690b8a0a4a119c337040e13bc11693a9049508b679e8ee5035e09dc7fb421788e60ed2103cf3d056e3b92101c121035e391a06cc075009603620efc15d0522414c80f8f43012a39f42ad81bb04ee3fc20aec15d03bd07c6226905282bb0a44836815d0346150a0f0c6b706b105767a184ef1d1213340f081a3034a06ec926804b1ffa42247748271214600141a08313007e0cac0a0815c83c341dc164904683bb0cf408941d783ba3f220e9c11302fb150c020417b8b9e049c027415f88b2347a027d0491b2a116483c4041809e057c1228041163e012c21885c502b600dc88683f116c24aa20afc15f02f601020afc17d02b601040af813301ba013c2fb906502b601042e2809d023a3f1c83386b71cc63e3c1338005053a2cec2058b4082fb010405680d282bf010405680d30082013c02580ad0276057c1358ff307b63ce41dd81af006e0c44770415f8276013c020804b07b60eec2e2815b015a05f401b86ab06220fc40af883882fb010405683bb009e012c1ed813b0e1600dc1c38311256105de4f781771551056e416804f0082210c1dd815b0fbe02b421280d304ee07c40be8037107105f6020804f04b6210c1dd815b0fbe111c0af415b809e0104212884302b61584220827702fa09d486b85db06be4ee41fb8c35234105f6020804f084a210c0ad8561088209dc250830f21ae1d04224860f1291056e02780410742210a020c041027904168378d9508ae412202ec1f5098e127a020c04f027e143415985f7105a049c319810504e601040ad851f000a017422b806d1aad0106027813f0a1a0acc0938633105a17dc08e90691f8e36248338f8f000a010414e91be82b7047428f800500ba115c6c78d570c7a363202ec11d208235ec821805d1f15041609f831d01a602340be404f88c6074c18781d708c6013c09983c10026103c563810502b620b40204105820a118a027c1d7009e388a0ebc46303ae034c101863103c20bc40e4827707f5075e0eb846283a74ea40f0404f9026074c027824901da408c7e382bf08c6080c2ec86310c5a18bc81e82df20d241b425a8b5d008241bc833827504ee00147f98717233e41ac14b87411eb1080e093846283a703b409e817b815a074a027c0ed02f6080c0278f8908b6113c7c884471f15013e7c4804f1aad080e09e826f24aa03120bdcb15018a05ec7c741d7815a04140f0417b8c66049a044c2890112004c10186b302f505ce17b817283a70a44069417b883a085c227842082ef05ec0bb8a5c8227075c089837707ce1c2c1ee81d283af0c3c19d811306ee0f9c385837909e2034c1ee822d1e85065e0bd817914a5044e0cb8acd061e0cdc19d811301a6065c52e83ff005e2a1c62a88810f2e239c0bb83871551065e1ff8375061e0cec069802f066e044c0cb81d7161a2bd41198c6f15f5075e187833b01a605e40cb83ff070e1c2c0eb81d3861e0cec19b8113072a3ba20cbc30f066e0b34286904882a30d44103411386420c3c18483310a850366472815080cb048409f80a300262d8403282a508620ed427685d30b9e062479e870720fe292c6298387153a26c408981bb03a60242032c013031201a201ec03d00ca092a009c1390cca0dc417e833d00260364419819705ca108c007800d054e0bd40a6c1d90ae605341a041978026355406c801306e2428c4198197054d02de05b803d052a24146b740d980260dc418c868d16060f3c093800d01b20f5c15382a50c1a17dc5a943d7917a233206cc31901b21a321d9c1bb1a3d0d3674081bb1fe90d060cc8409072d011e3ef85c3008e0c6e1f7819308090bbe16381a5055f10bc740428f8f561eb48b287c300ce0bbc789421d8372069469e41fba04a00140c882a7023a389411581fb04d63fd403381af0f421e6c10e41dd9f7e11447dc40298322078c7e48dcf0536024200ed075094e4112009c3e506e20cf417e8139005200740ee80130c06445c4168c81024e) (q (ReplayFast.packedGroup 6 0x541cc803b021e0b3c2248127048e007201dc6910e1600ea012c017065a0cec0128589005e4d1400986910e16043c01dca4b02124222012c909002e0cb419d868d018606240088653042e1bf4034825b20fd005e00b80ad07260ffc4aa802513360114029835710a20f3c04881ff0d5602cc01d82e7133e0a0c4db4053802e02b4012839307fe01144aa81ff01f6005c1c9870b015a00949d3804503fe1aac7f1899b07d60fdc1e7840c808b009400b8393015a0fa41fb83a900a60d941bf80ef274e29ec054804b008a0792029c01707260fa41fb83a9015a1c7c89f805305b20b74979910d0166021c0b14053802e02b4012839307fe2554056899b016609bc129870b274e0d4421e402580a60bcc0128300808b049c416863312f500ee2308fd6804b0e4c02a86ab004a0f3c428803b017202fa012c017072602b41908055022e2fb43558d9700ae1c2c89e802501124ac2012c01700a6015401280570e1602b4190811717da0114179856316260334317921e819b005c1c980570e160d9c0298055004a02b4190811717da011417985631626085202bc017072602b41908055022e2fb402280e100461aac02b88c50532284c044c0b304de02e41f84057802e0e4c1ff80ad0642015408b8bed008a03840118d97004a255418c81e7029e05c45d7844b12920e6a02ac3e9002e0e4c1fb871f227e0ffc19080ad0632015c10d833f05b21d7c886910f0dda015202bc3e900a6005c1c983f707521c7c89f83ff0ac60c641a1839d0c1a446c67d87b3089225ec383805584de04da029c017015a0e4c1ff831900aa014c1908bed022e44fc38f868d00ae09d410c40579c62166c9044055802e02b41c983ff12aa30ec073829f079e0d94428870b007623140db84471f59014e00b80ad07260ffc4aa831900a6004c6da805508c206246ed4055802e02b41c983ff12aa0c6406684c9077a058401587830b41014e0598017802e2ecc00b804d94260aca00bc15100a6005c1f3838912ce062c27481eb10a23de414c83cf0c6609a4093804d01ce1a3410c404d858210440b8401782a2014c187839309d207ac0f4895502ca015402680571212005a026c03b0dfa3d0c6b1812b024a3704705804d23cd0156274882d00aa022407e828882cb0e4c2748053061e0594093882d0c66021c05c80bf00764e9c82e8da108ae424a0b2c39303d607a40a282c10822005c7b4817080a71c2c1c4885103d607a41e783671ef2014a0a8c631072623ec0f440fd8076266a07dc98d130a03ec5a84025871e13a43558f790172009405f803b132500961c784e9198e045c7bc83ff0d5600944aa870b017202fc01d93a7212638f428b89b914b502fe3858fd71f661c747f140b9a5521a5c34c8a82804b4294012409d96061004346402582ca0cec05f9329008225542e280b906620d2c1df82e91ed213e435581170daa0fc404e81ff004a07f41a3846102a102fe0b2833b264502e61c881650676436c13a83330dce074203fca590422264a03ec04b016a01cc13d835522e20bcc4aa80c3073e0f843fd8b4e802f0cb405f801701720c841f583a107ee0f3c073822700af0c6407e4017817e25541968365047e07ac0a281a100fe01f423d827900ae1aac37e801703fe424c8088723213d08fe059819a841f0ec41fc42059cbe071c74740cd933a033456441f1859a264a075cb7f066e17da018c543026a07c4028843506a61264075803103360e0c13f825300c500c61908195077204f410288ab075a00c4107833483e3173c1218bad04fa0e0c03e819b021645320f2c44d03e2407c22d9056832f0c64187415f82be06940f24177832e05da0f2c1e51a6d067e797819f1e75082e10581450681088e3298251035e0642101c1210376080a105c2af037606420f2c23f1db9060e1d183a5030505ee1f7831b041505a676c825f1a6d035603a844710d1029654f815715b5025e73b8d1f08a639ea03cc3cf016209d413b91f700260ffa00dc01b017a01e408b80a5068a00e462680dd026622f4111817b01aa05c40b4833b012d035635581e501a905ee03c8117003602f46268133044622f406e8039068a02941e78273072605ec0b480d4848f16b454b86d9153d0356090870b01aa0f7474e8ef3034e368206ac70b07ba03547744223871a4c0a0bdc62d0d5d01e603c808307d2006c14591870c5a00641118229236a1c7c887928080370f3c00d912305160ac4134881f1239006e1e78117068a089409f801b04ea0c0a0afc15f1d01029e0df80a682bf057c73d415b80a210cc2e9878d236e056c09e813900ee12b424f833d02f5056e00685cf02b5091612e819b05fe4c7211fc4591dc508c61908308843308c404841cf8ba2173c01b86a682ff0cdc06c850682b70604219410f826a056c0bf8b61027a4884153813502fe2d840c0810e82ff04d40ad882d024e18c4126803c80071dfc001415b862a04d6058805e822700d400240c78d220424693405f866e0cb40b6832d066e044c02f80c7027a03b4069815b1aba2ed400282ab1a3e029c09a86b30bf600fc14e81cf08e209b44ed8d7b1ade355c3ce87a50c560b1403691a322ce135c22e843f0902121c132415b865a034c19b815a818f034c0b680c71aba04d40adc2a31a3d04d635b8d8a818f09cc053cd650766352202fc32d01a6) (ReplayFast.packedGroup 6 0x2dc11c827701320c1c8938cf31fee02fc9b140578082001c0d540038016000a027c0f9035e06ec0b485df012d002e032804f0082002c003812100ae060407884310b4e05fc0ae40658016015c0c0842d086244345b0404f80160d5402b804f050201761c38a4a809f0104005874700ae01ac003804f00960ed406c809905fa10c452584df047a04e42b981cf075e22f403280c101d1002e0058041000e01740358139030215b41678a47124a035c193405d8082001c2a1806b027230b40fb800b0a1a015c003832700ba04ec0348b6101a600dc1a281950e16292c0ae4069806e1aaa005c00701a604fc03581390a1a015c0cf81810082001c00588a3093e056c9c6815e801704f4003916d00d2002a035c041000e07740be406980ee146a02bc24d0082049c1b0800701a6025420981dd09be13b401b81390302015c43881f700d2127c02e81f3064e018c28d406984b6001c069813f044a09dc13a80a1032a336c6da8a9d1496077c7a180690b1606ec0418e6880d32cec1668b4080af30b4172404f8162013a024c273056500a600380d3009e012418780291dd63d140d281af1ffe09dc004807509fe3a2a014c029009f001c0e94029800e013c024804b08d202d47b78073005209dc0358069239a0124027846900963dbc05a8073005209dc035805700d101ae024804b1ede02d4234927b0c2210c45c38997078e048a034c0691ed639fc7c68e2120c241640358fc480d301a47178e8b1f36422c0028fd300d708cc4254069a13638ec7ce8f7b1d2a3f74195862b1eed00a60148049009e3bac002830f249a150c266892f1d16059c84540298092012c05a846900521c3c5c3404f809209c40274057970e00a2027c007009209d403e8469170e49349288ffe8093012402b8643009e01a46ca845f205e4b14846871303da422a034c0570c86013c024863b1b2a117c817908d1782001c07f40579b2a0124775907900ae025474593a92092096c84684170c66024c7cd4057a75204c2024c105275241bc83c84391b29011e00380d2808701bc106403b98461a5c03f402992aa030c1e287fb10b1004e26383e28013075c0568003018a04e419e80070a860a9c0048069001e004c646868f00e2096401d4013818a02b4001895500260a9c5f6802900e20b1c0218007078a034c1c682228087001c01dc03b01a500a60018007054e11bc05a8015033200ec4b840138322001c153806f191a02a40f1812f03e240fa004c003000e0a9c332800900de3dbc64680490abe00a400240098cca02b400189550322001c1538009002604a44cd815500861adc166843b008e12a43af897d191a05740388509058d011e00382a7024226441828c8d00e601c47c882c702f20402009ce1908a23892004d0251c2e1adc094899a800702b409c80c5067a001c2a18331054e04740eb80a30006004c034805704a209ac138806b008e0d0415782d503ea1384002829d001200fc80a90251f121adc0368bab11aa40a415f86611c2d01ae062800701a602b401d82c7054e015c128827104d6000c009806903ae047409c833d0a86001414e8009194640548128f8904b201ac17682552051015e00380d3054e028c0408190801303140568191023a075c001801300d20a9c0038543067a04e4004813300861144069822f053a08ac0fd826b058e011c1a640439c3240fc35b80430efa0012021c2a704ce273c18f400980d2075c06282a70012372c2498ac70d6e40fa004c099001204ec2fc800701a6028c19884cd08a20c14563811f16b20014330827104b2053420d4003818a0a9c04c81d7015a04e419e80070a861334248800b00ae09c400280030c02047c021841f00d21fac05f8763248602a2001c2a7018a015c138800504d60264005849103ae04740568139067a001c2a19025063e000c3d591652352372409980bf1c2e0784034400380064094153805704d60c7c03681d710aa45a415d86ab2051000e153805704e2001415380c5000e150c056833d0272026400580b3017e372c24881d7023a0a6c06680030f4102ce06280070322150c26680b300d1033692191a92031015e062800701a60a9c05182510446015a05fc331094a126c93440b3a02a40fc2f9849103ae0a9c33286b7023e12a4002813304ce38644e78f8a815b41240c6902e8153372c6e784511b9102261bc80c281070ccc1c2830b061a0a844d84081835e015e10582c680ab1b6c88e92730a2100ae37e85a1005606a429740539b2636242808d7a808b0c840bd403b85de0642012c2a313e5002e0fa800b094a020200ec247043a16aa00bc05b27520522003c045004a007400b832d0676001c093882d1ef24cd412380b92105001e003803b0726007435580b920e61c6c7fc4007804a0e4c00e8017065a0cec003825b0b4e44cc05c90731ff21c84841404587ba1c2c01dc01d0d5602e48424025863249d200ec3e906ee009400b801d07124dc496d825303b21f2a00ec01d004b0fa400b832d024e20b431990ed25b5007600b833b1ed200ec022801d004a3f3c83e86b720e9011600b833b1ed21a4200ec017067600749a28690803b1c2c00e80c3268a011437e9088808b0fa487e8017065a11240938025802e0cec00e89d701ca1c2c7ea401d804a005c196833b0b1200bc9a283d5010604e419e869103ea)))) (q (q (ReplayFast.packedGroup 6 0x6637e800e802f0c643fd4011800e150a007c00f008e001c0bb400f8e16001c0cd8ee8801718ec29640058156027c0164003801e04f409f80bd0016000c08d807b0009000e0078007005e034c01b83190006002c7b4816d0d22004400e401587ce0db41fb4003800602c46a48015010a04f44968004802b005400c8085027e04f405e80170006008415980f700f62dfc25182628043005400c8085027e04f405e8017001603ac02182a7023644f401083ed06e60edc53d4021810a04f409f801701d6010c153913d0b610056042813f002e005402680eb0559005600c800701a6005413682348033021409e813f017a002c01c800701bd005e007813f027a005c79c8d49008e06d40e08ead0bbe396200bc017000600142368d48802f000c042801708ca001200bc13d027e02f400a8003026a002c153804305b644f408d8b611e8604b45254015800611ac002400b82161aac08580b900160eec00186bd008a1c2c00c816b000e02845258f430162063a005c003016202841bd800b05ee001c090800302d604fc1c58017002a196c1c6802502120814063401786f6002c00382fd07fe47241c381da802b04f4046813e80170d2c0018017026a002c1a58003002a011400b813502d608c447883190e16001c001816b02da028401281090037292c74f4017864207cc00d8023002a0bec007813f01d201641e9801707d6336c1c590e518660aa49278c61256d005e00d80150046003c09f80e901a20a344a3400b8016005a00dc00706f63de4130819c8017000c0058103020e026c0c3401785ea000c0b5832103e61a3439780210ae5004600380df00c5001600780170022011c002801a80230014008800f0565004600180b1008e001400b8d89002234dc0d88d48802300142038607000e00440cd88bf06a60d2a008c011002e00140578d5700da18ac001833906ba014c28a401b9b1235940e48d48800b006400b8005001e34dc013801b1aca000c19b80071a92069468f838302d9009e1ba82410031006e38583dd1b25001600180050162006424680a6800b005c008801b000611dc09f800304e611dc1368d57000e034c001847708e207bc002806d1ade357409e85df1a3e009c3d5885522d20aec3558d8e804f18043f29165046e120a00dc003066e001c05882a7006204fa00bc0110006001c0428027008e00f419b813f002e006c153803181d600c200dc26d04e6021409f813d0bbe00d4315822100ee032407680610006001c08e939d011e006c3b8876f06721ab48d1819d10aa10fc22e81410b321d8424482870176202425d8693019e0b846034017807a009c00b801100c2000c01f847104e600149ce826d006500fe00b8047007a3ab40dc8e471d92021409f802700220184001811d030a017c7728325022500f60238017007a3b840e38eac807b009c04282b30022000c01e803f06620bcc5ba813e807f001c1a5819a807b02bc19c835d007a09cc9ce403d823a006c7c782d71f31006e0308003023a006a01ace6b03723c1a019c003023a023c3b891651d923b64760803505a6019c0678ee509220a5c9418ee6804f001c0698017006607140138eac8067005c7688027810a04f409f85df037d005e00b8047035a06cc78d401ba3f6196200bc085002e4e74019804900060cdc00c81ad000e486472c40198116000a00bc047035a06d479c81a7035a004472c8003066e018408e808f0ee24594003816d00060c1c1948325000a464c11c86010bfe41d4238902a8023003c6bd8007027a3cbc09f80d3035a06e476e85df1cf5003e058800280174d5c001c50d0006049c00782e506be000c093800f05ca20b4005801104ee00f412d827700ba1522008c011002e002c02d4017802e000c093800f05ca18cc416800b023a09d478a8f07180e3cfc797800510aa095c14e828e802f000c093800f05ca3cf2008c0410006049c00782e50bb2001c069806b02720ffc67f82fd0022028c03c801702762ba42b9814d124a06247fb820719da080a00bc00f0006004403c80a300820ffc17e8cff0272049c172800701a601ac099818918623fdc06081af029a3b92008c00701a6002c027813e801f000c09385d90032002c035800f095204ec09f8277075e1a2487f83eb0035003e0208003105a0bcc0938633001601ac00380d701b604e400780171e2a026409983270f8a0b7c2f789250ae6126c0138f3f04ae2d72007c041000620b406b803f00ca015c09c80db05e6049c31985db0032002c0358007000a01a40a381ef016e025c95087ab049e45942ff89db0472003c0088307093605ba034c04100ae001400180d7007e019409c80db05e612440938633001601ac003809902660c9c3e289250ae6126c03481451cf639dc7358e832782378a034c00b0402000c41681270c660b0c16f800701a605f454584cd045a1acc08f902880cb000c00380d30016050c13b83271f5615dc0d781451d9100fe001800701a6002c01f8f15028606ec13b8faa80af000c00380d3001609d4139805b009f013c09e403f82a6000c00380d3007e09d413980a6807f001406d80dd0082000c41682f3024e18cc005806b000e024414e800f007e40a46529027093615cc49282b9017100fe0078005007e054c2488003024e18cc416800b00d6180402b810d02b21f843f586ad0ec6) (ReplayFast.packedGroup 5 0x42bc1b2829f004e22f454b8a8f079e2bfc75f803e804f0f0c348868d06b601141238de0802b1bf40274007808e00cc00381f9002a072c0138c95155a25d437a80cb222100560198037000f005400389ea802b00540198735171a00f200acad3002a001c4f58ad1012200cc01a83ab15050056003805b00522e6c520801500663c52014c00706320d7c56889eb0052199400a8351006605d4360879522c5016e0038031159627ac01987d11599016611d84288007000c04440578006110a02ac00301a9014e00182b48003148c000405180060452027c2bd0001013600184ce8093000c7b7404580060732021c323000101060018b5a807f000c4aa403d8006030a01dc0030fa900e69a680008033006464f40378232000201acc73000100ce10880008057000c05a402781e6000200ac2eb0001004600c8308801f0064008400b8006049c319800716b609dc043400180320ebc001899700023de463d800e8003000c000800702422644005858100aa262a008c8991aaa0822005c003133900060058000801b00641d0400b80320e8400c800300160ebc19b8047132e22f40488003133a000c29286fd13360f2c109802b1ef2270a005c0031336265c37e838702720d44006800b002a000c4cd8351008e096c00480270835002e1f3925506d2002c1b7400d802200d401b80330ca64ea4006863b059500ce0018365008e001c004825b006642dc5ad4037803207cc21584df069e060a01ac003070e011c1f38007048a110c0198009033e07541a6403380060e1c12d882d0e1207fc2854001801e000c4c6801900060dec003899b00660d2407a899700021b3475f8f69138500ce00c800307be0d9407683eb06f6001c179899b027203d44cb800111561b3424288c71ed22702018c0190691003e00193a7001d00be00c800300a2127c0714001800e0002016c3371659009e003870e804b0c1c003816d0d22009405282471d0d009601283070d222b041238ad906fa19b4013802515b22b043368307048e00b43488f4f1606492c2b48916805b2b04183824707922b6439f88730ece19b42c0837d0d22009c55387c9037a2cfa013c387117a1a3480740258dbe055c1838691000e05b4743401d8d1a06246d240198006009c4cd8019003a001c190803b210e000c190802713360074003803b008e00942928019067a41a2013c003003a0c84013800f117a011c00c800700fe4614048869705d63f32013c6fd0049006601286ab07d21d7c00c83870af500960018024803b000c00e802581860f44222832100430f74007401d8032007419e91d6803b007402340198642006200ec5251e71)) (q (ReplayFast.packedGroup 4 0x1b2400081a3002e0be437483810a8223641cb87df004607d42638013005a0164213809d005e010c18b81c28013003438586c90012003c2a088d8801f003400483cd0e160f9c364800103460e5c20a807106c61f7c1ae802303ea109c30d8c150632083a004d3630011003600081a300420f9c005800d072e1f7c17f838706d6099c08891e50d21003600580010042175434882f706320042005c03100090026348917f07a20c640b94005800200840d1800100ae0e1c02a92b1034601cc137802b00960022000c1a300020dec029838706ca012402583eb245a01541d3800904b609bc1b54001801a0fac00c837b078607cc0d1800f003a009c002819d02960004005822901e9002e183800a8003007400683070001003e00683c3001e0dec0068307034602ac37983c3004e001434882a302121c2c00d401d87860034007c031004900361bd801d000a068c63f814b17a60f0c013836503e601447b480010452002e348870b048e0f746804001804e0f0c34883650436091c0008fce800b0dec1b28193001600340028473003d002e1b281a30092012c007800b0011009e1bd8365034600c402980490856003c020800904b642da00ec3eb215e009c01883c306ca0a7c1bd81a30076014c45e83870d1a0d6c0228dad003a06ec6e3402787d6) (q (ReplayFast.packedGroup 2 0x82001c005004222f40d1804d000500161c580038072000600380010016296c0028379000600240068a510a32298a006c3cd12760082004c001001600140d187df001a05b41e680090041003600581a3043d002617c832f11b10016006800f0b3600140048337032d003e003800500120cdc006870b07ce) (ReplayFast.packedGroup 1 0x238003000a1c2c1e1803d00020052002c02100070e1c0018001014d000e00280031ef2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33453 : (runProg 6 (evenMask 217) (s33453,get4 s33453 0) p33453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h40 h60 h63 h64 h78 h80 h84 h88 h96 h103 h104 h107 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s33453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,Z7712,(R u1 Z3 1)⟩,⟨Z748,(R Z4931 u107 107),Z748,Z748⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z6126,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u49 Z2532 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3885,(R (R (R Z7811 u40 40) u64 64) u104 104),(R u65 Z130 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5106 u14 14) u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1869 u104 104),(R Z6446 u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2778,(R (R Z7266 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z325,Z4314,Z325,Z325⟩,⟨(R u93 Z1293 93),Z5253,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z6704,Z2197,Z2197⟩,⟨(R u60 Z3009 60),(R (R Z7410 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z533,(R Z4745 u107 107),Z533,Z533⟩,⟨(R u96 Z1440 96),Z5667,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2337 45),Z6851,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3382,(R Z7567 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R Z7740 u64 64),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4981,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,(R (R Z6202 u40 40) u104 104),Z1749,Z1749⟩,⟨(R u49 Z2586 49),(R Z7144 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z178,(R (R Z4052 u14 14) u78 78),(R Z7851 u64 64),Z178⟩,⟨Z1114,(R (R Z5128 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1969,Z6536,Z1969,Z1969⟩,⟨(R u63 Z2807 63),(R Z7291 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z355,Z4374,Z355,Z355⟩,⟨Z1343,Z5426,Z1343,Z1343⟩,⟨(R u60 Z2250 60),Z6757,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3067 60),(R Z7440 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z564 u107 107),Z4774,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1477 29),Z5958,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2397 45),Z6879,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3491,Z7628,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R (R Z7771 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z923 84),(R Z5034 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1791,(R (R Z6301 u80 80) u88 88),Z1791,Z1791⟩,⟨Z2626,(R Z7173 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4136 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R (R Z5158 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u45 Z2084 45),Z6580,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7324 u40 40) u104 104),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z406,Z4462,Z406,Z406⟩,⟨Z1370,(R (R Z5495 u107 107) u120 120),Z1370,Z1370⟩,⟨(R (R Z2291 u107 107) u124 124),(R Z6779 u80 80),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3195,(R (R (R Z7465 u40 40) u80 80) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z580,(R Z4830 u103 103),Z580,Z580⟩,⟨(R u93 Z1498 93),Z6018,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6980 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3546,(R Z7653 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R Z7795 u64 64),(R u1 Z92 1)⟩,⟨Z980,(R (R (R Z5069 u14 14) u78 78) u120 120),Z980,Z980⟩,⟨Z1838,(R (R Z6370 u40 40) u104 104),Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4171 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1198 u88 88),(R (R (R Z5181 u14 14) u78 78) u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2165,(R (R Z6624 u40 40) u104 104),Z2165,Z2165⟩,⟨Z2971,(R (R Z7370 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z495,(R (R Z4636 u103 103) u120 120),Z495,Z495⟩,⟨Z1401,(R (R Z5573 u107 107) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2318 109),(R Z6825 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R (R Z7514 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z607,(R (R Z4907 u14 14) u78 78),Z607,Z607⟩,⟨(R u29 Z1567 29),Z6074,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z7028,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3632,(R (R Z7681 u64 64) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3688,Z7719,(R u1 Z8 1)⟩,⟨(R Z772 u80 80),Z4959,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6140 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7114 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z159,Z3976,(R (R Z7815 u40 40) u104 104),Z159⟩,⟨(R u29 Z1057 29),(R (R Z5110 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1886 45),(R Z6470 u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2782 u120 120),(R (R Z7270 u40 40) u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z332,Z4332,Z332,Z332⟩,⟨Z1316,(R Z5287 u103 103),Z1316,Z1316⟩,⟨Z2209,(R Z6712 u64 64),Z2209,Z2209⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7418 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z539,(R (R Z4754 u14 14) u78 78),Z539,Z539⟩,⟨(R u96 Z1445 96),(R Z5693 u107 107),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2360 109),(R (R Z6856 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,(R (R Z7589 u40 40) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7744 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z6232 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R (R Z7148 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z182,Z4070,Z182,Z182⟩,⟨Z1127,(R (R (R Z5132 u14 14) u78 78) u107 107),Z1127,Z1127⟩,⟨(R Z1973 u104 104),Z6546,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7297 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z361,Z4402,Z361,Z361⟩,⟨Z1349,(R Z5437 u107 107),Z1349,Z1349⟩,⟨Z2255,Z6762,Z2255,Z2255⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7447 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z568,Z4804,Z568,Z568⟩,⟨(R u93 Z1486 93),Z5974,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2448,(R Z6932 u80 80),Z2448,Z2448⟩,⟨Z3498,(R Z7633 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R (R (R Z7775 u40 40) u64 64) u104 104),(R u65 Z64 65)⟩,⟨Z936,(R Z5045 u107 107),Z936,Z936⟩,⟨(R Z1815 u107 107),(R (R (R Z6318 u40 40) u80 80) u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u60 Z2645 60),Z7181,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z247,(R (R Z4144 u14 14) u78 78),Z247,Z247⟩,⟨Z1169,(R (R Z5163 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u109 Z2128 109),(R Z6600 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4490 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5526 u107 107),Z1382,Z1382⟩,⟨(R u45 Z2298 45),(R (R (R Z6785 u40 40) u80 80) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3208,(R Z7471 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z584,(R Z4860 u103 103),Z584,Z584⟩,⟨(R u29 Z1507 29),Z6034,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R (R Z6993 u40 40) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3566,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R (R Z7799 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R u84 Z1019 84),(R (R Z5090 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1848,Z6384,Z1848,Z1848⟩,⟨Z2738,Z7213,Z2738,Z2738⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4176 u14 14) u78 78) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1211,Z5208,Z1211,Z1211⟩,⟨Z2174,(R Z6652 u64 64),Z2174,Z2174⟩,⟨Z2992,(R (R Z7375 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u78 78),Z4666,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1407,Z5610,Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z6834,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R (R Z7531 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4912 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6086,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2519 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R (R Z7689 u40 40) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7728,(R u65 Z19 65)⟩,⟨Z782,Z4964,Z782,Z782⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z7122,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3994,Z7821,(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6494,Z1924,Z1924⟩,⟨(R Z2786 u120 120),(R Z7277 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z347,Z4342,Z347,Z347⟩,⟨Z1325,Z5296,Z1325,Z1325⟩,⟨Z2215,Z6729,Z2215,Z2215⟩,⟨(R (R Z3051 u107 107) u127 127),(R (R Z7423 u80 80) u88 88),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z546,(R (R Z4759 u14 14) u78 78),Z546,Z546⟩,⟨(R u84 Z1453 84),(R (R Z5764 u103 103) u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2383 45),(R (R Z6860 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,(R (R Z7606 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7748,(R u1 Z36 1)⟩,⟨Z901,(R Z4998 u120 120),Z901,Z901⟩,⟨Z1761,(R Z6246 u88 88),Z1761,Z1761⟩,⟨(R u113 Z2604 113),Z7152,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4101,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1142 u88 88),(R (R Z5148 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1989,Z6558,Z1989,Z1989⟩,⟨Z2841,(R Z7301 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z370,Z4422,Z370,Z370⟩,⟨Z1356,Z5445,Z1356,Z1356⟩,⟨(R u60 Z2259 60),(R Z6767 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7454 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z572,Z4811,Z572,Z572⟩,⟨(R u93 Z1490 93),Z5992,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u40 40) u64 64),(R (R Z6945 u64 64) u80 80),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,⟨Z3505,(R Z7638 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,Z7779,(R u65 Z68 65)⟩,⟨Z962,(R (R Z5060 u14 14) u78 78),Z962,Z962⟩,⟨Z1821,(R Z6334 u80 80),Z1821,Z1821⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7189 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1174,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z1174,Z1174⟩,⟨Z2150,(R (R Z6608 u40 40) u104 104),Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R (R Z7345 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,(R Z4500 u120 120),Z455,Z455⟩,⟨Z1388,Z5546,Z1388,Z1388⟩,⟨(R u45 Z2305 45),(R Z6790 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7484 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z593,(R Z4878 u103 103),Z593,Z593⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6048,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2507 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3579,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R (R Z7803 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),(R (R Z5095 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1858,(R Z6402 u88 88),Z1858,Z1858⟩,⟨Z2750,(R (R Z7240 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z308,Z4194,Z308,Z308⟩,⟨(R (R Z1226 u20 20) u32 32),Z5220,(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2178,(R Z6672 u64 64),Z2178,Z2178⟩,⟨(R Z2996 u124 124),(R Z7391 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4733 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1411,Z5620,Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z6841,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,(R (R Z7541 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4916 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1593 93),Z6096,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R (R Z7070 u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3645,Z7703,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7735,(R u65 Z23 65)⟩,⟨(R (R Z798 u14 14) u32 32),(R Z4973 u107 107),(R (R Z798 u14 14) u32 32),(R (R Z798 u14 14) u32 32)⟩,⟨Z1734,Z6178,Z1734,Z1734⟩,⟨(R u49 Z2576 49),(R (R Z7137 u40 40) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z173 84),Z4004,Z7840,(R u84 Z173 84)⟩,⟨Z1096,(R (R (R Z5121 u14 14) u78 78) u107 107),Z1096,Z1096⟩,⟨Z1957,Z6525,Z1957,Z1957⟩,⟨(R u63 Z2796 63),(R Z7286 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4356 u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1335,(R Z5308 u120 120),Z1335,Z1335⟩,⟨Z2246,Z6751,Z2246,Z2246⟩,⟨(R u60 Z3060 60),(R (R Z7430 u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z560 u107 107),(R (R Z4763 u14 14) u78 78),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u29 Z1470 29),(R (R (R Z5824 u103 103) u107 107) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2393 45),Z6864,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3469,(R (R Z7610 u40 40) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R Z7753 u64 64),(R u1 Z40 1)⟩,⟨(R Z907 u20 20),(R Z5029 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,(R (R Z6264 u40 40) u104 104),Z1770,Z1770⟩,⟨(R u113 Z2614 113),Z7161,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4124 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R (R Z5152 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1999 u40 40),(R (R Z6570 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7312 u40 40) u104 104),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4446 u107 107),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1360,(R (R Z5482 u103 103) u107 107),Z1360,Z1360⟩,⟨Z2281,Z6772,Z2281,Z2281⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7461 u40 40) u80 80) u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z576,Z4819,Z576,Z576⟩,⟨(R u93 Z1494 93),(R (R Z6000 u40 40) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6963 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3540,(R (R (R Z7644 u40 40) u88 88) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3847,(R Z7786 u64 64),Z88⟩,⟨(R u84 Z970 84),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1828,Z6362,Z1828,Z1828⟩,⟨(R u49 Z2688 49),(R (R (R Z7194 u40 40) u80 80) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z285,(R (R Z4164 u14 14) u78 78),Z285,Z285⟩,⟨Z1193,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1193,Z1193⟩,⟨Z2156,(R (R Z6616 u40 40) u104 104),Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R (R Z7354 u40 40) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4608 u120 120),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1394,(R (R Z5560 u103 103) u107 107),Z1394,Z1394⟩,⟨(R u109 Z2314 109),(R Z6819 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7501 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z600,(R Z4894 u120 120),Z600,Z600⟩,⟨Z1553,Z6062,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R Z7671 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R (R (R Z7807 u40 40) u64 64) u104 104),(R u65 Z126 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5100 u14 14) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1865 u104 104),(R (R Z6420 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2768,Z7254,Z2768,Z2768⟩⟩,⟨⟨Z315,(R Z4224 u103 103),Z315,Z315⟩,⟨(R u93 Z1281 93),(R Z5231 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,Z6693,Z2185,Z2185⟩,⟨(R u60 Z3002 60),(R Z7398 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z519,Z4739,Z519,Z519⟩,⟨(R u60 Z1417 60),(R Z5638 u107 107),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),(R Z6847 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3363,(R (R (R Z7545 u40 40) u64 64) u104 104),Z3363,Z3363⟩⟩,⟨⟨Z724,Z4924,Z724,Z724⟩,⟨(R u96 (R Z1654 u88 88) 96),(R Z6110 u80 80),(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R u49 Z2528 49),(R Z7080 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3656,(R (R Z7708 u40 40) u104 104),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,Z7714,(R u1 Z4 1)⟩,⟨Z750,Z4932,Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6130,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z7101,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z139,Z3886,(R (R Z7812 u40 40) u104 104),Z139⟩,⟨Z1042,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1042,Z1042⟩,⟨(R Z1870 u104 104),(R Z6458 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2779,(R (R Z7267 u40 40) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z328,Z4318,Z328,Z328⟩,⟨(R u93 Z1299 93),(R Z5271 u107 107),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,(R Z6706 u64 64),Z2198,Z2198⟩,⟨Z3015,(R (R Z7411 u80 80) u88 88),Z3015,Z3015⟩⟩,⟨⟨Z534,(R Z4747 u120 120),Z534,Z534⟩,⟨(R u84 Z1441 84),(R Z5674 u107 107),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2356 109),Z6852,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3385,(R (R (R Z7570 u40 40) u88 88) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7741 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4982,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,(R (R Z6204 u40 40) u104 104),Z1751,Z1751⟩,⟨(R u49 Z2587 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4054,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1117,(R (R Z5129 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1970,(R (R Z6538 u40 40) u104 104),Z1970,Z1970⟩,⟨Z2810,(R Z7293 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z356,Z4375,Z356,Z356⟩,⟨Z1344,(R Z5427 u120 120),Z1344,Z1344⟩,⟨Z2251,Z6759,Z2251,Z2251⟩,⟨(R u60 Z3068 60),(R Z7444 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z565,Z4779,Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),Z5962,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6893 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3493,Z7630,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R (R Z7772 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z924 84),Z5040,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z6302 u80 80) u88 88),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2628,Z7177,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4138 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1158,(R (R (R Z5159 u14 14) u78 78) u107 107),Z1158,Z1158⟩,⟨(R u45 Z2090 45),Z6586,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2893,(R Z7332 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),Z4464,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,(R Z5499 u120 120),Z1374,Z1374⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z6782 u80 80),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3199,(R (R (R Z7466 u40 40) u80 80) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z581,Z4831,Z581,Z581⟩,⟨(R u93 Z1499 93),(R Z6026 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,(R Z7658 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R Z7796 u64 64),(R u1 Z99 1)⟩,⟨Z988,(R (R Z5071 u14 14) u78 78),Z988,Z988⟩,⟨(R Z1843 u40 40),(R (R Z6372 u40 40) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2731,(R (R Z7207 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4172 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1199 u88 88),(R (R (R Z5183 u14 14) u78 78) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2166,(R (R (R Z6628 u40 40) u64 64) u104 104),Z2166,Z2166⟩,⟨Z2978,(R (R Z7371 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z500,(R Z4652 u107 107),Z500,Z500⟩,⟨Z1402,(R Z5577 u120 120),Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R Z6827 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,Z7517,Z3328,Z3328⟩⟩,⟨⟨Z611,(R (R Z4908 u14 14) u78 78),Z611,Z611⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6078,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),(R (R Z7045 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3633,(R Z7683 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,Z7720,(R u1 Z11 1)⟩,⟨(R Z773 u80 80),(R Z4960 u107 107),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6142,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7116 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z3978 u14 14) u78 78),(R (R (R Z7816 u40 40) u64 64) u104 104),(R Z162 u20 20)⟩,⟨(R u93 Z1070 93),(R (R (R Z5111 u14 14) u78 78) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z6477 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),(R (R (R Z7271 u40 40) u64 64) u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z334,Z4336,Z334,Z334⟩,⟨Z1321,(R (R Z5288 u103 103) u120 120),Z1321,Z1321⟩,⟨Z2210,Z6722,Z2210,Z2210⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7419 u80 80),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z541,(R (R Z4755 u14 14) u78 78),Z541,Z541⟩,⟨(R u84 Z1447 84),(R (R Z5694 u107 107) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2361 109),(R (R Z6857 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3424,(R (R Z7597 u40 40) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R (R Z7745 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4992,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z6234 u80 80),Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R (R Z7149 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4074,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1128,(R (R Z5133 u14 14) u78 78),Z1128,Z1128⟩,⟨(R Z1974 u104 104),Z6548,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7298 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z364,(R Z4406 u120 120),Z364,Z364⟩,⟨Z1353,Z5438,Z1353,Z1353⟩,⟨(R u60 Z2256 60),(R Z6764 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7450 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z569,(R Z4805 u103 103),Z569,Z569⟩,⟨(R u93 Z1487 93),(R Z5982 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6934 u80 80) u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3500,(R (R (R Z7635 u40 40) u88 88) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7776,(R u65 Z65 65)⟩,⟨(R Z957 u20 20),(R Z5052 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z6320 u40 40) u80 80) u104 104),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R Z2651 u20 20),Z7183,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z259,(R (R Z4151 u14 14) u78 78),Z259,Z259⟩,⟨Z1170,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1170,Z1170⟩,⟨(R Z2133 u107 107),(R (R Z6602 u40 40) u104 104),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u113 Z2928 113),(R Z7336 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4492 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5527,Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R Z6786 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3209,(R Z7475 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z585,Z4871,Z585,Z585⟩,⟨(R u29 Z1509 29),Z6038,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R (R Z7001 u40 40) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3572,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R (R Z7800 u40 40) u104 104),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),(R (R Z5092 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1852,Z6386,Z1852,Z1852⟩,⟨Z2747,(R (R Z7219 u40 40) u104 104),Z2747,Z2747⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4182 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1217,Z5213,Z1217,Z1217⟩,⟨Z2175,Z6658,Z2175,Z2175⟩,⟨(R Z2993 u124 124),(R (R (R Z7376 u40 40) u64 64) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4668,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1408,Z5612,Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z6835,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,(R Z7538 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6088,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2521 113),Z7061,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,(R Z7696 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,Z7730,(R u65 Z20 65)⟩,⟨Z784,Z4967,Z784,Z784⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z7124,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3996,Z7828,(R Z166 u20 20)⟩,⟨(R u93 Z1083 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z6498,Z1943,Z1943⟩,⟨Z2787,Z7279,Z2787,Z2787⟩⟩,⟨⟨(R Z348 u103 103),(R Z4346 u107 107),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1327,(R Z5298 u107 107),Z1327,Z1327⟩,⟨Z2242,(R (R Z6740 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u60 Z3054 60),(R (R Z7424 u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z550,(R (R (R Z4760 u14 14) u78 78) u103 103),Z550,Z550⟩,⟨(R u96 (R u84 Z1456 84) 96),(R Z5766 u103 103),(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,⟨(R u45 Z2384 45),(R (R Z6861 u40 40) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3463,(R (R Z7607 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z7749,(R u1 Z37 1)⟩,⟨(R Z904 u20 20),Z5000,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1762,Z6254,Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z7156,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4108 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1143 u88 88),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1994,Z6560,Z1994,Z1994⟩,⟨Z2844,(R Z7302 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z380,(R Z4438 u103 103),Z380,Z380⟩,⟨Z1357,(R Z5448 u107 107),Z1357,Z1357⟩,⟨(R u60 Z2261 60),Z6768,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7455 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z573,Z4814,Z573,Z573⟩,⟨(R u93 Z1491 93),Z5996,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2461 u40 40) u64 64),Z6948,(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,⟨Z3506,(R Z7639 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,Z7780,(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R (R Z5061 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1822,(R (R Z6346 u64 64) u80 80),Z1822,Z1822⟩,⟨Z2681,(R Z7191 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z273 u14 14),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1186,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1186,Z1186⟩,⟨Z2151,(R (R Z6610 u40 40) u104 104),Z2151,Z2151⟩,⟨Z2942,Z7346,Z2942,Z2942⟩⟩,⟨⟨Z459,Z4506,Z459,Z459⟩,⟨Z1389,(R Z5547 u120 120),Z1389,Z1389⟩,⟨(R u45 Z2306 45),(R (R Z6798 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7485 u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,(R (R Z4879 u103 103) u120 120),Z594,Z594⟩,⟨(R u93 Z1531 93),Z6050,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z7012 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3581,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R (R Z7804 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z5096 u14 14) u78 78) u107 107),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1859,Z6410,Z1859,Z1859⟩,⟨Z2754,Z7241,Z2754,Z2754⟩⟩,⟨⟨Z309,Z4200,Z309,Z309⟩,⟨(R (R Z1227 u20 20) u32 32),Z5223,(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2182,Z6676,Z2182,Z2182⟩,⟨(R Z2998 u124 124),Z7393,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),Z4734,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,(R Z5621 u120 120),Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z6842,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,(R (R Z7542 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4917 u14 14) u78 78) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u96 Z1639 96),(R Z6098 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2525 49),(R (R (R Z7074 u40 40) u80 80) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3647,(R (R Z7705 u40 40) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7736,(R u65 Z24 65)⟩,⟨(R Z799 u14 14),Z4974,(R Z799 u14 14),(R Z799 u14 14)⟩,⟨Z1735,(R Z6186 u88 88),Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z7138,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z174,(R Z4034 u120 120),(R Z7841 u64 64),Z174⟩,⟨Z1107,(R (R Z5122 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1960,(R Z6530 u64 64),Z1960,Z1960⟩,⟨Z2797,Z7287,Z2797,Z2797⟩⟩,⟨⟨(R Z352 u103 103),Z4362,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1336,Z5418,Z1336,Z1336⟩,⟨Z2247,Z6753,Z2247,Z2247⟩,⟨(R u60 Z3061 60),(R (R (R Z7436 u40 40) u80 80) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z561 u107 107),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u29 Z1471 29),(R (R Z5833 u103 103) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6865,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3471,(R (R (R Z7611 u40 40) u64 64) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,Z7757,(R u1 Z41 1)⟩,⟨(R u84 Z920 84),(R (R Z5030 u103 103) u107 107),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1773,Z6266,Z1773,Z1773⟩,⟨(R u113 Z2615 113),(R Z7162 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z218,(R (R Z4130 u14 14) u78 78),Z218,Z218⟩,⟨Z1148,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1148,Z1148⟩,⟨(R Z2001 u40 40),(R (R Z6572 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2862 u64 64),Z7318,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4448 u107 107),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1363,(R (R Z5484 u103 103) u120 120),Z1363,Z1363⟩,⟨Z2283,Z6774,Z2283,Z2283⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7462 u40 40) u80 80) u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z577,(R Z4820 u107 107),Z577,Z577⟩,⟨(R u93 Z1495 93),Z6002,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),(R Z6971 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3542,(R Z7645 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,Z7787,(R u1 Z89 1)⟩,⟨(R u84 Z971 84),(R (R Z5066 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1832,Z6366,Z1832,Z1832⟩,⟨(R u113 Z2708 113),(R Z7195 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,(R (R (R Z4166 u14 14) u78 78) u107 107),Z286,Z286⟩,⟨(R Z1195 u88 88),(R (R Z5176 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2157,(R (R Z6618 u40 40) u104 104),Z2157,Z2157⟩,⟨(R u60 Z2959 60),Z7360,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z483,Z4616,Z483,Z483⟩,⟨Z1395,(R Z5561 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2315 109),(R Z6820 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z601,(R Z4899 u120 120),Z601,Z601⟩,⟨(R u29 Z1564 29),Z6066,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z7017,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R Z7676 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R (R Z7808 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5102 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1866 u104 104),Z6426,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2769,(R (R Z7257 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z320,Z4234,Z320,Z320⟩,⟨(R u93 Z1286 93),(R Z5239 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,Z6694,Z2186,Z2186⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7399 u80 80) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z522,Z4741,Z522,Z522⟩,⟨(R u60 Z1423 60),(R Z5648 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2332 45),(R (R Z6848 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3370,(R Z7556 u64 64),Z3370,Z3370⟩⟩,⟨⟨Z729,Z4927,Z729,Z729⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6114,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2529 49),Z7084,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3672,(R (R Z7709 u40 40) u104 104),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,Z7715,(R u1 Z6 1)⟩,⟨Z767,(R Z4933 u120 120),Z767,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6134,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z7103,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z141,Z3946,(R (R Z7813 u40 40) u104 104),Z141⟩,⟨(R u29 Z1044 29),(R (R Z5108 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R (R Z6462 u40 40) u88 88) u104 104),Z1871,Z1871⟩,⟨Z2780,(R (R Z7268 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z329,Z4319,Z329,Z329⟩,⟨Z1304,(R Z5281 u120 120),Z1304,Z1304⟩,⟨Z2199,(R Z6708 u64 64),Z2199,Z2199⟩,⟨(R u63 Z3018 63),(R Z7414 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z536,(R (R Z4751 u14 14) u78 78),Z536,Z536⟩,⟨Z1442,(R (R Z5681 u103 103) u107 107),Z1442,Z1442⟩,⟨(R u109 Z2357 109),Z6854,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3413,(R Z7576 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R (R Z7742 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4983 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,Z6218,Z1752,Z1752⟩,⟨(R u49 Z2588 49),(R (R Z7146 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z180,Z4062,Z180,Z180⟩,⟨Z1118,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1118,Z1118⟩,⟨(R Z1971 u104 104),(R (R Z6540 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7295 u80 80) u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z358,Z4384,Z358,Z358⟩,⟨Z1347,Z5434,Z1347,Z1347⟩,⟨(R u60 Z2252 60),Z6760,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3072 60),(R (R (R Z7445 u40 40) u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z566,(R Z4780 u120 120),Z566,Z566⟩,⟨(R u93 Z1484 93),Z5966,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z6912,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,(R Z7631 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R (R Z7773 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z926,(R Z5042 u107 107),Z926,Z926⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z6304 u80 80) u88 88),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u60 Z2633 60),Z7179,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4140 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R (R Z5160 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u109 Z2115 109),Z6590,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R Z7333 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4476,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z5516,Z1376,Z1376⟩,⟨(R (R Z2293 u107 107) u124 124),(R Z6783 u80 80),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3202,(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z582,Z4836,Z582,Z582⟩,⟨Z1500,(R Z6028 u64 64),Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6985,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3550,(R (R Z7659 u64 64) u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R (R Z7797 u40 40) u104 104),(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),(R (R Z5088 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1846,Z6378,Z1846,Z1846⟩,⟨Z2734,Z7210,Z2734,Z2734⟩⟩,⟨⟨Z296,(R (R (R Z4174 u14 14) u78 78) u120 120),Z296,Z296⟩,⟨Z1204,(R (R Z5185 u14 14) u78 78),Z1204,Z1204⟩,⟨Z2172,Z6630,Z2172,Z2172⟩,⟨Z2989,(R (R Z7372 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z501,Z4656,Z501,Z501⟩,⟨Z1404,Z5588,Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R (R Z6831 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3331,Z7520,Z3331,Z3331⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4909 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6082,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R Z7056 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3635,(R Z7685 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,Z7721,(R u1 Z12 1)⟩,⟨(R Z774 u80 80),Z4961,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7120 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z163,(R (R Z3980 u14 14) u78 78),(R (R (R Z7817 u40 40) u64 64) u104 104),Z163⟩,⟨(R u93 Z1076 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z6478 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u120 120),Z7274,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z340,(R Z4338 u103 103),Z340,Z340⟩,⟨Z1322,(R Z5290 u103 103),Z1322,Z1322⟩,⟨Z2212,(R (R Z6723 u40 40) u104 104),Z2212,Z2212⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7420 u80 80),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z543,(R (R Z4756 u14 14) u78 78),Z543,Z543⟩,⟨(R u96 (R u84 Z1450 84) 96),(R Z5698 u120 120),(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨(R u109 Z2363 109),(R (R Z6858 u40 40) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3427,(R Z7604 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7746 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4996 u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z6238,Z1759,Z1759⟩,⟨(R u113 Z2602 113),(R (R Z7150 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4090 u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1139,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1139,Z1139⟩,⟨Z1975,Z6552,Z1975,Z1975⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z7299 u40 40) u80 80) u104 104),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z365,(R Z4408 u120 120),Z365,Z365⟩,⟨Z1354,(R Z5439 u120 120),Z1354,Z1354⟩,⟨Z2257,Z6765,Z2257,Z2257⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7452 u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z570,Z4808,Z570,Z570⟩,⟨(R u93 Z1488 93),Z5986,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2458 u64 64),(R (R (R Z6938 u40 40) u80 80) u104 104),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3501,(R Z7636 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,Z7777,(R u65 Z66 65)⟩,⟨(R Z959 u20 20),(R (R Z5058 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,(R Z6322 u80 80),Z1818,Z1818⟩,⟨(R u84 Z2664 84),Z7185,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z263,(R (R Z4152 u14 14) u78 78),Z263,Z263⟩,⟨Z1172,(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),Z1172,Z1172⟩,⟨Z2136,(R (R Z6604 u40 40) u104 104),Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R Z7341 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4494,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,(R Z5528 u120 120),Z1384,Z1384⟩,⟨(R u45 Z2301 45),(R Z6787 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7476 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z588,(R Z4872 u120 120),Z588,Z588⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6042 u80 80),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2505 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R (R (R Z7663 u40 40) u88 88) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R (R Z7801 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),(R (R Z5093 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1853,(R Z6398 u64 64),Z1853,Z1853⟩,⟨Z2748,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2748,Z2748⟩⟩,⟨⟨Z300,(R (R Z4183 u14 14) u78 78),Z300,Z300⟩,⟨(R (R Z1222 u20 20) u32 32),Z5217,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2176,Z6662,Z2176,Z2176⟩,⟨(R Z2994 u124 124),Z7379,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4680 u107 107) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1409,Z5615,Z1409,Z1409⟩,⟨(R u109 Z2324 109),Z6839,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3341,(R (R Z7539 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z618,(R (R Z4914 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1590 93),Z6090,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7066,Z2522,Z2522⟩,⟨Z3642,(R (R Z7697 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R Z7733 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z786,Z4969,Z786,Z786⟩,⟨Z1723,Z6170,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z7126,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3998,Z7830,(R Z167 u20 20)⟩,⟨Z1091,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1091,Z1091⟩,⟨(R Z1948 u40 40),(R (R Z6502 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2789 63),(R Z7282 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z349 u103 103),Z4350,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,(R Z5303 u120 120),Z1330,Z1330⟩,⟨Z2243,Z6748,Z2243,Z2243⟩,⟨(R u60 Z3055 60),(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z555,(R (R Z4761 u14 14) u78 78),Z555,Z555⟩,⟨(R u29 Z1468 29),Z5772,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3464,(R (R Z7608 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,Z7750,(R u1 Z38 1)⟩,⟨(R Z905 u20 20),(R Z5015 u107 107),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1763,Z6258,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z7158,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z189,(R (R Z4122 u14 14) u78 78),Z189,Z189⟩,⟨(R Z1144 u88 88),(R (R Z5150 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,(R Z6566 u64 64),Z1996,Z1996⟩,⟨Z2847,(R Z7303 u80 80),Z2847,Z2847⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4442,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨(R u60 Z2262 60),Z6770,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3158,(R Z7458 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z574,Z4816,Z574,Z574⟩,⟨(R u93 Z1492 93),(R (R Z5997 u40 40) u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2467,(R (R Z6951 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3528,(R Z7641 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7781 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z968 84),(R (R Z5063 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1826,Z6350,Z1826,Z1826⟩,⟨(R u49 Z2682 49),(R Z7192 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R (R Z4162 u14 14) u78 78),Z276,Z276⟩,⟨Z1190,(R (R (R Z5172 u14 14) u78 78) u107 107),Z1190,Z1190⟩,⟨Z2152,(R (R Z6612 u40 40) u104 104),Z2152,Z2152⟩,⟨Z2946,Z7349,Z2946,Z2946⟩⟩,⟨⟨Z469,Z4556,Z469,Z469⟩,⟨Z1390,Z5549,Z1390,Z1390⟩,⟨(R (R u45 Z2312 45) u61 61),Z6809,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7487 u64 64) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z595,(R Z4881 u103 103),Z595,Z595⟩,⟨(R u93 Z1533 93),(R Z6054 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R (R Z7013 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3586,(R Z7667 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R (R Z7805 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z1031 84),(R (R Z5097 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1860,Z6414,Z1860,Z1860⟩,⟨Z2757,Z7243,Z2757,Z2757⟩⟩,⟨⟨Z310,Z4206,Z310,Z310⟩,⟨Z1254,(R Z5227 u103 103),Z1254,Z1254⟩,⟨Z2183,Z6680,Z2183,Z2183⟩,⟨Z2999,Z7395,Z2999,Z2999⟩⟩,⟨⟨Z512,Z4737,Z512,Z512⟩,⟨Z1413,Z5623,Z1413,Z1413⟩,⟨Z2329,Z6843,Z2329,Z2329⟩,⟨Z3357,(R (R Z7543 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4919 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 Z1645 96),Z6102,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2526 49),(R Z7077 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3649,(R (R Z7706 u40 40) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7737,(R u65 Z25 65)⟩,⟨(R Z802 u32 32),(R Z4975 u120 120),(R Z802 u32 32),(R Z802 u32 32)⟩,⟨Z1736,Z6194,Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z7141,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4036 u120 120),(R Z7847 u64 64),(R u84 Z175 84)⟩,⟨Z1108,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1108,Z1108⟩,⟨Z1967,(R Z6532 u64 64),Z1967,Z1967⟩,⟨Z2803,Z7288,Z2803,Z2803⟩⟩,⟨⟨Z353,Z4364,Z353,Z353⟩,⟨Z1337,Z5422,Z1337,Z1337⟩,⟨(R u60 Z2248 60),Z6755,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3062 60),(R Z7437 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z562 u107 107),(R (R Z4766 u14 14) u78 78),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 Z1473 29),(R Z5848 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R Z6868 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,(R Z7622 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R (R Z7769 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z921 84),(R Z5031 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1788,Z6270,Z1788,Z1788⟩,⟨(R u113 Z2616 113),Z7168,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4132 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1149,(R (R Z5155 u14 14) u78 78),Z1149,Z1149⟩,⟨(R Z2002 u40 40),Z6574,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7320 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4450,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1368,Z5489,Z1368,Z1368⟩,⟨Z2286,Z6776,Z2286,Z2286⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7463 u40 40) u80 80) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z578,(R Z4822 u120 120),Z578,Z578⟩,⟨(R u93 Z1496 93),Z6008,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6974 u40 40) u88 88) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3543,(R Z7650 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,Z7792,(R u1 Z90 1)⟩,⟨(R u84 Z972 84),(R (R (R Z5067 u14 14) u78 78) u107 107),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1833,Z6368,Z1833,Z1833⟩,⟨(R u113 Z2713 113),(R Z7197 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,(R (R (R Z4167 u14 14) u78 78) u107 107),Z289,Z289⟩,⟨(R Z1196 u88 88),(R (R (R Z5178 u14 14) u78 78) u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2159,(R (R Z6620 u40 40) u104 104),Z2159,Z2159⟩,⟨(R u60 Z2962 60),(R (R Z7362 u40 40) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4628 u103 103) u107 107),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1396,(R (R Z5562 u103 103) u120 120),Z1396,Z1396⟩,⟨(R u109 Z2316 109),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R Z7507 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z605,(R (R Z4904 u14 14) u78 78),Z605,Z605⟩,⟨(R u29 Z1565 29),(R (R Z6070 u40 40) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z7019,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,(R (R Z7677 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R (R Z7809 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5103 u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1867 u104 104),Z6434,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2770,Z7263,Z2770,Z2770⟩⟩,⟨⟨Z321,(R Z4240 u120 120),Z321,Z321⟩,⟨(R u93 Z1287 93),Z5242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z6696,Z2187,Z2187⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7403 u40 40) u80 80) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z524,(R Z4743 u103 103),Z524,Z524⟩,⟨(R u60 Z1429 60),(R Z5664 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2334 45),Z6849,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z7558,Z3373,Z3373⟩⟩,⟨⟨Z732,Z4928,Z732,Z732⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z6118,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u49 Z2530 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3675,(R (R Z7710 u40 40) u104 104),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,Z7716,(R u1 Z7 1)⟩,⟨(R Z771 u80 80),Z4952,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6138 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z150,Z3974,(R (R (R Z7814 u40 40) u64 64) u104 104),Z150⟩,⟨(R u29 Z1056 29),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z1873 45),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2781 u120 120),(R (R Z7269 u40 40) u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z331,Z4322,Z331,Z331⟩,⟨Z1307,Z5283,Z1307,Z1307⟩,⟨Z2203,(R Z6710 u64 64),Z2203,Z2203⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z7415 u40 40) u80 80) u104 104),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z538,(R (R Z4753 u14 14) u78 78),Z538,Z538⟩,⟨(R u96 (R u84 Z1444 84) 96),(R Z5682 u103 103),(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨(R u109 Z2358 109),(R Z6855 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3417,(R (R Z7580 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7743 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4985 u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R Z6230 u64 64),Z1753,Z1753⟩,⟨(R u49 Z2589 49),(R (R Z7147 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4064,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1121,(R (R Z5131 u14 14) u78 78),Z1121,Z1121⟩,⟨(R Z1972 u104 104),Z6542,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7296 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z359,(R Z4392 u103 103),Z359,Z359⟩,⟨Z1348,Z5436,Z1348,Z1348⟩,⟨(R u60 Z2254 60),Z6761,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7446 u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z567,Z4799,Z567,Z567⟩,⟨(R u93 Z1485 93),(R Z5970 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R (R Z6924 u40 40) u104 104),Z2435,Z2435⟩,⟨Z3496,(R Z7632 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R (R Z7774 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z934,(R (R Z5043 u107 107) u120 120),Z934,Z934⟩,⟨(R Z1814 u103 103),(R Z6310 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 Z2639 60),(R (R Z7180 u40 40) u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z244,(R (R Z4142 u14 14) u78 78),Z244,Z244⟩,⟨Z1167,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z6594,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2916 u61 61),(R Z7334 u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4482 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R Z5524 u103 103),Z1380,Z1380⟩,⟨(R u45 Z2297 45),(R Z6784 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3207,(R Z7470 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z583,Z4839,Z583,Z583⟩,⟨(R u29 Z1505 29),Z6030,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),Z6987,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3564,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R (R Z7798 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u84 Z1018 84),(R (R Z5089 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1847,Z6382,Z1847,Z1847⟩,⟨Z2737,Z7212,Z2737,Z2737⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4175 u14 14) u78 78) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1205,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1205,Z1205⟩,⟨Z2173,(R Z6650 u64 64),Z2173,Z2173⟩,⟨Z2991,(R (R Z7373 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z505,(R Z4660 u120 120),Z505,Z505⟩,⟨Z1406,Z5593,Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6832,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,(R (R Z7523 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4911 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6084,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2518 113),Z7059,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3637,(R (R Z7686 u64 64) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7724,(R u1 Z18 1)⟩,⟨Z776,(R Z4962 u120 120),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z7121,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3990,Z7820,(R Z164 u20 20)⟩,⟨(R u93 Z1077 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R Z6486 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z7275,Z2785,Z2785⟩⟩,⟨⟨Z343,(R Z4340 u103 103),Z343,Z343⟩,⟨Z1323,(R Z5292 u107 107),Z1323,Z1323⟩,⟨Z2214,Z6724,Z2214,Z2214⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7421 u80 80),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z544,(R (R Z4758 u14 14) u78 78),Z544,Z544⟩,⟨(R u96 Z1451 96),(R Z5763 u103 103),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2382,(R (R Z6859 u40 40) u104 104),Z2382,Z2382⟩,⟨Z3434,(R (R Z7605 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R (R Z7747 u40 40) u64 64) u104 104),Z35⟩,⟨Z883,Z4997,Z883,Z883⟩,⟨Z1760,Z6242,Z1760,Z1760⟩,⟨(R u113 Z2603 113),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z185,(R Z4100 u107 107),Z185,Z185⟩,⟨Z1140,(R (R Z5136 u14 14) u78 78),Z1140,Z1140⟩,⟨(R Z1976 u104 104),Z6554,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7300 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z367,Z4414,Z367,Z367⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u60 Z2258 60),Z6766,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7453 u40 40) u80 80) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z571,(R Z4809 u120 120),Z571,Z571⟩,⟨(R u93 Z1489 93),Z5990,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6941 u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3503,(R Z7637 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,Z7778,(R u65 Z67 65)⟩,⟨(R Z960 u20 20),(R (R Z5059 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1820,(R Z6326 u80 80),Z1820,Z1820⟩,⟨(R u84 Z2670 84),(R Z7188 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z270,(R (R Z4156 u14 14) u78 78),Z270,Z270⟩,⟨Z1173,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1173,Z1173⟩,⟨Z2145,(R (R Z6606 u40 40) u104 104),Z2145,Z2145⟩,⟨(R u113 Z2934 113),Z7344,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4498 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1385,(R Z5543 u103 103),Z1385,Z1385⟩,⟨(R u45 Z2303 45),(R Z6788 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7480 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z590,Z4874,Z590,Z590⟩,⟨(R u96 (R u93 Z1528 93) 96),Z6046,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2506 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R (R (R Z7664 u40 40) u88 88) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R (R (R Z7802 u40 40) u64 64) u104 104),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1854,(R Z6400 u64 64),Z1854,Z1854⟩,⟨Z2749,(R Z7233 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z302,(R (R Z4184 u14 14) u78 78),Z302,Z302⟩,⟨(R Z1224 u20 20),(R Z5218 u120 120),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2177,Z6666,Z2177,Z2177⟩,⟨(R Z2995 u124 124),Z7380,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z509,(R Z4716 u120 120),Z509,Z509⟩,⟨Z1410,(R Z5619 u107 107),Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R (R Z6840 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R (R Z7540 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4915 u14 14) u78 78) u107 107),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z6092,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R Z7069 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3644,Z7698,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,Z7734,(R u65 Z22 65)⟩,⟨Z795,(R Z4971 u103 103),Z795,Z795⟩,⟨Z1733,(R Z6174 u80 80),Z1733,Z1733⟩,⟨Z2575,(R (R Z7129 u40 40) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z172,Z4002,Z7838,Z172⟩,⟨Z1095,(R (R Z5120 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1956,Z6518,Z1956,Z1956⟩,⟨(R u63 Z2795 63),Z7284,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4354 u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1331,Z5305,Z1331,Z1331⟩,⟨(R u60 Z2245 60),(R Z6749 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3056 60),(R (R Z7429 u80 80) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z559,(R (R (R Z4762 u14 14) u78 78) u107 107),Z559,Z559⟩,⟨(R u29 Z1469 29),(R Z5774 u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),Z6863,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R (R Z7609 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7752,(R u1 Z39 1)⟩,⟨(R Z906 u20 20),(R Z5023 u107 107),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,(R (R Z6262 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z7159,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,(R (R Z4123 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1145 u88 88),(R (R (R Z5151 u14 14) u78 78) u107 107),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1998 u40 40),(R Z6568 u64 64),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2853,(R Z7305 u80 80),Z2853,Z2853⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4444,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1359,Z5479,Z1359,Z1359⟩,⟨Z2279,(R (R Z6771 u40 40) u104 104),Z2279,Z2279⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7459 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z575,(R Z4818 u103 103),Z575,Z575⟩,⟨(R u93 Z1493 93),(R (R Z5998 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2473,Z6956,Z2473,Z2473⟩,⟨Z3536,(R Z7643 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,Z7785,(R u65 Z71 65)⟩,⟨(R u84 Z969 84),(R (R Z5064 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1827,Z6358,Z1827,Z1827⟩,⟨(R u49 Z2687 49),(R Z7193 u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z277,(R (R Z4163 u14 14) u78 78),Z277,Z277⟩,⟨Z1191,(R (R Z5173 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2154,(R (R Z6614 u40 40) u104 104),Z2154,Z2154⟩,⟨(R u60 Z2950 60),Z7351,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z475,(R Z4576 u120 120),Z475,Z475⟩,⟨Z1391,Z5554,Z1391,Z1391⟩,⟨(R u109 Z2313 109),(R (R Z6810 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u96 Z3306 96),(R (R Z7493 u40 40) u104 104),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z599,Z4887,Z599,Z599⟩,⟨(R u93 Z1535 93),Z6058,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R (R Z7014 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R Z7669 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R (R Z7806 u40 40) u104 104),(R u65 Z125 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z5098 u14 14) u78 78) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1864,(R (R Z6418 u40 40) u104 104),Z1864,Z1864⟩,⟨Z2759,(R (R Z7249 u40 40) u104 104),Z2759,Z2759⟩⟩,⟨⟨Z314,Z4208,Z314,Z314⟩,⟨(R u29 Z1255 29),Z5230,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2184,Z6690,Z2184,Z2184⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7397 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z518,Z4738,Z518,Z518⟩,⟨Z1416,(R Z5627 u103 103),Z1416,Z1416⟩,⟨(R u45 Z2330 45),Z6844,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R (R Z7544 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4923,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z6106,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u49 Z2527 49),(R Z7078 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3651,(R (R Z7707 u40 40) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7739,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4977,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z6198,Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z7143,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4050 u14 14) u78 78),Z7849,(R u84 Z177 84)⟩,⟨Z1111,(R (R Z5125 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1968,Z6534,Z1968,Z1968⟩,⟨(R u63 Z2805 63),Z7290,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z354,Z4370,Z354,Z354⟩,⟨Z1341,(R Z5423 u103 103),Z1341,Z1341⟩,⟨Z2249,(R (R Z6756 u40 40) u104 104),Z2249,Z2249⟩,⟨(R u60 Z3066 60),(R Z7439 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z563 u107 107),Z4770,(R Z563 u107 107),(R Z563 u107 107)⟩,⟨(R u29 Z1475 29),Z5954,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6870,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3489,Z7623,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R (R Z7770 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u84 Z922 84),(R (R Z5032 u103 103) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,(R Z6294 u80 80),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z7172 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4134 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1154,Z1154⟩,⟨Z2083,Z6578,Z2083,Z2083⟩,⟨(R (R Z2865 u40 40) u64 64),Z7323,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4454 u120 120),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1369,(R Z5494 u107 107),Z1369,Z1369⟩,⟨(R (R Z2289 u107 107) u124 124),Z6777,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R Z3183 u61 61),(R (R (R Z7464 u40 40) u80 80) u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z579,Z4828,Z579,Z579⟩,⟨(R u93 Z1497 93),Z6014,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6979 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3545,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,Z7794,(R u1 Z91 1)⟩,⟨Z979,(R (R Z5068 u14 14) u78 78),Z979,Z979⟩,⟨Z1834,(R (R Z6369 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R Z7199 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R (R (R Z4168 u14 14) u78 78) u107 107),Z292,Z292⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5179 u14 14) u78 78) u107 107) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2164,(R (R Z6622 u40 40) u104 104),Z2164,Z2164⟩,⟨Z2965,Z7367,Z2965,Z2965⟩⟩,⟨⟨Z489,(R (R Z4634 u103 103) u120 120),Z489,Z489⟩,⟨Z1400,(R Z5572 u107 107),Z1400,Z1400⟩,⟨(R u109 Z2317 109),(R Z6822 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R Z7509 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z606,(R (R Z4906 u14 14) u78 78),Z606,Z606⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6072 u40 40) u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),Z7020,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,(R Z7679 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R (R Z7810 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5105 u14 14) u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1868,Z6442,Z1868,Z1868⟩,⟨Z2777,(R Z7264 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z323,Z4246,Z323,Z323⟩,⟨(R u93 Z1292 93),Z5248,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2188,(R Z6698 u64 64),Z2188,Z2188⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7406 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z531,Z4744,Z531,Z531⟩,⟨(R (R Z1434 u20 20) u32 32),(R Z5666 u107 107),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u45 Z2335 45),Z6850,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,(R Z7565 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z747,(R Z4929 u103 103),Z747,Z747⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R Z6122 u88 88),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u49 Z2531 49),(R Z7095 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3677,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33453 ok33453)
