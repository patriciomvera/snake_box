import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 135253084520516) (lf 57349)) (node (lf 88253503491431971867082756) (lf 8264961083723387158552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 7896161322331974303790) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1130534359360454692) (lf 1990885) (lf 1990885))) (node (node (lf 4899151881) (lf 954852741401444376) (lf 1153052358302613552) (lf 4899151881)) (node (lf 59926403915789) (lf 8264952078723155656732) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663171) (lf 117660629778496) (lf 1663171) (lf 1663171)) (node (lf 15638233288) (lf 1130538761970434152) (lf 15638233288) (lf 15638233288))) (node (node (lf 46731190542357) (lf 819750800632234030) (lf 46731190542357) (lf 46731190542357)) (node (lf 401455) (lf 864777994974527518) (lf 401455) (lf 401455)) (node (lf 1958087) (lf 891797947497889800) (lf 1958087) (lf 1958087)) (node (lf 135805189939383) (lf 1153030365385375752) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551489900678) (lf 1597564) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669491) (lf 116556554731560) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054145634328) (lf 1130537656821645332) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3326231) (lf 8560027921910960783380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3514795) (lf 134156391448686) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1143997876692156440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12684992669) (lf 864790089602433076) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 1130537658029604902) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 963856087935901724) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 954848888547278876) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027664485213765386246) (lf 14227767372) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906717924) (lf 8707529810309797806088) (lf 15906717924) (lf 15906717924))) (node (node (lf 99516339658901) (lf 100066497495094) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 9371900839435329765406) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 14020088513050138345532) (lf 135249326424076) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101715094446217) (lf 85772107743256) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 810742496027377708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1130534358420930582) (lf 2056415) (lf 2056415)) (node (lf 3309861) (lf 135249997512726) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 1153018272636338212) (lf 11074084997)) (node (lf 26940786663433) (lf 7084261378811794538524) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292335) (lf 139650057355316) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 140754334122032) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 963857187447529502) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 10469998620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259986953) (lf 123159530176596) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944113) (lf 134149546344456) (lf 7449944113) (lf 7449944113))) (node (node (lf 30238650343447) (lf 1144019866924638272) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 1008900880973791272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 9530466318) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304291655872) (lf 81373390077966) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10478164998020038606868) (lf 819738698689347608) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11511056563710483300376) (lf 109962706092076) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8389369933) (lf 13154607172) (lf 8389369933) (lf 8389369933)) (node (lf 3424565) (lf 134151425392676) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3539325) (lf 8707691956389057855526) (lf 4764852231)) (node (lf 89464347826477860678582280) (lf 6715389547731715719196) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115557171377) (lf 9371954895824997842998) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257863) (lf 1071964473856475204) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288440841) (lf 13087244328) (lf 3288440841) (lf 3288440841)) (node (lf 105015105872015) (lf 783713201681711134) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663051) (lf 698139315229851656) (lf 1663051) (lf 1663051)) (node (lf 134705544077493) (lf 1153012773199069192) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985504407) (lf 139651063988300) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 1008906378532012072) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 10403086356) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178761) (lf 1153018271159943182) (lf 3178761) (lf 3178761))) (node (node (lf 855771350710796430) (lf 94568200896536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 139649520484396) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 16846340214) (lf 17114603743) (lf 17114603743)) (node (lf 3522881) (lf 130853695766576) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 134153707094086) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7896071238244798824472) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389140541) (lf 8265105211006091182126) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 792724804284579878) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 89620399226904) (lf 8560181070686570725444) (lf 110511187370117)) (node (lf 90673421238059478307602444) (lf 7084369465202851627036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115941660810297348) (lf 12885917760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 1130537662727225452) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980732527781374738436) (lf 107214061666350) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477613) (lf 864777998195752990) (lf 4362477613) (lf 4362477613)) (node (lf 16040681671) (lf 1130533257969762312) (lf 16040681671) (lf 16040681671)) (node (lf 1112522164304265398) (lf 9003074032256896827400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910037) (lf 139648916504700) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 1144031961552699432) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 738675561106538518) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 9002893894868871446548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3260771) (lf 17181868148) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 117657945423896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 864790092823658548) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 1130504673351368752) (lf 7315693605) (lf 7315693605))) (node (node (lf 3020005381) (lf 10469531676) (lf 3020005381) (lf 3020005381)) (node (lf 8707709976289488486564) (lf 85770229088284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430052551) (lf 14362001484) (lf 14430052551) (lf 14430052551)) (node (lf 15906668716) (lf 7305586267904576503816) (lf 15906668716) (lf 15906668716))) (node (node (lf 117110136316053) (lf 1008913531129298998) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308936883) (lf 9371909846634584522782) (lf 16308936883) (lf 16308936883)) (node (lf 7852433477) (lf 882790748511567884) (lf 7852433477) (lf 7852433477)) (node (lf 14093884496544365527102) (lf 8560081960708442816524) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 828746454143238280) (lf 6346391613663047041048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 810742499248603180) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1130538756467507222) (lf 1728667) (lf 1728667)) (node (lf 3260711) (lf 1153012774138593302) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 1153022670682914852) (lf 13221601413)) (node (lf 57727112241161) (lf 8264852999531353325596) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325167) (lf 105565330604086) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 1130531062167699512) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879698046982) (lf 89620801880094) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524510375) (lf 810734797835272222) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047028745) (lf 123159664394326) (lf 7047028745) (lf 7047028745)) (node (lf 202317388120112) (lf 6493992579054663139336) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 47830836371475) (lf 13423370312) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025331) (lf 95662612267048) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 792718756098211854) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 96766553096206) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 10200875032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288703129) (lf 11543347244) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 16845946950) (lf 15101304989) (lf 15101304989)) (node (lf 3473719) (lf 101166210285606) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9003074048749571244070) (lf 9597689991)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 869299194305118384) (lf 109964048269376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 1130538759554515012) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 819749701120606252) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 9371729702649489375262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 10402988040) (lf 42336231399437) (lf 42336231399437)) (node (lf 1103514964915290292) (lf 8707655911099364409352) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782161559) (lf 14228676692) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 1008911876090232872) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 1153049057485979662) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140077751713934) (lf 783709903146827800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056381) (lf 7084369475098456277038) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1130494776941264932) (lf 14967038111) (lf 14967038111)) (node (lf 3260741) (lf 107764488110136) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 130857453863016) (lf 1335429)) (node (lf 810742502000967812) (lf 9371810764144247308312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4094009373) (lf 123156980039726) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 1130511269750145062) (lf 1925315) (lf 1925315))) (node (node (lf 900803497552822404) (lf 878296495806578716) (lf 9003056051943247773766) (lf 900803497552822404)) (node (lf 95119232770189) (lf 819740902410338332) (lf 95119232770189) (lf 95119232770189)) (node (lf 125908377182341) (lf 13422395464) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234301610) (lf 1108016360619688046) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237060) (lf 900818886352986164) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 532529) (lf 963857187447865374) (lf 532529) (lf 532529)) (node (lf 16040648847) (lf 1130537656016338952) (lf 16040648847) (lf 16040648847)) (node (lf 1040507) (lf 6493920523659648335884) (lf 1040507) (lf 1040507))) (node (node (lf 31337759285257) (lf 6346382606463792283672) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418983) (lf 1015848) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 792718756635082774) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408159) (lf 90170020102166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3260777) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1008889887736987672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8523341879) (lf 12080218164) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 1130512369932877872) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 89620801191966) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 954848891231698972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 123153624596556) (lf 14430036103) (lf 14430036103)) (node (lf 17114718443) (lf 91268592222216) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136283269) (lf 100066497888310) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 10604216350) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 1062934733606715404) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445881521099734106302) (lf 7305793435686459179020) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 237595) (lf 711652309108768792) (lf 237595) (lf 237595)) (node (lf 35737953558553) (lf 100067101294636) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 11141341222) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 1153030366324899862) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 9003074047650059616292) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 774704900767809564) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 1008906378532192310) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986864231) (lf 1130537659237564472) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 107213926793256) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524477583) (lf 954849988058611742) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638012103) (lf 15033401440) (lf 15638012103) (lf 15638012103)) (node (lf 16577896691) (lf 9002749773083725561864) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546408279848181778) (lf 117660831105100) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702859493557) (lf 95665833492520) (lf 134702859493557) (lf 134702859493557)) (node (lf 7986667543) (lf 1130512367651176462) (lf 7986667543) (lf 7986667543)) (node (lf 3293443) (lf 127552879132686) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 6641602569237720039448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565532897432) (lf 9371900847131911159852) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510338135) (lf 16846258284) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 130853024677926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 1335363) (lf 1153022671488221232) (lf 10134610055)) (node (lf 15772016811) (lf 7084333436405832597532) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620231119024) (lf 105561438388288) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 1071965573368102982) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 954857689941966892) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 810734802667208734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124496039062568972) (lf 747682759421771784) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826975162455) (lf 8560117987306438590472) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633159703) (lf 13422362664) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 1130511268542185492) (lf 6510272585) (lf 6510272585)) (node (lf 3457297) (lf 101165002326036) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 783709906368053272) (lf 352291) (lf 352291)) (node (lf 2056383) (lf 9371765740242601426990) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 882795697320525860) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 130854232637496) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 130857722298476) (lf 1335431)) (node (lf 1368103) (lf 963853888912982040) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 139649654702126) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 1130531060959739942) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 1153055660595642472) (lf 9597722763)) (node (lf 130304007577765) (lf 105563585773596) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 123158724870216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389501005) (lf 76974940848136) (lf 8389501005) (lf 8389501005))) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879694508) (lf 1144001175227039774) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 107761535320076) (lf 2056427) (lf 2056427))) (node (node (lf 10330428896601853558792) (lf 7084252369413516525592) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 7822203208151649861676) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1130511268676403222) (lf 2056413) (lf 2056413)) (node (lf 3522847) (lf 108861718052886) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 6789194542823244169252) (lf 4630683653)) (node (lf 31338833174565) (lf 1143997876692549656) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575607) (lf 954862085371232308) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 1130533260654116912) (lf 16443613413) (lf 16443613413))) (node (node (lf 85771370446980) (lf 819744752982736926) (lf 85771370446980) (lf 85771370446980)) (node (lf 61026184060943) (lf 963856090486456348) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259987013) (lf 139646433460300) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 108860778528776) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822230218758660702340) (lf 105558217089088) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 810742494416699432) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 1130538755796418572) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304358772929) (lf 8707754992490189996044) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1269907) (lf 711652312329994264) (lf 1269907) (lf 1269907)) (node (lf 31339638497305) (lf 7896071249239915102252) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321693) (lf 16845766704) (lf 6510321693) (lf 6510321693)) (node (lf 3457325) (lf 107763145932836) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 9002803832771928522790) (lf 2617319431)) (node (lf 57728186064937) (lf 1008892084880736284) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187618913452080) (lf 8265105215404137693238) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986798631) (lf 1130512371275055172) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 109964249595944) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221903) (lf 7895981169550786134046) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490495625) (lf 698134917183275016) (lf 13490495625) (lf 13490495625)) (node (lf 2007157) (lf 7305658325498614562824) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 1597516) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322458773) (lf 954862082686615592) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 1130534357884059662) (lf 135804116164759) (lf 135804116164759)) (node (lf 3449251) (lf 135249460641806) (lf 3449251) (lf 3449251))) (node (node (lf 10551960965571011592206) (lf 774702703892070424) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 16846323828) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 107763951239216) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 819744752580083736) (lf 1153029268558086192) (lf 13355901063)) (node (lf 59926403964965) (lf 8264925057125391384604) (lf 59926403964965) (lf 59926403964965)) (node (lf 614467) (lf 116561118134336) (lf 614467) (lf 614467)) (node (lf 15638249700) (lf 140754334302278) (lf 15638249700) (lf 15638249700))) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719405) (lf 8264961087021922041886) (lf 3288719405) (lf 3288719405)) (node (lf 1663175) (lf 828747552714588168) (lf 1663175) (lf 1663175)) (node (lf 140204310421687) (lf 8560172030501967134728) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 123151745384488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510256153) (lf 1130533258775068692) (lf 6510256153) (lf 6510256153)) (node (lf 3195157) (lf 134150351650836) (lf 3195157) (lf 3195157))) (node (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 1400987) (lf 954858784151928878) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 1044925283906158628) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375437) (lf 108864805060676) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 17181474884) (lf 155653)) (node (lf 88255274378863047984037892) (lf 100065759117336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 1130537657895387172) (lf 1876163) (lf 1876163))) (node (node (lf 4899282953) (lf 10939990040) (lf 1153055656837546032) (lf 4899282953)) (node (lf 90673421238059478307651620) (lf 98966515908636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 9371909865326282195008) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 140754334580840) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 95668450983982) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703017) (lf 7896071241543333707806) (lf 3288703017) (lf 3288703017)) (node (lf 1630351) (lf 1130512367248523272) (lf 1630351) (lf 1630351)) (node (lf 1144050111280365782) (lf 8707908112678497615880) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7896026205551422750854) (lf 17046986878) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 1008923970718318632) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549285556453179416) (lf 1107970730417373204) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3408153) (lf 1153018271562596372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3539297) (lf 135255903092846) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 7896161310237346398232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 7896071253637961613364) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1130538757541249062) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 1008895937198424092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 963856087936237596) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027736542807803314182) (lf 116556554731596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307833233580) (lf 1153002877594271752) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108525703317) (lf 1008906378532012067) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 8265105202209998159902) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 747682759690207244) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 17181016076) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 702645113075236888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 7822230229749414133804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1098963531296833558) (lf 1826971) (lf 1826971)) (node (lf 3326245) (lf 17181098006) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 8560118002699601379364) (lf 13221568645)) (node (lf 57727649128487) (lf 711654508132024348) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819292319) (lf 1144013269855338548) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 1130511270958104632) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080497675) (lf 10940039198) (lf 2080497675) (lf 2080497675)) (node (lf 91277957880799342247591950) (lf 139648446742556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7047028805) (lf 14228095060) (lf 7047028805) (lf 7047028805)) (node (lf 7315726385) (lf 135249057988616) (lf 7315726385) (lf 7315726385))) (node (node (lf 47830836387863) (lf 109964249628744) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025196665124454420) (lf 11543085096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098995421161226388) (lf 16845488142) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304291655872) (lf 82472901722126) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10478164998020038606860) (lf 900803493189976088) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 954857684640301100) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 16845930564) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 135250937036836) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 1153022670817132582) (lf 2617434119)) (node (lf 1400875) (lf 7084324429206577840156) (lf 1400875) (lf 1400875)) (node (lf 141300197728441) (lf 12214829110) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 1130534361507938372) (lf 15638257831) (lf 15638257831))) (node (node (lf 149536802717708) (lf 139648916504616) (lf 149536802717708) (lf 149536802717708)) (node (lf 131404458746023) (lf 7895990176750040891422) (lf 131404458746023) (lf 131404458746023)) (node (lf 1925323) (lf 1130484879457419272) (lf 1925323) (lf 1925323)) (node (lf 134706416615636) (lf 7231916385199915925512) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118208171548823) (lf 963886874261880867) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 12214255656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 16845537300) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 7305739393590442262542) (lf 3211529) (lf 3211529))) (node (node (lf 999886538786652302) (lf 774702707113295896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548467) (lf 7896017207143898185774) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 2097307) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 134152230699056) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 135253218738246) (lf 1106053)) (node (lf 125906229502117) (lf 8265006119719660945432) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 117659421818926) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 828753601303609382) (lf 1892547) (lf 1892547))) (node (node (lf 83572078723204) (lf 878288799225069596) (lf 8707908145663846449220) (lf 83572078723204)) (node (lf 97318390292645) (lf 7896026204447548293148) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377215173) (lf 139650862661696) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 140754334613612) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371656237074) (lf 1144009973803499566) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 401453) (lf 9371810767442782191646) (lf 401453) (lf 401453)) (node (lf 13624729743) (lf 1071941932593037320) (lf 13624729743) (lf 13624729743)) (node (lf 1144050110474928310) (lf 1153055654153191432) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 31337759301641) (lf 139651063988348) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669479) (lf 15033172008) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 1130493676490096662) (lf 778315) (lf 778315)) (node (lf 3490077) (lf 1153030366190682132) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 17181884534) (lf 1409359877)) (node (lf 100617059360903) (lf 963853891463200792) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523358271) (lf 9371810779537410097204) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 882802294390292528) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020136461) (lf 13087506460) (lf 3020136461) (lf 3020136461)) (node (lf 8707655931444491223180) (lf 1144000075715411996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512007) (lf 117656066375756) (lf 13490512007) (lf 13490512007)) (node (lf 1957999) (lf 8707538817509052563464) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 12215148598) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 123155906297886) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 1130512367516958732) (lf 5704818709) (lf 5704818709)) (node (lf 141304358953199) (lf 8707655913298387664908) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101165338640520) (lf 6420178589958019465240) (lf 101165338640520) (lf 101165338640520)) (node (lf 31339772813353) (lf 7822239236948668891180) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056395) (lf 140754333909014) (lf 2056395) (lf 2056395)) (node (lf 3309863) (lf 6789194535126662774806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 1153030367264423972) (lf 11074183301)) (node (lf 31339370061861) (lf 86871887822876) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325151) (lf 864791192335286326) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 1130533261190987832) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911371) (lf 1144003926154002462) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510351) (lf 819741997224230942) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512069) (lf 14362312790) (lf 13490512069) (lf 13490512069)) (node (lf 7986913395) (lf 6789140484234552836104) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371463) (lf 116559171977292) (lf 47830836371463) (lf 47830836371463)) (node (lf 99517816152213) (lf 954858784151683112) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151175) (lf 828747553117241358) (lf 5839151175) (lf 5839151175)) (node (lf 3195139) (lf 101164599672846) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 83571205537816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105565532897460) (lf 1144008871808434220) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832803997) (lf 15570526312) (lf 14832803997) (lf 14832803997)) (node (lf 3178809) (lf 107763280150566) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 1153052357631524902) (lf 10134560903)) (node (lf 11611234443) (lf 774704906136551452) (lf 11611234443) (lf 11611234443)) (node (lf 9445602264933595545776) (lf 954868679756578880) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 7084360459103108497438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 16845438984) (lf 59928551661581) (lf 59928551661581)) (node (lf 134705476960436) (lf 9002803816279254106120) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 100615985488019) (lf 116559172304980) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508519) (lf 12885426216) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272597) (lf 792718756500865044) (lf 6510272597) (lf 6510272597)) (node (lf 3293455) (lf 1153052356020912142) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 7895990173451506008088) (lf 1335331) (lf 1335331)) (node (lf 1564851) (lf 7896026214343152943150) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 792723704772952100) (lf 2089183) (lf 2089183)) (node (lf 3293509) (lf 108863999754296) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 134155988795496) (lf 1597573)) (node (lf 1026919682631049378) (lf 7822320290746845429784) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8389107757) (lf 1008901982364893230) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 891803996086911014) (lf 1925283) (lf 1925283))) (node (node (lf 109961364447366) (lf 878297595318222876) (lf 9076843028238220197958) (lf 109961364447366)) (node (lf 130303739125925) (lf 9371765730346996776988) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026937276696404162) (lf 116561655005256) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 1130538762373087342) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 954862087988478004) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 1008893184392658974) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770662473870) (lf 1107970729612066824) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1007731) (lf 7305586270103599759372) (lf 1007731) (lf 1007731))) (node (node (lf 1677893641) (lf 6420169582758764707864) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418967) (lf 17046683688) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 1130500273559961622) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 96767089967126) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 8707610890496253411364) (lf 2483134469)) (node (lf 1035927981061849222) (lf 9371954879332323426328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228243487) (lf 98964368621620) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 1044931880975925296) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 774708756708950046) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 8486466154191170060422) (lf 1144037459110920268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 96766150443016) (lf 16040943791) (lf 16040943791))) (node (node (lf 6641530511650192507012) (lf 1144014371850010678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 139648580960286) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 1071941932861472780) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445881521099733975230) (lf 8560172032700990390284) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 253979) (lf 7895918115857467949080) (lf 253979) (lf 253979)) (node (lf 31339772715033) (lf 819749698503360556) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321749) (lf 16845684774) (lf 6510321749) (lf 6510321749)) (node (lf 3375405) (lf 91270471270436) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3219847) (lf 6789194543922755797030) (lf 1105927)) (node (lf 57728185999397) (lf 783712100156768284) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 12214435894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 1130538758749208632) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480967) (lf 95668450738216) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221927) (lf 1008893184392364062) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490512009) (lf 139653010145376) (lf 13490512009) (lf 13490512009)) (node (lf 16577880275) (lf 1153011673687425032) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 123158389325900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1144009971319816232) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 1044920335231418382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3318163) (lf 129751902421006) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 6715389545532692463640) (lf 1302559) (lf 1302559)) (node (lf 105565532881048) (lf 117659287601196) (lf 105565532881048) (lf 105565532881048)) (node (lf 8523620447) (lf 15973179502) (lf 8523620447) (lf 8523620447)) (node (lf 3391803) (lf 134151559610406) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 734172511369134104) (lf 7305793455477668479024) (lf 11208351879)) (node (lf 15771984011) (lf 783712102170083356) (lf 15771984011) (lf 15771984011)) (node (lf 1153027620096901296) (lf 1144019866924712000) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047028777) (lf 1130534361642156102) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013723795) (lf 963864884028997667) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 9371756724247253647390) (lf 1450033) (lf 1450033)) (node (lf 12249124504285601153036) (lf 1130494775062216712) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826975031351) (lf 8707691939896383438856) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (node (lf 93694038668630720082395158) (lf 109959484866600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510272537) (lf 1130512368053829652) (lf 6510272537) (lf 6510272537)) (node (lf 3490065) (lf 107762072190996) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 9371729699350954491928) (lf 417827) (lf 417827)) (node (lf 1466539) (lf 7896071250339426730030) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 1130511269615927332) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260743) (lf 134152767569976) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 134156257230956) (lf 1597575)) (node (lf 30239724216359) (lf 1008889885857775640) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559197) (lf 8264961099116549947444) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1130533259983028262) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 107212853313564) (lf 1153056760509939822) (lf 11476770955)) (node (lf 103915728511117) (lf 864776898684125212) (lf 103915728511117) (lf 103915728511117)) (node (lf 1026937276495052932) (lf 13422788680) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389500973) (lf 78074452492296) (lf 8389500973) (lf 8389500973))) (node (node (lf 117108525670547) (lf 13087703092) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564995961004) (lf 7896161313535881281566) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 698139315498287116) (lf 14430150867) (lf 14430150867)) (node (lf 14020088513050675347548) (lf 127552744914956) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84122774184073) (lf 702645109854011416) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 7895990184446622285868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 1130512368188047382) (lf 1810587) (lf 1810587)) (node (lf 3178789) (lf 127553416003606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 8560081973902582349860) (lf 4630814725)) (node (lf 22542605918217) (lf 6346391615862070296604) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575599) (lf 117659824472116) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 1130534360165761072) (lf 15906676933) (lf 15906676933))) (node (node (lf 94567463469188) (lf 89620801486878) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637770711055) (lf 9371909845535072895004) (lf 34637770711055) (lf 34637770711055)) (node (lf 40136939708425) (lf 117661971955796) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983726) (lf 127552476479496) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 864785690750451752) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 698139315632504846) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249059040) (lf 9076689873965052117004) (lf 17249059040) (lf 17249059040))) (node (node (lf 1269899) (lf 9371657641756916432920) (lf 1269899) (lf 1269899)) (node (lf 35737953443865) (lf 8265006130714777223212) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 12349300792) (lf 6241820749) (lf 6241820749)) (node (lf 3522861) (lf 108862657576996) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 9076590809066900946982) (lf 4764803079)) (node (lf 57727649128457) (lf 10469310492) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691389105) (lf 117659958689846) (lf 106115691389105) (lf 106115691389105)) (node (lf 6912794663) (lf 1044942876092203076) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739465) (lf 13086851112) (lf 1006739465) (lf 1006739465)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595131529) (lf 1130480481410842632) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727329169461) (lf 8560036922513145774088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615582834835) (lf 10939760716) (lf 100615582834835) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 1008905279020367912) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 1098963530759962638) (lf 135804653068487) (lf 135804653068487)) (node (lf 3482023) (lf 17181032462) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613777399830) (lf 7822194189957278826520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516139) (lf 1008900882853265452) (lf 516139) (lf 516139)) (node (lf 8523603999) (lf 16509747227) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 108863462883376) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 864780748853870616) (lf 8560181059691454447664) (lf 13356032135)) (node (lf 26941055082509) (lf 95667980976156) (lf 26941055082509) (lf 26941055082509)) (node (lf 680003) (lf 954868682440998976) (lf 680003) (lf 680003)) (node (lf 128108541542600) (lf 1130533264412213352) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 3288719401) (lf 100066161770526) (lf 3288719401) (lf 3288719401)) (node (lf 1958091) (lf 1130504670667014152) (lf 1958091) (lf 1958091)) (node (lf 140204310323415) (lf 8707745983091911983112) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 622632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704851481) (lf 1071941933398343700) (lf 5704851481) (lf 5704851481)) (node (lf 3277077) (lf 135249863294996) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 2056363) (lf 963865983540887598) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1062939682415673380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391821) (lf 127556503011396) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 127556637229126) (lf 155655)) (node (lf 88255274414891845003001860) (lf 819738703387082776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 954858786836348974) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 140748495478820) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869319544422404) (lf 10201096216) (lf 8707908139066776682552) (lf 79791760605869319544422404)) (node (lf 90673421184014633310388236) (lf 810733703155580956) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 46734412161093) (lf 123158187999296) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976939) (lf 1130534364192292972) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 11678277678) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288703017) (lf 8265006123018195828766) (lf 3288703017) (lf 3288703017)) (node (lf 1958111) (lf 1044920334828765192) (lf 1958111) (lf 1958111)) (node (lf 1144050111280365750) (lf 9076842994153359736840) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 14362001448) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054011318296) (lf 10403102742) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3375389) (lf 7231952420594004721684) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 17181818990) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 116558433779736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 8265006135112823734324) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 140748629696550) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1008892084881031196) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 1144030862041055308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906717868) (lf 82472499068936) (lf 15906717868) (lf 15906717868))) (node (node (lf 99516071190661) (lf 1008906383028650038) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 792718755963994124) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14093884496544902529086) (lf 8707610877302113878028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84122707067016) (lf 9371648634557661675544) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653868811560468630) (lf 7896017206044386557996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1130537656955863062) (lf 1728715) (lf 1728715)) (node (lf 3162407) (lf 6494001593950499291158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3178869) (lf 8707691955289546227748) (lf 10000375941)) (node (lf 31338833174537) (lf 7822131141761518780444) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114325175) (lf 7896071254737473241142) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041038983332) (lf 1130512370469748792) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2080497671) (lf 10603749406) (lf 2080497671) (lf 2080497671)) (node (lf 91277957943850287122169870) (lf 1144000075715805212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899512329) (lf 139652204838996) (lf 4899512329) (lf 4899512329)) (node (lf 202317522370608) (lf 17180983304) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 47832447000599) (lf 954873085252239432) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 94566321848360) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248813248) (lf 6493929531958414721038) (lf 17248813248) (lf 17248813248))) (node (node (lf 103914386137229) (lf 83567984312344) (lf 103914386137229) (lf 103914386137229)) (node (lf 101717107974297) (lf 963864884029259820) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369885) (lf 13288128539) (lf 8389369885) (lf 8389369885)) (node (lf 3408183) (lf 17181212708) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 8707908129171172032550) (lf 4764917767)) (node (lf 3154485291) (lf 774704902915325980) (lf 3154485291) (lf 3154485291)) (node (lf 141300197728433) (lf 139650191573046) (lf 141300197728433) (lf 141300197728433)) (node (lf 16577847527) (lf 1130537660042870852) (lf 16577847527) (lf 16577847527))) (node (node (lf 149536802717704) (lf 783720904101576748) (lf 149536802717704) (lf 149536802717704)) (node (lf 131403384938639) (lf 8264925058224903012382) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 698140414741495816) (lf 1663115) (lf 1663115)) (node (lf 134706416615604) (lf 7305703361494888349704) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615582834823) (lf 14228414548) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 105558217064488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 738675560972320788) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 1153022669206519822) (lf 3260681) (lf 3260681))) (node (node (lf 999903581552459926) (lf 9371720692151699734552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 2097403) (lf 1827031) (lf 1827031)) (node (lf 3178821) (lf 135251742343216) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 17181491270) (lf 1138821)) (node (lf 125905692565637) (lf 105563317338136) (lf 125905692565637) (lf 125905692565637)) (node (lf 4094074909) (lf 963865986091106350) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 1130504672680280102) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 89620666974236) (lf 9003056050843736145988) (lf 900803497552822404)) (node (lf 97318390292621) (lf 8264961085922410414108) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111478853765) (lf 1144019866925105216) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 1099009161364930670) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 819754099167117364) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362477609) (lf 109961766567966) (lf 4362477609) (lf 4362477609)) (node (lf 16040681615) (lf 1130534357481406472) (lf 16040681615) (lf 16040681615)) (node (lf 9372058511608756486326) (lf 78074720927756) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1677910025) (lf 5829873772398985314328) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669463) (lf 123153624596520) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 747682760361295894) (lf 1007711) (lf 1007711)) (node (lf 3522845) (lf 8707908119275567382548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 6494001601647080685604) (lf 2483101701)) (node (lf 819750800901554310) (lf 9371909843336049639448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228309039) (lf 109963242962996) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 1130511270421233712) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167620109) (lf 107212853706780) (lf 5167620109) (lf 5167620109)) (node (lf 8707709976289488486540) (lf 8265096193911231774748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118210990497927) (lf 1144031961552699468) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523735147) (lf 1153003977105915912) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670533) (lf 12214362166) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308953267) (lf 1008893186271871006) (lf 16308953267) (lf 16308953267)) (node (lf 7852433429) (lf 1044920335097200652) (lf 7852433429) (lf 7852433429)) (node (lf 141304358953183) (lf 9076590794773249785868) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 101165338624136) (lf 6641539518842936737816) (lf 101165338624136) (lf 101165338624136)) (node (lf 31339772813337) (lf 7896026213243641315372) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 11007123492) (lf 1663131) (lf 1663131)) (node (lf 3326247) (lf 9076590800270807924758) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 8707908128071660404772) (lf 13221666949)) (node (lf 26940786647049) (lf 711654511353249820) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 9371810780636921724982) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1071957876786708536) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480971) (lf 1144021518340046878) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221931) (lf 864777994169024542) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595147973) (lf 139652339056726) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679219) (lf 8560027915313891016712) (lf 7852679219) (lf 7852679219))) (node (node (lf 47832447049751) (lf 116553870311491) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 1008901980485435432) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667591) (lf 882790748645785614) (lf 7986667591) (lf 7986667591)) (node (lf 3219847) (lf 107761669537806) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873428) (lf 1143997876691861528) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864792845495992472) (lf 7896161321232462676012) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123160135106716) (lf 16846225512) (lf 123160135106716) (lf 123160135106716)) (node (lf 3211577) (lf 127554489745446) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 8560118009296671146032) (lf 11208302727)) (node (lf 15772000427) (lf 9371720694350722990108) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231151800) (lf 963875879145537600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1130531063107223622) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 94568939356204) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 8264952079822667284510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601153092) (lf 738675560167014408) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2023543) (lf 1153018270757289992) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 14362001443) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 954873077803057192) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167561) (lf 1130504671472320532) (lf 5839167561) (lf 5839167561)) (node (lf 3375377) (lf 82473304375316) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 8264925054926368129048) (lf 303139) (lf 303139)) (node (lf 1564843) (lf 8264961095818015064110) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 828752501791981604) (lf 1826975) (lf 1826975)) (node (lf 3342661) (lf 127555697705016) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 135255500439656) (lf 1138823)) (node (lf 1026915284114751620) (lf 109961363914776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8389107741) (lf 9371954891426951331886) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1130512369261789222) (lf 1990851) (lf 1990851))) (node (node (lf 109961364447364) (lf 810737553593761820) (lf 8781713156148537688168) (lf 109961364447364)) (node (lf 103915728511141) (lf 7896071240443822080028) (lf 103915728511141) (lf 103915728511141)) (node (lf 954873085387358340) (lf 954873080487510088) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68726792478797) (lf 1130538762775740532) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516071190675) (lf 963869287243235380) (lf 99516071190675) (lf 99516071190675)) (node (lf 105564995961004) (lf 10603823134) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843401) (lf 1130538755527983112) (lf 1843401) (lf 1843401)) (node (lf 2089211) (lf 9076473701182937939980) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 6641530511643681980440) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 139646433460264) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 1130504671606538262) (lf 1810643) (lf 1810643)) (node (lf 3473695) (lf 101165136543766) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 9002758795676143108132) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 10201563160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341871) (lf 1144013269854945332) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 1130531061630828592) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 774706001822973982) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189316623) (lf 8265105201110486532124) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 1015884) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 101164197019656) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822122132367603810436) (lf 900825483422752832) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538930286629) (lf 1144001175227432990) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206597) (lf 1098963530625744908) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445881521099197104318) (lf 8707745985290935238668) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286299) (lf 8264852997332330070040) (lf 1286299) (lf 1286299)) (node (lf 35737953542185) (lf 864785691555921964) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 11812429872) (lf 6510321741) (lf 6510321741)) (node (lf 3391789) (lf 96768029491236) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 8560081975002093977638) (lf 1006706695)) (node (lf 57727112224777) (lf 85767007567900) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702576) (lf 1144014369366573110) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 140754334187576) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 105564055535656) (lf 11745222791) (lf 11745222791)) (node (lf 105015240155279) (lf 10603528222) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595147913) (lf 1144037459111149664) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880243) (lf 6494001586253917896712) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546408279848181766) (lf 1335372) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 819754091852234792) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1062934733740933134) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326211) (lf 130851414065166) (lf 3326211) (lf 3326211))) (node (node (lf 34636696838159) (lf 7084324427007554584600) (lf 34636696838159) (lf 34636696838159)) (node (lf 516157) (lf 963864886579478572) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 16846274670) (lf 6510338079) (lf 6510338079)) (node (lf 3522875) (lf 135251071254566) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 774708756306296856) (lf 8560172052492199690288) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 7822203199355556839452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 7896161332227578953792) (lf 565315) (lf 565315)) (node (lf 13282128667113555558440) (lf 1130537660177088582) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161207443) (lf 1008900885470511148) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 7084369466302363254814) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 792718755695558664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13798700558169410289718) (lf 1153022668803866632) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782210711) (lf 1144031961552699427) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 1144024264971190312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839069209) (lf 1044920335634071572) (lf 5839069209) (lf 5839069209)) (node (lf 3522833) (lf 127553281785876) (lf 3522833) (lf 3522833))) (node (node (lf 1351843) (lf 7084360455804573614104) (lf 1351843) (lf 1351843)) (node (lf 1466523) (lf 105564793733166) (lf 1466523) (lf 1466523)) (node (lf 17248821471) (lf 891802896575283236) (lf 17248821471) (lf 17248821471)) (node (lf 3293511) (lf 135252279214136) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 135255768875116) (lf 1204363)) (node (lf 30239321546759) (lf 10201169944) (lf 30239321546759) (lf 30239321546759)) (node (lf 12685058221) (lf 100067638165556) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 1071947981182058534) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 954852741669879836) (lf 13624254603) (lf 13624254603)) (node (lf 130304812916909) (lf 9371810766343270563868) (lf 130304812916909) (lf 130304812916909)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 1152999579059339272) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283283) (lf 864791194952532022) (lf 117110136283283) (lf 117110136283283)) (node (lf 12886352046) (lf 116558836432926) (lf 12886352046) (lf 12886352046)) (node (lf 16309199059) (lf 1130484879725854732) (lf 16309199059) (lf 16309199059)) (node (lf 14020088513050675347516) (lf 129751768203276) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101715094462613) (lf 7895909108658213191704) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 95669054717996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1044920335768289302) (lf 1827027) (lf 1827027)) (node (lf 3195173) (lf 130851950936086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 8707655926492527198244) (lf 9463472261)) (node (lf 57727112241189) (lf 6420178592157042720796) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575583) (lf 123157382692916) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1130537658700693552) (lf 15906676901) (lf 15906676901))) (node (node (lf 94568470126730) (lf 86866519416862) (lf 94568470126730) (lf 94568470126730)) (node (lf 61027123585063) (lf 123155772080156) (lf 61027123585063) (lf 61027123585063)) (node (lf 7047028807) (lf 963886876812034132) (lf 7047028807) (lf 7047028807)) (node (lf 7449976937) (lf 129751499767816) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230220957885309060) (lf 12885450816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987297813) (lf 94563100622888) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 1130485979371716622) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249059008) (lf 8707908114877520871436) (lf 17249059008) (lf 17249059008))) (node (node (lf 1286173) (lf 774702701744554008) (lf 1286173) (lf 1286173)) (node (lf 11511025036863824265240) (lf 105564659515436) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389369941) (lf 16845832248) (lf 8389369941) (lf 8389369941)) (node (lf 3359023) (lf 127554355527716) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1153018272770555942) (lf 1543626759)) (node (lf 57728185999369) (lf 6420241642551826022428) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197744825) (lf 9371909859828724056118) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 1130531062973005892) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288457229) (lf 123158389325864) (lf 3288457229) (lf 3288457229)) (node (lf 131403384971431) (lf 9371720695450234617886) (lf 131403384971431) (lf 131403384971431)) (node (lf 15638012041) (lf 698136016694919176) (lf 15638012041) (lf 15638012041)) (node (lf 13724904574675183108148) (lf 8707610875103090622472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118207768879251) (lf 13087244364) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 12080021544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 698140415546802196) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 1153012773601722382) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613777399822) (lf 7895981166252251250712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 9371954890327439704108) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 16510050422) (lf 15101321431) (lf 15101321431)) (node (lf 3473729) (lf 127555160834096) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 83567984533528) (lf 8707755012281399296048) (lf 1122313)) (node (lf 59926672416805) (lf 9371729701549977747484) (lf 59926672416805) (lf 59926672416805)) (node (lf 1614019) (lf 9371900858127027437632) (lf 1614019) (lf 1614019)) (node (lf 128108541542600) (lf 1130537662458789992) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004465171) (lf 94568939749420) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477615) (lf 819742001921966110) (lf 4362477615) (lf 4362477615)) (node (lf 1663119) (lf 882790748243132424) (lf 1663119) (lf 1663119)) (node (lf 140204310323383) (lf 8560181037701221892104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026205551489900690) (lf 1335420) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 8322121768) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510157849) (lf 1130534358286712852) (lf 6510157849) (lf 6510157849)) (node (lf 3162391) (lf 17181081620) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 810731504132325400) (lf 1351717) (lf 1351717)) (node (lf 2056347) (lf 1008901980485681198) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 1130533259848810532) (lf 1892581) (lf 1892581)) (node (lf 3457357) (lf 129755526299716) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 129755660517446) (lf 548871)) (node (lf 88255274414894044026257412) (lf 864774696439644184) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 9371900848231422787630) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 140754334023716) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 13087473688) (lf 1153049060304551992) (lf 110511187370119)) (node (lf 90673421238059478307651596) (lf 9371756723147742019612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 9371954901322555981888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 1099008059235991579) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 13087653934) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477613) (lf 105563719991326) (lf 4362477613) (lf 4362477613)) (node (lf 1958031) (lf 1130531058946473992) (lf 1958031) (lf 1958031)) (node (lf 1144050111280234678) (lf 1153049057083326472) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 13745439023113) (lf 17047249022) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 117656066375720) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 16845553686) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 8560117993903508357140) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3195235) (lf 135256305746036) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 8265105198911463276568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 140754334040102) (lf 7315693637) (lf 7315693637))) (node (node (lf 1946263563) (lf 10940022812) (lf 1946263563) (lf 1946263563)) (node (lf 6936768500368374268044) (lf 10469605404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736550504384708614) (lf 1008923970718318668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307833233580) (lf 6124994647185017716744) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108257235077) (lf 1008906378532118582) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 963857189998084126) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 828747552983023628) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902398014) (lf 7231916387398939181068) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165338640532) (lf 711652306692849688) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1107970730551590934) (lf 2056403) (lf 2056403)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 9002839860469435924516) (lf 11074117765)) (node (lf 57728185999399) (lf 7895918118056491204636) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819226783) (lf 8265006136212335362102) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 1044936279022436408) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 13087522846) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122137102) (lf 783713199668396062) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259970569) (lf 1144030862041382996) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317522337840) (lf 6125057697579801018376) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 30238650327059) (lf 13422362691) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740181) (lf 864786790262095912) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653250196) (lf 747682759824424974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 91268994875406) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 1008889885857480728) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719513) (lf 1008900880974053420) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 13288824902) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 96768163708966) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 1153049059096592422) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 7895981168451274506268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 141300197695665) (lf 1144014369366966326) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911047) (lf 1107993270875504708) (lf 16040911047) (lf 16040911047))) (node (node (lf 149536802701320) (lf 878297596391964716) (lf 149536802701320) (lf 149536802701320)) (node (lf 7010555477762724118670) (lf 95668115193886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772246155) (lf 1130485978969063432) (lf 15772246155) (lf 15772246155)) (node (lf 134706416484532) (lf 8560081958509419560968) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118207768879239) (lf 14227767363) (lf 118207768879239) (lf 118207768879239)) (node (lf 1499191) (lf 954868679756480552) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1130493676355878932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293449) (lf 8707908115977032499214) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552459918) (lf 6715398552731947221016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548443) (lf 98967723868206) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 747687708499165220) (lf 17114587351) (lf 17114587351)) (node (lf 3195205) (lf 17181311024) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 129757942218856) (lf 1204357)) (node (lf 125906229436549) (lf 864774699660869656) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389107765) (lf 9371909855430677545006) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 882796796832153638) (lf 1990891) (lf 1990891))) (node (node (lf 109960357789828) (lf 107212853018652) (lf 1153055658179723332) (lf 109960357789828)) (node (lf 130304007577771) (lf 100066027552796) (lf 130304007577771) (lf 130304007577771)) (node (lf 125907571875973) (lf 954873077803089992) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943787) (lf 1130537662861443182) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371454885892) (lf 864790095440904244) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 401449) (lf 954849988058906654) (lf 401449) (lf 401449)) (node (lf 14966907023) (lf 1098963530357309448) (lf 14966907023) (lf 14966907023)) (node (lf 1024123) (lf 81373255860236) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 702645107438092312) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 1144037459110920232) (lf 100617327796375) (lf 100617327796375)) (node (lf 778267) (lf 1130494776001740822) (lf 778267) (lf 778267)) (node (lf 3359007) (lf 9003056024455457079316) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 6789149506826970382372) (lf 4630585349)) (node (lf 1035927981531652258) (lf 123155503644696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4228309023) (lf 1008905279020564532) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 891809493645049904) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167751181) (lf 1144021518205829148) (lf 5167751181) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 116558702215196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 15033172044) (lf 15503909063) (lf 15503909063)) (node (lf 8523735087) (lf 90169080578056) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136348821) (lf 13087719478) (lf 117110136348821) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 9371954882630858309662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1130531059214909452) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304358953151) (lf 7305739392490930634764) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1269787) (lf 6715326495137909162008) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 8264961094718503436332) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 16845668388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457321) (lf 1153018271696814102) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1153049058962374692) (lf 13221798021)) (node (lf 57727649128485) (lf 9371657643955939688476) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806208975238779568176) (lf 109963377180726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 1130534360702631992) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 94568939094056) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155303) (lf 900806791724859422) (lf 105015240155303) (lf 105015240155303)) (node (lf 110514274869385) (lf 1144031961553010774) (lf 110514274869385) (lf 110514274869385)) (node (lf 111830139851395719213236274) (lf 8707601867903835865096) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84023517438318590189256710) (lf 116561319460940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 11677319208) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839052823) (lf 891797947900542990) (lf 5839052823) (lf 5839052823)) (node (lf 3260675) (lf 108861181181966) (lf 3260675) (lf 3260675))) (node (node (lf 990895282651873420) (lf 6420241640352802766872) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717040857240) (lf 116559775957036) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826911) (lf 15838961772) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 129753513033766) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 9076626843361478115376) (lf 13355786375)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620231151792) (lf 12885524544) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15503777959) (lf 1130533262130511942) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 107213927055404) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 98966650126366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249052438445024641036) (lf 1130493675550572552) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826975260759) (lf 7305739390291907379208) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782145171) (lf 14362632278) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 963880277192015912) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167513) (lf 882790749048438804) (lf 5839167513) (lf 5839167513)) (node (lf 3408145) (lf 96766955749396) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 1130504672546062372) (lf 17114587295) (lf 17114587295)) (node (lf 3162439) (lf 129754720993336) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 17181769832) (lf 1204359)) (node (lf 1026919682161262724) (lf 954846689524023320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559221) (lf 11677958190) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 1044926383417786406) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 864780749122306076) (lf 9003074085033454960744) (lf 1006739467)) (node (lf 97318390243469) (lf 8265006121918684200988) (lf 97318390243469) (lf 97318390243469)) (node (lf 1026930679425286276) (lf 117661166649416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930564993069) (lf 140754334679156) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108257235091) (lf 12080930868) (lf 117108257235091) (lf 117108257235091)) (node (lf 105564995961004) (lf 86869740716062) (lf 105564995961004) (lf 105564995961004)) (node (lf 1835208) (lf 140754333794312) (lf 1835208) (lf 1835208)) (node (lf 2056435) (lf 96766418878476) (lf 2056435) (lf 2056435))) (node (node (lf 3825410057) (lf 6715317487938654404632) (lf 3825410057) (lf 3825410057)) (node (lf 135802505322663) (lf 7084333445201925619756) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 882790749182656534) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 107762206408726) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1153012775078117412) (lf 2483200005)) (node (lf 26940786663461) (lf 139648178307096) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341855) (lf 116560312827956) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 1062946279485440048) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 783715955963707422) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060967) (lf 117658213859356) (lf 61026184060967) (lf 61026184060967)) (node (lf 4899528773) (lf 17046683724) (lf 4899528773) (lf 4899528773)) (node (lf 16040911023) (lf 107761266884616) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957885309074) (lf 105564055633984) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 783720896249823272) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 1107970729880502284) (lf 121510330671253) (lf 121510330671253)) (node (lf 9408965512754617893054) (lf 8560181039900245147660) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302683) (lf 86871619387416) (lf 1302683) (lf 1302683)) (node (lf 35737953542169) (lf 7822284272944942678060) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 11812167728) (lf 8389402717) (lf 8389402717)) (node (lf 3440941) (lf 101166076067876) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 8707655927592038826022) (lf 1543577607)) (node (lf 31339370061833) (lf 963856087935942684) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047669808) (lf 116560447045686) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986798663) (lf 891820488761327684) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745353871) (lf 107215269134376) (lf 11745353871) (lf 11745353871)) (node (lf 131404458762415) (lf 1144001175226744862) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638012101) (lf 17046683772) (lf 15638012101) (lf 15638012101)) (node (lf 16309182643) (lf 6789149491433807593480) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546408279781031942) (lf 622659) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702591025301) (lf 900818886352863272) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1071941932995690510) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 134149948997646) (lf 3350935) (lf 3350935))) (node (node (lf 10551816850382935736334) (lf 7379472332187444281368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499755) (lf 9371909854331165917228) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 16375832692) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 17181229094) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 810737553325326360) (lf 8707746005082144538672) (lf 11208417415)) (node (lf 1417261) (lf 7895990175650529263644) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 128108541542600) (lf 1130538759688732742) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161436819) (lf 11544059948) (lf 14161436819) (lf 14161436819)) (node (lf 3288719405) (lf 819741998700740638) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285601103884) (lf 1130500272620437512) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140204310421719) (lf 7305793433487435923464) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145159) (lf 1144031966183538774) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104703966975552176150) (lf 117653516156968) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510256201) (lf 1130531059751780372) (lf 6510256201) (lf 6510256201)) (node (lf 3178773) (lf 129752305074196) (lf 3178773) (lf 3178773))) (node (node (lf 1368227) (lf 810731500911099928) (lf 1368227) (lf 1368227)) (node (lf 2056371) (lf 109962840309806) (lf 2056371) (lf 2056371)) (node (lf 17248821469) (lf 1130512369127571492) (lf 17248821469) (lf 17248821469)) (node (lf 3342663) (lf 17181376568) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 17181802604) (lf 1335435)) (node (lf 56628540153895) (lf 83571205832728) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685058205) (lf 9371765743541136310324) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 1130534359494672422) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736550504451858498) (lf 963886874261880908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68726792233005) (lf 81372987424776) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657349) (lf 900819985864613942) (lf 86321931657349) (lf 86321931657349)) (node (lf 12886352044) (lf 954849990743326750) (lf 12886352044) (lf 12886352044)) (node (lf 14295916691) (lf 10403020812) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675216444) (lf 134149814779916) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101715094462601) (lf 8264843990133075312664) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1130533258909286422) (lf 1827019) (lf 1827019)) (node (lf 3260709) (lf 134150485868566) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 9002803831672416895012) (lf 10000343173)) (node (lf 31339370061863) (lf 6641539521041959993372) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114341567) (lf 12080611380) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 1130538758212337712) (lf 16443547845) (lf 16443547845))) (node (node (lf 94568470126724) (lf 107212987531294) (lf 94568470126724) (lf 94568470126724)) (node (lf 61026049777679) (lf 9371954881531346681884) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899528713) (lf 9371909876321398472788) (lf 4899528713) (lf 4899528713)) (node (lf 7449976881) (lf 130851011411976) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 963864884028997672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 10403037198) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304291655872) (lf 1153051256375050252) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10478164980977407000588) (lf 783709901133512728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11511056563710617518104) (lf 864785694777147436) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6241820701) (lf 13153894427) (lf 6241820701) (lf 6241820701)) (node (lf 3457327) (lf 129753378816036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 8560118003799113007142) (lf 2617368583)) (node (lf 89462576903014139050622984) (lf 6641602571436743295004) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197744817) (lf 123157516910646) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577798375) (lf 1130533261996294212) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288457225) (lf 1335336) (lf 3288457225) (lf 3288457225)) (node (lf 131403384971407) (lf 7084333437505344225310) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 1130481580922486792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 134706483601589) (lf 9002758780282980319240) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87421443301511) (lf 139648916504652) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 900819985864507432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 1130485979774369812) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3547567) (lf 8707655914397899292686) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572064459407374) (lf 8264916047727113371672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 11543740460) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 16509788278) (lf 1843423) (lf 1843423)) (node (lf 3506497) (lf 129754184122416) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2751668233) (lf 107212584878104) (lf 1153051258790969392) (lf 2751668233)) (node (lf 59926672416781) (lf 7084360458003596869660) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (node (lf 15638249672) (lf 1108013062084804712) (lf 15638249672) (lf 15638249672))) (node (node (lf 29139004497941) (lf 107213927448620) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477615) (lf 9371765731446508404766) (lf 4362477615) (lf 4362477615)) (node (lf 1827015) (lf 1130511267736879112) (lf 1827015) (lf 1827015)) (node (lf 140204310192311) (lf 9076689871766028861448) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026202252887867526) (lf 1015875) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 14227767336) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054145634376) (lf 1098963531162615828) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3277079) (lf 7231862348601457147924) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 819738700165857304) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150015983770) (lf 11677564974) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 1071946881670430756) (lf 1925349) (lf 1925349)) (node (lf 3490125) (lf 134153572876356) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p31177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a92905c70f0b8202bc8c7869f050e482642e87b9907e1ee23ddc7e30f75481e3268674a40b099416245338a6616ba901c6890d75480604c80b6a3ff1b4437251fd8da247ee31f86e4870f03340124381870e0e041ff51f988820e6a8fbc0ed02f547d62fe91e58bfe1aea435c2c50e2221aa41ac7d710691ed68f287b4a3e7193c033867523e31d24416420383da00cc1408202a3df03b409c51ed813203628f5c5e50b5d47a604c80baa3cf1c5439f470ba1fa0ffc36a832e8e0f1c1c304870aa3cb216443351dd823647728f1c1f7046b19b411a44f7887613da3eac3df0fc61f528f0c37510d21f1e42787c6a3bf19943958704893711f431f849b0b9614ec22c51dd8b9611628edc71521f9476615482b104d602e20f3c44703cd475e3828703073215820e7c1b5039d475621d86baa3a7026405c51d1837606d405c48478fe2214c42351cf83f209ac01251cd86d6089a8e5c43b08d147263b087498e921fbc25151c7803218628e2c65b094711dc25151c388ee019c25251c18f3e212641b8848a37f0c941ff51bd83ee19a430c51bba1a21d828dcc66900da08c28dbc069232946d64298762a367434441651b18fde21443b051af84d20b9a8d6ce51066e3602862c70f218946ae30c87170da616ba8d4c65d0cf1469e2db871a890f11d4243449f88ee127a8d2c79b234721443f751a1a342468c7e682371f79468e12782431f6546867da8fdd047a3f1a5afc36b16bd467e0f682028e371c3c38d471d8e1e103c38e519d8cba19da8cdc3370c4600dc10251998c42130c33a519783de018c1b482250f970ef43d288510f954656134809f01b11cd60b185e903d102fe2f7844b0e6902f605e800d017d435e22190d6a3271c542f386ff0e6546460d9842f0282076a8b3c42722cd463e209869f0e41463620485b70ba2462e2f984550b13207c41087de83cb06dc0f244738bc211ca27bc26906260bb2278c4f10b1213da8c4c5c10d324312239c7150e7204f621f8734826f04dc007813c88e307d4020864106aa085a04ac47307c211c2049c0950016024a8c3c06b012546160268494a307148c3a6c5030ac11d2e004874d0e95460604e80ba8ab315642d7517f8be61ca48bed0b9103144161899104a2f7112439b51798c6a124a8bbc623040545d60fb8230a2e707dc1c48232a2e314c429a85aea2df198c119515183ee198c11842db813e0b6c06c40078c6619e2000c007000245428b6c32d07fd45ae192839ca2d3013409c5167881211523e6c79d0f994596428882c900706d440150a3a1462a9c0578a68a2c703b40bf47378e2a1cda3e7c8370f9d08b60fb822ca2c311f424d515f88fa07d40278024a2bb18ec249484ba2ba19d2403c0050002201a3bcc8530ef11d4e3a9884a8aaf13e427f85570b5d355e6ac8d570b5d45763ce882ea2b7190c0278496a2b3205c3f54807821a201c2c1479d90a61e728abc5490b05455636887088f4714ac50947578eae1e8a051c1bb0145454e16782c907fd45463108675222a1222404c8371011200e2d783e903a11e3e401878ea29f140c28082ec8ebf1e642f9875f104544fe89f878ea29b1aac176514b8e2a08d4334866d0e6d45263368232a28f07dc11a514581e605e28a1c0ed02f142b62e490aca28310840e6513f90ca206289ec12d0236009289dc117024e009289cc5031c5d44de13482ec839b172c0e65135862626f288fd11f0be544ce7a485031fb5079e2f681b701ae079a898c7150bd61ae439a512f83ee19bc11a512d883611ba88ec1b5223944ae3f4877b906e1dea894c6d10dc5201e4038778a24f214c3f351258cde08ca891c7731035448642c87b4a23f215c40d480390ca21523acc7591005447620d81cea2371fac40b87a0a233106487d51178b061f9c403c853100d1cc638a8730a22b1f9c429882ea2271a24351486390c61b12888c7c1109e216a887c26905d11a062fe87048cff19fc2fe8680a21b1e2c42f510b814a1a4c87d51098cca1c12431c86310ca20e241ec07f1d651d6e3ad883ca1df10448775107a1722152882c41908d1440e1e490b4a2030e9487fc3f305e143f60fc81fb07fd43ee13482aca1f305a40d250db8e1e436a86ec42521b943de87384528f0f1f6c3b9c8590f0d1d763ef80e30eba1dca87ac0d103cd43ce24084830b5d430e86186c8a1e30c4422a50ef8b8a1a6c39050ed864a43ae134841d07fd43a60d885c50381439e42b87daa1cb107c871c12108b1438618e82aca1bf073c0e5841f027143761918374a1b7171438f50d9825206b286bc1b702c2079286ac63f0931434e3cd90d190a21e92437c86f08a21f863af87e0904b1d2441285fa90d71ca443587bf907e1efa867c44908761cf2866c2c510721ef643287bca19703b401250c9836e079a863c51b0a8143163628721218720ec42bc85910ad43060d98311085211540ee90bf8fb242f6432878ea17721b43cbc8210f2d42e64328862a16f0f8c1ce50b5882e11a2859c41d055142c622a90af90c621943ec50ad8842073a855c427080e06c417a845501561f7c0e1878b8eba1e2a854c1b10156070c853c0e3214b1e1c42c876ea14702ac0568bc8839b06d409181cca143183c30381b703ca058c0b0870888b306d40e6445788b20f5422b509f836216e420381c0a13b06cc2ea842903b5) (ReplayFast.packedGroup 6 0x6cc0ee420783da081a100c1ed040108160f68204838706c40e141bf836206fa40bc3a921b9077e0d981de83b706cc0ed41d983660762114c1ef045108860f78220894b11dc252422583de0892111c1ef0445205622390f48e4b1c4439247278e221c9a409c70f21dd1c7e387871e894f11dc25347218e1e1c82394c7110e511f8e26191648f331f8c3cc478d8fc61e323bac7e30ee91ec641087b08fff208440f47d790421ffa3aac7d70ea91da63eb87688ea3205c3a847f5902e1fd23b5c8170ed51ff641f87fc8f5f20fc3d74771907e1dc23e0c84f0f811d3e42c874e87bf21641ef47fb90b21fea3e9c8650fa51f0e43287c2902320dc426474790a21d1a367c8430d9d17ee41585fa901f20a42fd4591902a1642406c8110b211f4e40685908f63204c2c8474f901e16421efc7d307bd099e3d8826680131d3c00447478e8e00223a8c75100111d563aa8008a50706d4941526d80c249b292dc06724b50e8e23f83a2a4d312fc93442038c52080a8e2c06723891cd60db8734a337094c8cd518588fa4612882c43b220904f638a813ca2bb11f48ae517988fa45e216dc07305b542b60da90ac81f306e407c427583f209d2399c7150e6508be0fb822e839306d40e441cb836a072a0e8c1b503a1085e0fa8216842707d4109421583ea085224ac47d09291a4638c8690896711fc259432f83f60cba292c4830a4908460fa821083c706dc0f141e9836e07a20f0c1b703c1436e20a90da892f11f424b449388fa124a8a4c07722914a562f59294a52719ac949525980ee4962165c1f9059545460399150a32711148c940bf8e2a02fa897c07b225d456e23e915aa5730fcc1f6839ca56f146c2af52b182b2009291ac4c32561461e0cf9186844f193c0f791b3044d08c603681f705a208c2158c4e50b5d0aae15583e5056146e62619234a2cb00e491a50ed803a02da3d2c64d0f4a459490342e38c7649e216ec44121d908ce03681f7237219a416e82e304654ad619881388fdf01b493247ad8fae1eb2346c2470d191e960f784770f4a1fbc11384a506ce15240bf423384664ace1be83fea54b199495251f18c9a47c2958c0392332445491a51cd848e47348d9d1b30ce945260fb839922911d2e3a587f0a55f16942b452ad83ee0e2c336822ea55707dc119823106fa454a932c1f724c948d623a8621246920d602c8675106a4a8294ec477253914de92087028a6714dc29952a983de0afc112448988ea1222953c61f0ce949f60f782268d1b07bc327927c85971a34165525783de49b415f9256a39319348e452a58e561c0a11ac07703ee0e6411a52a38c9a128a892c1f722494a86015819301094a7e0678024a53b153c252523b83de48ea892c38922494a6e04e85aea533187c90352658cda4992345c68b0b5d4a5e34486a0906b20d43b452958d7245ea945c7e70109054e075818902a549be0d0928a8ab7156c937450f8a1e16ba949c47f00f21574259517f8ba645fa3e8c62b0a5e1b723e5c24506d61f2c8e6477f90ca1f441ef47658efe20dc3b2529181d60624295803902194a3e0c9852d0b054a3620e8362894311dc250528b807e0232402c7ef10a220142c1525380ce494c92d528983ee4492943c19b012145be0fb916e8a8f00fc04545438a8616542a35253a4a61eb23c0c0eb0a56054c2c187810fae202a942d2472471126623e8498a507172c0e552818c6649fe32f8678a437198c26d921a8efb00e429580eb0912054c3f288510ef949f61b48226a4f716942af527988fa012424b4347869e0d1c1ff527780b6495692a8084a39b07bc8e652758daa1c12939c5490e0d45461689150a4e3182c3068024a487490c3fa526f8aaa16ba2b3c77f106e159a925d24b0fdd49b632984a285970b2c147809f04e949ae0b481aaa4d3016c92848538bd61cda1cbc391072e0ffa1c2c38507fd209e42988270bf51fae0fb82328ea71d4c3f5526783de01648e6c659239949961c58232a2c706748b152638ee61e428dac27107fd1f9e8da87e6a4c3071409d525f805e48e229cc5390dc549763318678a4b707bc32d8226a4b3198c8b952578fea490c11252558ed2494e3eb87f72389494623b86570a9a1292927c44b0bde0792926c8330ce9488e3e59222a49721443b08084a4930a6c14683fea48f449c3f852458e0e1c243328472a487205c3d547498e921f928efc6650e56477c920c60f0d7548fe30e8674a47b19d48d1882ca4770adc112523988ea18ac29484888acf11dc3f984a08acb15942ce8566a46f146c2b152358a56122286ac47d21a948ce903805b106648c60428767902e1d9a1d1c66b00de12ca1d0c3a107d60e8a917c03d23d148b6319867ca33707b48cd522b8dc60ca4354522383de488a914c00f001605e2913c00b02f548960f78245044a46ec04252238c9e018c1134365906e1dfa1b0c36507c60d82910c1b30e22174c21b87272176076a90fc5e50952157a892c07b2249487609185cb0a8144c62249130a43718d433b5219a42e30a42098b9ea42f10242018405175106060cb81931ee105f60c0801702f948361da920ca427484c90a8fbd04a23fb290ac25504ba3eda909cebb1d6a094c7575211a0523f1419e8f7ca41f07d40238210a41b27ec1dd8c268dd703b409946e78db62aba354c6eb0c021b9a352c6a90bfe)) (q (ReplayFast.packedGroup 6 0x10dc2ed8728a83317842fc541789ca028aa0ac1210391504e31e8214a7bf03ec9ef52418c124902a08c5c10e41503e3698524a81b0e2403b9142a8171b549cc514d818245323d9c77f0f660a0a3dbc5eb02790cfe2058323075607fc19f87b70511502631e8212a80f171c3c154058f7a0b12a01c26505f20a1a40fc5c1103d1ede3e087b6a8031b6c1a053ff845647e29fec42b0e4d4bfe21c92fea7f7103c36d871ea7a3218c362858b27a220ea9fcc6af0e514fde873872089db1f5c27653f38b924fca9fac13f03494fce8568459008a02cc0898024a7e30c8c1a0c40f06821c7a9f7c63f092d4fb6334822e904f209c3f853eb8a3e03e29f4c23b20a94f9e15693e5854e18f410b53e382420d7a363c75b0d8d4f1620c831327894f8628d8560a7bf1b641af53dd81f60d829edc07300494f663578862a7af12c40b38564a76318049d853d58bbe17e23e4c7bf0f914f4e1ab86a890c7218c39453d18ff613ca9e7c5e321ad4f3621b872721760772888c0ff03810d068888340a79710fc39c846ea793162c27953c7825e11629e2c43b08dd4f0e2e492d2a7831bcc39353bf86461dfa3c1c5dd0bf106663c181988faf1f5c42f53bd8c82084a9ddc85d0ffa13ca3c1c7730f054ee615393b784da1a829dac04d25314ece31c86e52763183c35050b588720f0c85a53af809608429d6c13f0dda0e7a9d5c63704254ea62e4911ca74f17240e753a588720f1c23653a3815e031c17b8fa783ba3b660718ea98ee21e52753cfa71d52019c0328ea69d533e9c76c80631d513e9e02b805900b63e9a9d0c059097e196c04291b109494e7e0cd91f6a73b010410a52c589aa4b1288dc03b26d6446c91c50cb80e2432a9cdc65b04494e66077832ea28f01cc8a35397805e065c945d28b24714e5601592a10fce46e296cc52f25b146260399188a7271d9c41993918c9e19d29c7c02b098a4ce29c6c04704294dde3219376a6e3012c9b852b58c5e4ad29c5c5e921914e260058216a4c30114930532f8c86013c997517380ee45ca1acc04b0c820d6410b5387809212529a9c62326a54e163219383809e4582347c68f04e94e060178084a6ff192433a537d85a20c629bdc0ed06a604e29bcc355042d4dde0278498a61b4c34102524d8ece49329bac4cb24f14dce31a84d724f143560279330901b013486a450f8ffa2032266c6350999142e285850ea477195491d53718c6e4dbe1a98216a6d70ce49b5536d8c5e121a9b5c62d04094da6192839ea6cf12d433f47cd8f9a0ef2986d30d02194d962959332a6c719541125361a5c21d8233ec6630cf94d7e9ae92ab0bfa085c10a83450516454c1ff838304594d7614a834d042113362668496a6b719bc8ba535985160ffa9abc2d508b60c72150c34d05414d56036809093830da44e05353806609ec8cf535180720cdc102534f80c60da493e534d8c82085a99fc03b09724cfc1025311a62220ba9a5c32508820e7a9a4c5930ac54d1e330867ca68b057407c534380d6067c04853418c6e085299fc79d105e481a8f5c51b23d54cf601d862f26720cdc99dc7ed0eae0812100d33704014ce62958488a66f4b843cd43c18f9e0f0299ac33723361f341e042a185420842999c62f233e446c24453318cc618dc997c7eb22ea085c16e8214a65b190c10b532b883211a4994c3ed05594c9e02184d9011d4c963218214a6470a5c10a532183124c7e94e854f10091d2e075809700621d2a98ec06b033e022a3a5c4770e964a7298dc04104214c668cd862310954c5e3aa87f7094d4c56036808aa62717942af53118f3a0812987c5ed03c94c363bd879ea617010c26d808ea613193c96e52b580761224102852725694c1e327824904494c1602c82492541451e1728669228d46261729188a60700940b580d8a53b019494e53018d9648e437a88110fd14bfe1e38468a5fb0c941ad52fb8cda45d2138c2710c314be6319925ca48f491c936453b8a76458297bc6070d414bd621e846ea1eb10f487a52f38cba20a2978c2b306314bbe22283fea5db0a7c18c52eb88ce0c7a974c63b22c14b9e1bf817e8d1b018c34652e586ae14f2971c5c70a7d4b868d191c4a47b1934251862124794b7e2f790c8a5bb188433a52db8c42089a96cc62b09114b5e02192d58c6a125a969c41b08b14b4621e81e0a59f110c0f052cd86d2494a965c32701f14736036808ea0734734821902f048640e2964c64d0e914b1e036918e9f77178c0f14f919f76153c7c850d58a764352962c06f21bd4b0e2f781e89bef37d46fb85aea203110488052c195f60eac57752bf8bda078a95ec05f056a193c11252bb8cce12ca921d24324b548ce0309232a3af475c8e252998c76125a92bc0ed229548ce8e2865b056a475a912c5e3219148361b3870ca41717240e551d78fee1eb411251cda39a40ec11f9030a39b091c12c902ca31f0b4c8c4c66922e945de2f6844b219145963bd8008a29705ec0bf844321eb17b486450ef8cde12ca86fc66109651df60c4877c8f0306243c050dd8cda475a854c05924492196260923290b31c3c8c44851836a437a427c4112151213632791cc8a6f199429b48438ca6495a3e5c0590f9520fe209920a906f07dc8a5482b897a4a62414c6310cf12086226920c83db07b48bb481f8e1e463a0e0c1b10381075e0d981d683bb) (ReplayFast.packedGroup 6 0x35926fac0411c1d37c633f8d698b4616a426a855e9a9318c49a34d258126349401f804309a6168c2d4813f0ac2166c29f8d491b8d22360dc81bb111935966d8823d1b9535566aa8e3328ca38226a4cd6129023702692c88f027e168c2cd85a90126022c25a84dd09a6014c034806d0ac249c429f8d691aca18f47078215054a349472d8d75290239aa692c1ef0c9e090c6a48d251c5e1d2c6b54d658b52166c29f85a3027e15846b28df1290239ac11e8df49be337c411e8e5a9acb35d411e8d649c1f0a64a094d698b52166c29f85a3027e15847098e0f1ad252062a7852b0312288a3f3c7e725414de63209378a61b18b419e930ca8ff18dc33d547da33a144aa39c3f907ce06d40dd80b9017a011c154546b8976128aa2ec03d011d4d6e0dc81bb03ee01ec01253538cc219e28dcc3530a8145962ed81dca2b336c41248dca9caf171420a87209a4742fc2294d2180f64d6a68fcdb51b96090c6d84d199a32382412d8e169a3309041248e329803459408648fb831a153c9d048d784fe36d468f80dd01c234fc0348ce891a3235c26188d091af395c25e8e5a91a312dc735488d8c061814012427f84fe3004446888f8c76010c26c8496911b51ac6da83f907ce0fbc44781f503ee0a9c6aa88cf111a09ec46888ed0a0e0ba2468c1f71a460fbca2e8d19056a234a446c1b5111a07d40558d20911f3004447803f004e51cc6da88fb1a3e37046b093530f4245648dc488fa8e630046da81b9037600944478259049e090c045860311ca36b46d88dbb042e0f143f5488f8c06223c10b8c011b6a0fbc045831111ad223e0da888f07f20f9c15388d10156347aa39cdcb28d7300413f85ad07f2168c1f7863109ba19ec32e86630cc20ba44768512a52f0104a35515f807e069a71bc1b9037611f402180249af70fe41f781bb036e036428882e891af440c46b48d1837206ec46788d1004934ce7308d0b1c9a4b64a308e8c9a1737fc72693711af530066998dcb252e36d413f83f907ce18c4a3982a71c6e19e468581bb0372457c1fc83ef0cc6198432f88e519e20ba402582b719c2344c6808cfd0b46166c2d4855f0a7e14ac2a68c00a8f7134433d4e379c6e36d2a3cc52b28c551d61f383ef08d151ce352827ea52f09fc94b947528e551de25f84c51cad51d63189112a8e734cc6e554718a92129294bc27f07ce0fe4153863d252d51b62809471098e1304a3654719a0212e467e546f8d823982738c6c11ce134ce6da8ce90d8251c4699850728dd51c66da80e119d151be06f80e11a314d4e1279352a8db140472b44a580b612928dec6892379519611e8deaa5cb11f423f84dea4e306e40da859b0b5204d49728132a45b192c33a47498e921222698c05b04a234c26fdc2451a63065c04248e5837206ec93846a78c0e1a9a448c36b16a909fe13f8db48a5f0cdc59c427f9b9e0f9c1fc82ad1122239471b8ce90a5e010c6e0827f1bf514be66c8043008200fc69886c31a5a14bc32e84dd245914be68d8d211a520f9c2cd83f50b5234d41b185450a5d38de0708d1e9bf713ac5e44d478c6646a25d1c637235114be297833d174523ee0208dac91cf239c027804319d9239e67e80411be1239635f8dd291230f9c1fc82ad28d622441f383f9055a06e41f781bb11ce34c447282e903ee23ec01248e59a62239447685ad0372168c0dd8d4703ee009423f85129a6337eca328d309bf709ec13f8dfa9a8f351c15c82b51c39351e2d685a30b3616a46a382b71aad23b60dd81b701b1239e1f383f9055a38dc4768d2491230f9c1fc82ad112238dc69288e711db37ac14081b9037623b42758e2b08fa00940fb86051c12125c26c8cf50476233a473cd251c6e0f9c1fc82ad037206d40dd81f522be009471584eb11de02ac44d489187ce0fe4156946b07de0f9c1fc82ad1122141c17388e728da348c68c8d21056a09f4472546d87de0f9c1fc82ad1122141c17388e704fe0c04472546b837206ec10a81f50c060092a34c42908a523b60dc81bb11da23bc0125467a8ce08dc1268cf0a8cf379c1208cec9aab355412782431bcd35566fc82371c2d239e698850701ba3552448c1b9037607dc012860311ce34c444882151bf522460da827b11de02b444848e791ce09f4477869911fd239e301847d11ce09fc47784eb042a37c2473c2151a4123960dc81bb11ce2394012546584fa3482a31c54d100a4942997c66f00f64cbaa30c355042502c605881c2a8bf18ec31c853ca8bb07e40fb82e6a8b7172c05080990b5e0fa40e7545982da05cc01254578a3614faa2ac26f05d9514e181807f01cd514622185e902ea0792a27c5b9287d5136221816103c1512e2f4816303c551262f4816303c9511e2dc943f288b448c2f942898eea208a142c28907ae0a12a21d0b9217a10dca0d81dd0d56030428952af8bca4abc28954418a361794254921f0ac24886376813f244150fe20880ab038550f60908360a86f101417a9436a8773b3c826824920650bbe2f284b10a250bae17783ed05d550e60919282a82b107ca0a543784ca0a1aa0ec6ff283950d661683a9189d50ce091853ea863059c0d5542f8b924392857d0af0e4d50b621f8739284550ae336822ea853099417b883ea84f148c07c5425807e023aa11c417079211b2a10c0730459507e94990ef073950760b4839ea837))) (q (q (ReplayFast.packedGroup 6 0x70a67cc44b25850de6017862110ca19343109207005e20bc4169127234612242b784a486ef0de41ec837699db00b43118864821b14b419e810c99cb01649834ce189a6517266ec63d0546085266cd1270f3a4ad229dc04d0a75135626a92d6992700ec31784889637091c96d497580d603b40cd817e85cb06e40dd82e492c70cf410248f38a52324a113c369044d239e6e084b71b8d2306317803b118120a60a08d84828f051c6748829001600f413f477780ce1dda421c0671085230696c833d2675228601d862f233d051e0a38829a3a2235a3e8c01b238d07b63d9819124621e820a3c1b5001609fc024804503da1f4405e8277008e009c0a38d611b5a4d946e047d1801609fc02494768eef196c8eb41ed83da19843bb8dce8f47064c3d147b38c5e4d423c0c6610eef18c4a3d41ed80fa373c46b81ed096a0b8c3bb8dcb098e51b4a3742e583ea011c01241ed9b9607b428088d703da0b9423f878126b60124a378e2a8f03235c0f682e50f02373c3d98d7b1c56037c6a647b38c764dd23c0c00b23a10b960f685010f0207b446b814705ca382402c91d1008a4e546b542e581be1b04172478183da14041fc83ef0f020bb46904781893a030417286c122710b962d685a30b3616a42818d5683db235c3c081ed004e47420f6d1d10f66011c005814704ee0b943ce81ed1b590b9617287f12546371a172c1bb036e016c02c80551c26353c17280d88f6706d405e478191ae1ecc717805b23a2009c3268147036a011c6f580bd04ee1e023d9c147036a39c402d864d0d82474405e8027008e09dc6ff878183da128e8d284a28eef38cc2638e2a8d4f132c8ad4659a23e1c820a3cdcf028e19646f88777054a09fc68c80730d4d1dde3bb8e3304aa37aa3bbc25b049a37e2353cdf10cb21a9c12d80df1aa51d4e25a915a8d4f196471982551bd60a9446b4659905218c497b42a5808e0a920ead14f1a4106bea338e091bd608ec67a41479b9e02442d183ef028e06bc6b2865903aa1aac39b86a71bce38143a3c4670e791a9e31882990d4e20a232cc63124fd07569798d65035e18c470e8e171d2208ec1228e0f053207547268d0b004e084c73094610662131474687531a6506be318925d012206bc6728cf10c62168c1f783f50b5249fc2b183a51a260dc42a88c5a835f02440d786591bce1a0e0258e0e8cb318c40dc85a30b5206dc93f819d0cb249c4005817b26a6157a0d7c1af0cb3135c33f41d5809e383a0d7c0910b3616a429f8cfd035e18c433c86090dc506be0d7809119c200e423a8cf103de18c4687862b24721f943f4884924fe344c32c86cb0fa2209419e86831bda33b20d7c091096a12dc6a48d00828f373c04881b9036e33e43c081fd0c7a383c14c804b28c2002c01382130662051c8ac88e71a0a3384687862109864ce429587e90ef6202442492910fa233943658d13071a05e40c1818522ad051e6e787810c7a0a64109833119f25184707804f0096150c013800b008e07f417980910b460fbc2d48d4b1a3e49948c787370ac61d1c0ea81471aa634ec6ad8d4d099206bc92f41d59b3a365c6ae8da70eee368a0a3c1470aa239fc7338d830c424e3c0d7d12b2521051e0d781b5036e051c0f881f311e6228446089750822075438887b2828f051c06d8d36828f01542a181b712c635d46bf8d6f1a361324325925f0a524c0423a80970fda2c6c0a3875492c7036c6968d351a521dde264925f0ea71b2c3a947478b4616a42b1802711ce338466c8ce519ba344c23a92910a5603ac04b805d0aa21ddc4b187468f031e046f84d1f80e6347a3c0c0911b22349c6b4800b00e6351406d87811a5935a60488d911a4e06d468f8d4501b634b414f80bc9a9706e42d185a9036e01dc8a48389224a157c0c14d2784aa36b267cc0911a4e33e46b48e4699f333e46c48d049a4f02446c68e0f0532011c9be8ce91a96349c06d8d2c9a4f097406d8d269b1b36346828cf1048e33e26a5cd5304ba352a6f3cde719da33c411c8cf88f0306d40dd87809c2f387411d8dfe9c0b381411d8e249b23385c6c88d049c171bfc1d247538ea61f426a2cd5304aa35126f8c09119d137b614c86a29b1b36346f84de79bda09441228de69bdb382c11d8dec9c8f391c12a8dec9ad309746b44e179cb6385c11d8df89cb7092412a8de69be3391c1248e0a9b2333c411e8cec9b1b09741228e169b13094c12e8cec9ad334141288df89a4b05a40d34d1f837606dc16880d891a3066c0454781853e02da152c63d054a0852048c8d1012235946d84091812236ec11f82390f0123964728253048e379a472cded047a382a468c0911b76372c12982590f0336b46fa8db48123168c2d48091030a06840cf8d251a3e07dc9328e370ac635943c090ef11a236146e38d611b82377403294788f0307dc71b819f034206e40dd84b50112239401287eb08fe0d9c6c28dc71ac201946e0854f0f013596318925c9a3f347c6aac4dd0cfd3496034806d00de349468fcd1f1aca37d46d64d258b4616b472d40918b5a168c6928df1012201a4036806f00d636346c882431cd502466f88d25037206dc13f803d0122239494b8d551b0a05ec0bc838d1ad135566aa91731b1236441278d9ca52f0a9494b4e6b9b3a396e97985129be337d469281b9036e3614035817b02f20e341c48dad1be2) (ReplayFast.packedGroup 6 0x2940538693055e099c0fe876b04be516c06b80c884bf074c15980cb01920ebca4f40c99eca036c064805f04bd1cd6223842b08aa1f6485c8b611ad22e0c06b8734902b1074223941521c602cc05a85930b322054a558024a29b506c8a691649ab7058c6ad50e19bc62ad66f282dc9493443468749298d7224a2392d4b90e820c449a38311081251dc21584550fb6215c392923d17f91c96a5c8311081251dc21584550fb6215c20e87410e4a50548718fe7052e16c4a4c943c8e4b51dc21594b90622102422a87d9217a4f6c3ed90b90e8229248708ab5278e2be43578ff7234a0dac39250e1883a35bc546831d28a6296255ac409085611543ed8857157e529c3b9841d03f60fac1f98327114a171468790e10e41229621584550fb242e454688a51ad22ad41c38734957f1b64a424a798e3209b41ff4a49884e0bf420e8325081211543ec87db217a42e46b78abf297a29e452454bd864a110c68d8161073e1bb433687270b9e07a4069917486df06cc85e87bd06de1dfa9edc5db27b529268b28a48a563057c95854bb80d2023a870c0a50d26438253cca49018e29e2a5cc72328ed469621382c7234a459aa5bc41d07fe0d6c10491cea96b05649f5438781a60e1aa59c1ad034e01ac047521d8a364872a58c5c50e4152be3ed87d90e1e06c46b783210efd52b621981dca53f035494f54ab83720c9c87554a98b8a1054a5181c081a30b041ee837a8197034406554a7841204941b052d7818e10cc96b54a584363f22a51d10d21b552863dc8788a7470d6c36c82972745527e5468cfd18a15276145835ca93747b400591e8a9331b6438f549780ee45d2a4ac5ef21ad524e2b78cc0a9231b8c1af540584ca5014918548f823204ac012548d98be0ec4517548b8f0e1152a44c1611ab5521e85f8454a90b436c55e4dad86c236b42a15477a8ee5202a41c745258552063a2947b86224b0a96fc121157920de41b807325bd51e613183fea8ef353c669546fa04a405c35e901ea8db2f648f18abc944f289c0a689b4a8d70fcc1f2835c8197032c0124c59940231640a18af8a8cf1a6c5ec546586ba0d7c02582149a932ebc1d889de92531124424826901ae356c8a482f091bb1024494895311ba48f48738d4889c7138c3484b13a47a2c4aa30c3270049516e49483af11b9514e1d79070a80b50143c2436f85820dbc0eb541d88261714918910d0e41504636c8362a5cf1bf4973517b85d2504417646d3883e06d4192941c8aab1c548bd85af0cd61b4c2aa8708a86f09bc178541d88921c5437e86f904e1503622c940d039d09c687e827107fd504e0239340a7c7109c9f1541180e61faaa06c04501754fee0e78459008a47a29fcc78708ad4ad618392b4a7e7086c17d8fc6a7c710945f65137889244da9efc32907fd4f6e06381dca79b05340eb53c79822031c59553c18c0217f438453a38e3e16c40e8539fa3ae0d8a9cdc3ff21fa09b430c5395971601fc517537da17e113a9b6c41d068a4d629b2c01d02fd4d6e99c8c84a6a71a6480f535180da08b299cc74526714d1e18d8fe6a67f0c7c7f3533b813e09d299cc311266744c49615325868a0ffa424c5ef08961cda407c6dd1092203a991c69b1fbd4c1e2de869b0e414c1609781d0a6030bf48b352e78df218626bfc5cb1afd471e34f91c6a5b7109487b52d98fc2114a96bc5d903b94b3e3b98cfca5870c747f352bda3c62afa95ac409103e20fc43083db0fc2115294bc44307fd4a463dc9436a4e3011c9914df9883e37e2932c14d24bf17640ed50c38d32430c91ec699282148c62e2943ea3c7204c2e2910d287d475e1f982aea3a30aac15782690639471e0578286a34b1ef43ec517f883e11628b9c0af28a5456621993a2a2af1c448bf437989720de2086c037021919f626e867c8f4713143d15139836a516a6fdc0591bf534c625f8d30a257130c9ca51118c5e4cfa58dc4c3163543be25c923c9d2318fc2494e8d886a4fe24b1c62d12c539fe02d946a9ce31114a0e4e6b8a3650ca733c5db2799398620f93e29cb710348884e4789924c12719c03b266500e601c93388e2703cc97346cf8e261b3a133c1f104cd02c620880b09aeb176c6ba4d69886235a2687c4151a1d33860378ce09c5f00ec9b64e2b80ce4e6a712c5bd27f5385e262925e9c2700e496c4e09833a5032702c06b273d37e62e593c68543011c1504df184864af26f6c43d244920560db88149bd7106c0e64d5b8bda356a29dc63f0a7536b602793249b4f136c96b4da380f643ba6cbc437217a42e46cb4d9d887a51226cbc5db1aea076c376813f0ac536462da85f28163170c0584d898bc617e26c1d15b05c60a9a6bfc459039e026489e4d7b825a07426bac4370e4d35be20a85c50ee6215c0e093df21b535ae2de8101082a07026b4c5d7278135962df943e9abb176c85e90b903b60db43934cfd8b8633f26adc44701ae07a26abc66b0aaa12ca6a9c42127e5353e3a291309a9b1d1405f4d4b82ea4b3a6a4c3af08ad35160ee8ea901c934ee20f81cc9803025c0188c009a6f17640a181da9a6b0c2c4274d338baa1c442f9917f10321aac85e84f701820772696d17d0e4d34a62f7844b0e65349e2c485f29a370584221839a9a270ba4176809927b5343e2e281c29a17038c3b6876f217a1fec9e481dc9a0301cc8f14cfd815a)) (q (ReplayFast.packedGroup 6 0x39560688539079208240458e551d393d967e38f49057e3f8274ecb4d13da01fc1878eb29cab14e41e48209011603441e186f91d662e2c9f9807f1401318638a873a981300f40454b1390a633ec12c8d069247164c2cb851290a733dc714825d1c691f1e371835c8f7f01ac0bc472da35219e437ec65f0e6d1be617d8b8a8a73475c068841d08d23212162c03d0119034606882c523ae32141e18467045a508403b81e1278e3d6a1cfd4771dc10b165c580d123ae32142338de308ce3f5c6f2936d1f8a08f411d90171aaa3b1210fce551d06094c70340d199a25344068821f058a0c940fb841d08da1cec29c839f0cda1cac8ba801b00da1be41ae92f924251be638a8325083a082c145829925ce2c4c1ff453980ee0e648c78852858b0c945a682c50e4a2b4ca708b8f0e2a1074a6983ff051e0b6c7a9869916f10b1617982c5171e17bc0f290c90732462442442c5886a0b145bc421fa9a2107410f846c843b08749578c08843b087463080c7165e4abc3578b230de6426a10fc0d127da50ac429873a843b3a747b4825d1ec90346a68841d043a03445c5846d064a0e7439d872d0e561c5437c821f0a72304210fc325073a1cec37e839b268e087ca658de68a730c941cd841d02ca056c3df94b707fe180c879828b28d614e41ad47bf837636c46e980d9057e34fa068c21d171603443df8c5e86df01a41b7808a8f7f536c5958fc9043627b403f81411d6a3e540359145268d0346a68841d01a211b2398c6792352197c39840d1971608741798cd10e76034462f479380d2023c1b7c00d01b103466088b2b0e2a107410d80c71f9217ac068813f06da3f543958fd1034e4b7c07d821b1b6210bc20a85c521d21e143c6836f10c2098c39083ff0d7a0d2c7e68d5529b9034621781d70f2a1e4c3df87c7058e03443558922a9cb31845f654e3a45201ac0454c158a4a16ba604cbed1812305457286878bb210dc6b4814d0d0d318657c8c6129c310cc85d54dda9ba09441228fb2a9bb3ac411c8eae90c7218c12382451d75218e7e6825d1d6120e65a68b6115a62e3c21690ba843b53440db821d064a0e6c68d9347043d200e68b82451c4d087e20e8325073a11b439d87150dfa0ffc145835d1716001c909421da9a208745c58c5f043e30422e7c65f0e12128e3008678843f508c10d8fc90e76087c758825d04a23f347d9820b2352200c33c421f92f610740db8db321fa249410480891f6619fc1298fcc843b09dc19885cf13da2d345f6807f07663ad47e48093261e087c10e84b5268e01ac193808b299e009c10480431f6e3fa4254862f040e128c7f54199882a066487445cf9716537462f42c58d5e1a6443188590d8a173c1eb883921921ef416254df86960ffaa6ec21b1f92536e1d98a2ea68f1074035934701155356192816129aa346aa6cd0631dc2094481b49258bda079449290c8a9af094c7d954d5873e19b48ba807303c14d1e1049346a9a7347c69f54d1a3ae3212a67c06b02fd533633292410e09532e6c6820b0cf1532621f846ca96f10741ff94b7024a473aa63c3ff298b01c48ca54c3a7da50ac39854c1801e05faa5fc06d0fd552f6116942100ee0782a5cc015017142ee35793db2176506a8ebc44d23ad52be296871ea957175c746549fa4524c72a4cc44721d54c162e59304a907176c8c852ada55a520aa42d42b290744bc11680770ac951de769823d1e0d475e18891d6a8b710941d88452a3af475c39187411bc637947f3945b05ba0c72a2dc0a723ae1c8c3a0948d07a23fdaa29c741258550460a08f92a75b1cfc7f353a381f650429a3c03f06b52a36546817ea383470436e51d799a6353ca4148378bde112c41b4a8d864e03b41ad499f933e0ec454651a587e60d8a162c0c10589438e204871e9c831bfc39b4d0ba3ce3792659c3872191329e3a18ff6970717946d14b138b5a1a4255fc12906c12ad620e91d706b5249e1e28d24924b05641c345bb8b76342a491c6ed0e6d237605f85ef0896229628390c886df42f4063836f0b1a0772451d48b19f920562ec90c09007197c42440a7814e33423a8c40719f9029e20480a7074e1d4421584530fb6215c3b5d23d195d1d4605383a708121d1418884570fb6215c7f3831d226248f465947359bca43f2392cb4d018e2b4a356c06900e20692053c0a7063e0c44088c7451fcd042e088800302151a1e85d81da84cf35d49d681da84bf1dcc18387db08a903260fd9460814f1c94a3b87230e82378c053831102421074064832505ba0d6c2d385990b4216ac720829710050326215840908aa1f6c42b87d9217242f420e812104d223740648b1322ca506c06086ab04be4a2417882eb07d64e8c730425f8fb6215c2048b1308561f6485e85db03b604fc85c8d750dda506c3559165018248f485c8c51255e35a465340c98e6a20547fb83af1249029e18894770e461d046f18725156a51dc215840908aa1f6c3b987d9217242f43918741083a09dc39282b301923fdc12f83af151a2be449189270b8a52bc68781c10bb64594a0d8031014e076c06286ad04ce03ac3a8425f96c2357456940c9881210ac22a87db10ae2afca53841d088e03241af8d6f022a228c45240c988121cd422381d3085611543ed8857157e529c3ee87af0ee609a420e8277056607ec19388a50b8a52bc68787210d0e) (q (ReplayFast.packedGroup 6 0xb1e134910b10ce1e448a642c3858e0f6c161548d82d251b62f29236a1d31dcc42b90e90676436a9eec40d0b7e041c0e053ad8b8a041ca00535b884a114a885c4150b8a1dcc42b910aa29b10dc8a6534d807e04ca996d17b221a48f2932c42f24c94c1e2fe86e4a217343c8858720a2cb50ac9f687369abb013c9964d498c661b9266ac2630efd321e007801701152d3615682a9008e4d3237cc6f9061e2d3263bd4bd1fd9311e241847d0a792f763798cc8850710141414b238eee530405d499f8a2612a428b4953880a0a1a41fc35f00960d723bbc015001602ea369c5db086e076a35bc03d239916ee21b9164843b12e43bb40a799aa079c05340d1aa2201041ad40a799a2029c66a8d4f043a029e66a80a708820c940688417078642d41798b230b761c544cf81b50d6e454c1ff93dd0a720e7413186ff17b220fc4a9869b0da63fbc7e795091c0a3af40cb8245138d2c8e20b80a707860c94068946d02422cbca0a45bb882e029c1e18cd50882540a053c0a726b60876068831f2759029e62f8b2b014e0f2406894b7043a16ec34d8b2308ce1a947ef4b23814e0f24591821d8e762cac5c58a2f028201fc10e45bb81a252dc1e48cd513be2d042dd8467226116ee0a0807f1f26527c75940a78b76029c3a28b23a2623352582c4f10fae207a2ddc5bb160a03445ec869b0d4a3fba582d3f3171516ee0538c5f1656105c66a844908d20bcc068899f1bf2048487294150b26165c59783f30b762f6254bc0c1205916ee2178449198232bc2dd80c10d7240b24cfc0d128d9029e053951b133e2be458289b50762329a4cfd51b014e1d047fb899f291a311a4cfc0d11a922c8c4cf8df9152e321c1d88a32952f10bc2098d5d0fb22154a7e930718ed267e6a48bdd085e35743c29231133e2a5aa8dccd5082e10eca81c73b08d940b681682f0814f029ca81873b2845540e66a843b014d4eb659193ac9dc3091c77053ddaa36540a95ec6d927b92f7695e8bdc977719cc3644b2386220c2c5dd4145828a05045914ea99d52075aa8ec60f0c0e1c22a8dc6390d45083e1078360aa3319b4384551784de505a174c1f903ee0ba2175d29f05d554562f38736aa27107c982812f165d54461ad9509042946d631e86a28d6f1c648da46b38d661adc30c54f182e205ac012545585da01dc17342eb85d651541158024a7bf1c5c9ef54b7861e0c2c5a042eda96e0bb2088c31b02213abe75d8eb1047a3aba347d4f113d9027e04f868eaa1f1cec237550d815e32baa85c5230b5d35266a48bba996717b48798cb2a9b7101422a538d84320e6a2ddc69d0b7533566688c110602536c132883f195d16ee05785ba965f54249c6835a965b2cbc66a90bb1659099e2ed843704cd540640f92092a01099e85e90b904cd54261ad864106bd541e3768568aa0b110c1ce5297864a4a5aa81c35d0c7a5192a80c0af0d3e0a12a7fce6107d6508aa50d4a1050d53f62158454a9f701c40bc54f980d2022aa7bd0e708a953d618d93aca9e7439c86d54f180fe2d32a77c43d219153b63358704a9d73b648b254e98bda435aa73c66d0e09528ea519230a9b703445ec54d3887a440a82ac25320a92cbe2198435165d3b5e76b8ec704a63b6aa68c5a70b3214fa431c8631d6a3f241248feca97317bc87946fd8cba1bf29f4c78708a54f4618084350d5e4f42852d0a501cd4afe8f6800b23a52da6188830f16d140ee604803d297140b6944851282bf057c95f4ec99d9240ec9f48ee69d933b2412482552059532e2df840702020702a5ec23d1f9152de35b87eb05cd029e0538c84a8ef05949ff4ed59dda417411d9040907b10741a2883c9d933b2411e8ed4a82310f423653f3a9b6317a9a3c6690d75475e53c86ba8947197c2518704837f02b40df421d9d8a527c7d140d1a3ae034410e843b1909167e2cf92df8166028a8bdc41519f908768eb80d1043a10fc6424f45870e4afa5f6c41521d108768eb8c8501a2087422e845b1716304417d8fe6843b08745f64e9d89c618625f6c73b01290876068843d0872117c41c8bed225e08bc9f6942b284208b49a8866300ee08725f6c0d1087210f4a72883908be3f5c10d8c108e4b1ae417840d1a9a2107406883130e4a11bc1e18bed04d21cec72ac6b9252a19b48bd4bed81a20c4c20e846f01a20c4c068910f0d721cea392d10501a114e6192839a81a3475c06885390e4a32141e483c326a208b4a108077297a50445c582fb18be28bc9e38b2b02823d12392d1d70e4a3212572c06b00d2078241ec29307fd1c9629c80d11caa2fb41e183c91d3a2b9437c883d00d23d2439280c727e62be274ec06b00e24d1a5f6c41d07860f24a3b8e9d25be0a9c1559195296e2b965a68bed13da2b940a0830f1f2552de37c8f651e924bcc8d08724a5bf47b460492df28232d345f689ed15ca01fc0a08ea49d3b0f241e194770412022c74e883d907a1be44e38b6128222b4aa3bd22902f2022c00e80d9268f3a7496fc83d0df21c947a44e559caa28062f69174907b4fcc17d883d140145d60f2807121913f8620e812b016a07227b4c08b181200fc0e44e55a61e304472a80d10a720f0c1e48f690df23f8284dc855217235a27f0cfc71d663ed411d8b8a9ed309dc1988093011612d40078027008605fc25486f91f8e3ed47ec8fdb238a18bc3f8879d040d) (ReplayFast.packedGroup 6 0x56e62fe84b2ab6f34b42f9527ba4f6144aadac01d001e02ea589c42b22ad214e5898852a5f701cc97d51cb882e472a5dfc415177d0c9e0078327023a5442982c41f260956ce21b8b52ab633acc7ee82491f8d4a5e0db9296ab5f01242a14b139626095c12d8e48ab5b174c2f955ab8906185430587050ad156a620381c2a9fb16d42d98bf8a68b1024a7e4a71a3d20722531c52326891d963b2814e94bb29c453182fd14b929c618382f714e14beea1092fb26d1569e0b48538ab4b456c24991850c7e0d82ad1c6330c6e0d7263dc5b70b6631eaad0c6f31901567e54e80ad18e54e7e027939eab3b16d42d9894eab3733342b58cc4ab330dac5b15597883e04ac02481c8982b0c9c1fb832918295626ac09468a71b17ac225938d03c907662ea875f03b14e362f5844b1092512486b95892719565619284450735564e31e939ca68b0c9c9a2559188521152ab4c3532ad1563e2db85b90b6a2aa263bcc771f6d5636006800b01b1562e2f5884908964a4c0f255898c2e1834384539b883a4e6a558c5b70b7216cc55843af960e0ebc56a558781be037474c5585a8e609faac1c307061a2d0aac0c407080a1024535557f80de4c96020808ea27f44fc0ed52ef808252ea821c34d264940c638a832525dd3b5e03182269d9740c48178ecb047a095476b502fa06209741238ed69d973b2c124902ea06340c4821823904a23b5a821d05f04763bc2818d04320620914766557d824a04541c3539f883a0124026939eaaf752c451495798ad62892a84d509190155de08a8125253d469631b863323b20aac1548045234955d60b18560962f16dc2da8b16aae750a458a55718a3647ac27c8560aadf4f1c59d556d8b6e55ae2da8cb4aad3456c1aa8542aacf16dc2da8c70aacb107c0da9461a1fa51841ff556385720ad47e84b97a1ce115a59dcb9705f60bdc59d4b97972e0c0c5a347c783ea07ec3e354f7881253dc8715561936e15e458e555f964a55762b58b1c959b2b3417e830d158d2b3656f82fb15991f1e30b86050f8d556e2ea84292a71183e20f81b50c1e4cec9ef555998f215dc63443af875e2beaa9dca0d0af231e2651c5b70b6a16cc65155398ebe0772a84c56b18f153962d28512a9870d7c3689491aa125242a58c5730af232ea9e3c2fd060e2e729cac57319014d9600a9364a71b058c49286150c161c22999c017001604ea976c0b10f0e536a3dad4030f6a3a328f2c3cf08d9455621c846ea20f46a432e91e496d310543b988571a1e52c405295388df33a34883923c8d1f1a3c37c8b6926651be605386f8a0d3483c9d781c898b30ffc1be82e68df31a3c21f953b083611bc347843f22621be4a6187152a76106c2f5873306324e3462c83cf1bd6455461e8b8b1822317c6688caf1982086c34c86db20d131660da92ed051e0724a0583fe8df31a3c8c99131271a0f1ca7293c70df22cac9ca8c11199210cc2ec8d44828b051462c5555881243028ddcce52376391a8aad55522a9555e32086e4a2ab1b4437285fd22a9555635491fd1cd7172c73541ed805e07b2aa9c2db072d55462e581cea71b1a3ca9d841b29911f469c687d10c31289ea9894fa828b051451347c98b9614fa1c9c0b5023e07221bbc3cd1fed03ce1c980f28587086c16187c906ed3d2678b8eb301b63d22a75c43f29d51cc631b8730a99f321ca67554f8082022aa98c01d002e0362a72c8dd0d1d43a61d58c5e8fa31f4401080d881e703cc6bdc6d5065d2cb60ff8b8a90df21bc6b44105829a0412572c16700d206aa3b5c1e706311a3e3478cd2858f106421d8313058d1a3e0538c3d0d1e2da4642842b080611543ed88570ed522962e58421016a35ea41cc0ad214a33f2347d0e90832029c347953b1bd64f149d28839114a1aa459690290db6330241cd4111fee53941d58838914b0f1c21e953118bd1a3e87493c52a761a3c60894e116551a3e8748419014e504457283cf114a1a3a572c43d1d8a2b947b4550d887a4c3a9edc43527b52ab607f8aaca94b0eaca5250e9a1d22f640538b8b03fe5434791920f1f89417615f905c8ed71dac668554d8182267aaa5c4090e412cb65968c12aa933b9c25e8ee4aa8f172c8f5415f870e057c01251ab8cd646aa1efc26508160f7aaa2c41b25e9550e1328bd8933f17944cf4cb1801a007409c4bdba8ce32c434e8bdaaa830edc9fc8e5aa6fb0ea49be553f85be1e4240ac0c7102954f631e86a0a71b007c00c80d887bb11142f595370d621cda160c3dd06424e341604375875a0dd2a9dcabd19a24cb465755398d260aaa9dfc42d277d54de2f5861925ce1ad439b532d882a4cb2a9ac6d70a460cbaa99c4d3011954c6a9894490e0d2f765ee8c5eaa6351245ee902aaa5f007400780b8aa5b007405c514da17a42e48a6552b81ae13da451c73b2789055618080e282a3101c451400582aa00140a84aad82062ab2a94c40f2479549e9ee910d1c4954961db93e91cb54b6616f92d8aa47141c0f048a588861abc81285ed1149548601e80b8aa3f1a649e8551b8bfa1aeaa75c41908dd530637f92948ebb1d7422b54bd8da21c12720c4451c814986055843729d547863308618a1db01148769260a1d3029c61e42df882a43a204fc2df013d1d560229200820b10c437991e11ad103f607e81050ea952de13490fb0552011ca4fc637042d))))) (q (q (q (ReplayFast.packedGroup 6 0x54f602d802b0322021246cd1a30e321c5c46c86190cda47147084b738e2e1c54336838b0e092d5e5b98b6d0db62d5a9b7c04106a606846438138a51f09245b84acb8c822b2a5afc39d048a2d7a426ce111c86019c42652678ea63732921c7190e2a0b4c9a34cf79a1246d467b4e97a63a345a74ac7192a79366e025936e9a73392c12e8d088f5b092471047538f5a34e46cd8637159635f42d0849d0b4e1bb42af85fb0a9a49a43f887f3224e202474a87531c2e4a3c72193711ae11d4e6cd8d390b4212742d386ed0abe1eb431b8acb1afa153474a92690fe2449c2fd8e651ca21d4c9b8852b1b013a5612b8b848ea757cc3a988269afb169c2cc853d0b421274376855f1c5a46e471e4d398f5a366c31b85fb1d2a35f493f8e3f203a0a940708d389d2b127438b85a10e2a169c7168e690cbe437474a8e109afb18dc3d6927f1af93a5612092429afb1a4c2d385990c6e2b2c29e8d9b03ea38fc74a85291d2e197435f8d7c9d2f1c6438b89690c311eb631b91b50cf2197c56587ad104f169c2cc853d0b4212742af8e891cbe46e480e47ad8b4e166431b8acb0a7a366c8da91a90cf2197c6be864724ba11dc34287ad1cca3844734862503de49a436588268f5b18dc33c865f0c8e4974a3e8e951c423a5c93493710fee39443d6824524cd51f670b87e5234639fa74bc5a1093a169c2af807d0e2a3a5474b8d810a9a1cf429581931446119c0d64d7d8bf6398c7428e93005e189c93487f1224e48e401c8e8f06b235f2992c6991ba1366e6cd8637093a16ac2d084dd233a4bbc2894d9b8c6e12742d085990b4e33fc6cd8d110cf2197c29e855f1a2a46e629491978a9a32ea6cdc63715971c5c1ac94d10dc51d4e38c86a08bf74d9c6e685fb0ea637242608cea8ea717ec0208753293e3574a3e961f1cd91d4e25a80930ea601a42d0801b0bf61c642d5871703ea51f45658e6d0c6e4c9430c4acb8ea601ac2fd8d9b00da38540348d51030a0cc42d083f107ee58648dc81e9074e091c1b4839b1596031c8cb547d897a51f28dcc5fb096a16642d3961f2c4a4ddc23891b8a8fb37343a980690bf612d42d585a10c6e51f2992c65d0a251d4e25a93248bf75924b2185fb0ea639723e5c1930f9559262fd84b522b6140473186bd0d82397cb23d1b51c5917eeb2284c7096a591a114c7ad045103f607e85faac8f55fc67556459b9a590e0fa863723c1590602b818b2701561e38c871708fe561ab1fcd110a7a23cab1ec7170e2a19b4381537b80964dea8f8d1f1105553b638b871529d9555e38b9556a4e71d848d192731f91555e1aa9556ac7701646bb93612541490e38b87150e061c142a48367248558e662783b118d150d6a1a8c68a487490c7e451e18e321c5c23f91e0ac6f011c14b91e8ac6b398c35e91b51cbd58ce30e88648f4b01c43d256318d7a4072b17c4c100b247c2b16c6bd1c9d121e2758486ac5737448dac719053246d29c0c4c7270158a61f483f10e2a11a439e56278ac21c1ab12c4bd1c89588e3608dd4ac3b58747165621897a3722b0fc4bd0986396296ece4500ce3832953c7190e2e07d423e86430c31199e23f87190e2e07d495386190c8e199c96e961d8d82398ab0dc6c11d094a9e31e8641254e193c3618e1aa54f1b0c9538e88ac3319343278e14ac2f223c80e5615911e392ab09c6210c3e399213ec27d233d58460369324ac1f18fc863560d8d321962b05c6210972481a37ac41b0391195e2a686570de958261a59398ac0f18dc14c8212862f119c18b4fb39d5e09541248fb2ac0b368cb01c4f923d558063579156abff031cafc55fd885217548c555fb88261a6c32c55f98baa16dca9c55f78baa1962afac5e3087a0792af9c02f0c4e1222a6cc0370c5a081a966c23925994a1e035803f250d3b4ea6c824504723b4a92dc36721a2496aa09c297282557c62a48fc8a387137433d4fc98cb6470a7dbcfb71f9208ec75a548ba916427a857c42b0bae42bc9a255ef9dc612dc772517d8baa17cc8be8d74abdb106caa85411a822025420c8318abd717749f055e9a6665092adbd4bb0a25517e2e995b6968b1a745a250c78b8e431a345d45f0d421c6434555e79cb6498c69b54db8612536aaf2c43f0e75578e20483090d364fdca6d55e187521142aefc2110426002c2fe87ea837f170c0df54ff879253faa19c5cb286533b612a8cec9a6300b46984bbf880e2efa9e6c42f2799545e20d9410a96b045ca5a4d898b8e36224b1c03712c5033e0679516855b0fe40a3869307ce0ab23d2c0670f4934ce21b8d329a270ba468954438bb6510a3a5c0610e954c0e03893028efb11d43be46598b6e1962a0fc079283d57762188be8ab9f101cae755db8ba62cca5f8c42b084e10945f855d993c215cc5e955d788261c7a456c5b70b7222b2aeac4110385574e2e985d515ad2efe2088bbe95eb2bd46b48b0aaba3313c3798c96ab9f4fa40e14a63822a298aae6c5b90b6a2952ae5c5d30baa174459455c9a21a207aae3c4291a6d52b606394acab8b17942b054e58a7651aa2cec59d29c9570e03c84b2ab83005400580b6a27f44fc2f955878cde18627a4c5d528893c3640d85f2865307ec1944e9b9e92561c74d80e11e1956fe2a0853f0dc249e274ec777039d0ca61f983291d391a468a4855e84e709cc34855bd8ba6462aaddc4072315) (ReplayFast.packedGroup 6 0x17c4198865d0e1a338c6818d090cae345433286bd1a191c360cb825d0dbb43644e4465d9aee341c73681950056016ca3185851d02202c33687691bf638620d4c66d1c1a391c12481a88073000401c86431b3616642d38541270500e6000938500024a9c6ae83310bf6149c34a84d909ae132c01c8cfb1c923944722861f00b61974729866d1c1a0924b17882a823b1994b16403980021a5426584d709b20fa46ae83f706be04740948527254e191c2fd80390cca19b46e686dd1a22340c6868cf30c3e5894123884319ce1e9466f403980021a5426584d709b235741f483f706be04a42d085a70abe1c3401c885313922e140cb8d150a9a340a386c5a10b4e157c6838e6d1d02065c2a68a2880730bcc0008d5d0d2a132c26c83e907ee0d7c094852700721b7612e8197139100e62d085a70abe000495386471aba0cc467b8d111a2a340c30e86cb08ee153436e8ca912da332c01c88448d2b456c0004667882a43dc72b465d8d96494442386dc83531d8492d92728003000438681a90cba199c736465d8c6e590c68184dd233a1a5473941a98e1a06a400085fb0ea6396473684750c4e18dc40393712aae35cc73a8e130fca19e4323865d0cbe198c7398e771c2a1a1436581ef1049201e00083f107ee3914403865f0cc639dc70a839d048a5662403c0011c8a18dc0d487190e2e07d430c880711c21a6446d48078c6e000412b82451c6238548a892711aa2036c69547ad9c8a0fc41fb865f0cc639dc5af8e148ea71c34b2247478e2a1d1a386c70d0ea51e8e03588d08ea700046e485011ba91c3635e81a88d2b010435585ab0b4256da0d4c00103523a5473741a9ac8606a473d82a5236a34bc71a80e10ccf075468341a98a0258ac0d44641a47244548cc41d589a655fa0d4c3fb07e206a40ea8db9090f090c6d941a9ac3a17ec0fa81a9090e586c31e95870ccd121e31085fb26fe38ea0d4c1a91d2a38e20d4c82d21a207d43608e850c7a561c70f8df10a0635620abc6990d362f2201cc6951049000e01a848680032b2c933864d00061d4c24e85fb0e2e166438a85a703ea14f4b0980011cca19d4416883123461f3c94e8d9902ae14b46b8803909be33fc5ab9269094a0cc41a98e690a9215bc72188d9077a17f490641579cca169c2cc853d0bf60fa41fb8b6d09be010401c8d71263a055c7214001a4ce000c1bc864d0bf60004294852b1a22360401c91991b4a20b48d1929c8003499c00185fb0c9a0004877415786be0cec5ac40038ea612742fd87170006137c0ab8e5d1a0e016c386864106b253446bb86e90f46064c29583550352518c7248e81048a452470c470d8ea6055c72e8003093a137c2fd85990b4e14f44798e7c82af000c0ab8cff0492096c7088e2d248658d20abc70d0ea6000c38b880702ae19041ac835529a21ba20abc7530006127426f85fb0e2e16642d3853d02ae1a4c31e91b50f5a344467b85290486251467991bd0d8234323d6c25b11e638f20abc5a70b3214f43a98003093a137c2fd815711e6344412d8e3c82af193400181571d1251f468441578b4e166429e87530006127426f8157104e1eb468848278bf614a464a8699191d055e3a9849d09be490c2d385990a7a055c2fd88f2900f214c67d91b5049234e470686bd2486393a386c753093a000c26f85fb074e097412c885319fe33dc386864106b249c4a688ce319b614ac2758c8e8e1b33fc24e84df0b32169cb1f40039596000a32bc1950a9a201ca3140038ea6000c6e6403980d6066caa740038b4e166429e80410bf61934b0980031cca00e494e8da5263a000c32b40398bf61fc489380391b024dbc32bce51048e09647108e3d236a4b1c2bfce8902af1af474740038b4e166429e849d0b42000c0ab8657027e153c2b0857f0bf619342d3849d0b4204fc2b0871707e21c541fb839b0e1a199441382470486393c71486bd236a392a413ce0d1c2214a4b1246578006169c2cc853d0cae20466d982471b791fbe6c782471b29195e02085fb0cae1fbc6c7806726de357c96487e28fdf010498e4657a63a36620abc0032c26169c2cc853d0bf6055c32b85290a5a39a46cc8d71109a067c9bd46578006055c2d0849d0b4e157c2cc853d0082195c8cb931d1b51195e2d0849d0b4e157c2cc853d0fde32ec123854d1c45055e2d3864d0b3214f42fd929d0fe620440ab8529104d055e7348e110d960dc432b40038c9a169c2cc853d0bf6000c0ab929d0fe6204441385290a5a39a46b886cb0cae0d9c1b694bf1c8617f46cd48278a9e168424e85a70abe32ea0abc5a1093a169c2cc853d0006157c0208157263a36a42a6857f999632ec36d85290a5a30ec1a98d7082af169c2cc853d00061fbc12c81570afd1fbe2d0849d0b4e157c72991b91c8515fe6be8e3e82af168424e85a70abe166429e91b5258e209c35e8e932372398a001c64d0bf61fbc336914900064a746ca82591b264b1c1188da124da34f2001c66d297e0d9c2d3849d0b4245242b087ef0dda17ec38a87f10fe6449c1b288090afe019465e8cbf0a5248e40018156997f390c72f82592c8d32f632686bd0d8632f42948e63258e38b265ed6251b7915fe8a487ef1b2a09646cf8d930d7a4b1c6d041578a9e32fc2bf8cbd02ae16dc8be4d9f9b2646d46cf5625831e4c7a4bac3670a9225d2b0cc64d1cfd)) (q (ReplayFast.packedGroup 6 0x8e482a496992d215ac4b94d99879250f26bbc4e900264e324bbc5d30ba225da6a0c19f0ac9246e4c0891b0db625a269bc41b25fd221e443857912d1311e35e8e7291170fec445492f925e261c37989729317093411b824f1db52586829823d20d925461e39104929f04e40e8454588fa120c091854491df10c48ab48cd8852536a45fc8ef11fe1a744ae4899828e22646da48af884e115244dc419279522663618dca91170004154487f84521fda436c101037d1e5e2e985d511991416189889a89d31aac27486110c161aec44581e711ce25ec28285d3115e21b43cb87ff1b22239c4bd85d308fe11f424188bf086e076c09f95c512a234dc43f94330ad6253a282c4e90c22222c44c8961036a180c350898b0d323744282803521e522bea0d88c6911713a4473897b0c22182c35d81e70d56222c4578961265a262a445c8ad0ba6455c2f983d5086e206c44592cf117d1e562e58c468a97106c23444e98a0e45dc46385eb0d72239c4bd87151aee241c6cf843311ce25ec2ea81b30bd611fc8bb87151aee11f46cc8f4f1e9a35040ee87910f2a1dc44ac89730a960554274874e9b3f17ac35c89070866239c4bd85d508fe120c2b0813f227d366648380c7118d3656214840721e1364e18880e49b1f102491e4d7dab8e42fca344d778b6222b40da90f2921316e420395fc912716dc20495fc9087224c4218908913f16e42d9889e9a7306dc69c4d73915635c64218980909f16e44274d5f8b6e16d44ae4d598866579a6a8c3c308d934f623f85e902c65144ad54d398e2a52e2697c21b1f9d34ae30186150dc9341e1ab853e8f9311f424187c88a8b172c2a24c8f882e323a67bc44b289113c691e869910ba1ff42784cdf8e861a3a65fd03f206a09047684cbda1ce389264ac5e92ae91e1e3c381c0991f0c941e1835e96db1024a2d4b5f864a0f0c21c839a96b33b1411d8fd6959704fc37685649493400c2958f7c92db53747db49499036215c71249458ba64ff24a1c5a30bf123ce189911891df1a6434d88ee91cf145444c48e18bba158244cc8991291236e21e938a91b30f248e5489b887646ba44cc89b097a226425a860b0c0611f433b8ffa913711f444c847f1ff1226625b84c308fe236480246298b9217e213ec62904f920ee2c984588fdf12fc26484c521111d2625b84bd1df11c6e23f8483262512e62618efc89131754217913e806b00d424485cb0c06185437144898c22180c01a86a10b9625a423e89590d323ff4294901a806b12242d8884325ca19c425a86110c0611fc009847d00421a8444d80b90d323ff48038f1d1d7a00d406d80e11ea63f7c364915110763f3c42b91c5250a1c6a244c843097212d4308860b0c0611fc009847d09ba1d2428386a1113617348e986990a4e3ff4803900f1e3a406431080350d8212247ef87e50462468c8e28fce8e93210c25a84b90c22180c23f801308fa0084350889b0b9a02e434c85271ffa401c7a9900f1e3a0184310864d006a1d2225cc5150972210c3f788990b92120424188db0bbe16ba46dc5150972184430189430d424c923f7c1b5115512e623f847d0fde12e447388da897311fc6e484b911b2373246dc8db0902120c2fa85f70b5d236e3f7847f096e403246cc4b50c16180c33b480b90162fb2468c5d90852076a429d5c9016121361e295a6908f10ccaff48458b8a13b472b4843a65a25623f7c7ef08fa17d42fb8dc31b8243ca418c0fb17d9209e21584529017443472b48078db203eca5448039492395a3f7c47d20051f2e1c192b28f5b01b493747a588261a6c2db87208ea7106c6bf470d8c4e000a36ecb250ada2c7234ac67315a9195e32b8f990aa2402a32bc54f0a9a3e82323c6471ee614a47bc46478a5a14ac7ff45fb8a7e4fbc2a0453589b618d48ce43c18c72124c29a85310d1617d428b41a98d12546c350411d971619cc64c403980761222000c0010d2a3a5426587530e1a06a408e80011aba00e41aa8359254e190c02785fb22c2191c19885270cae0f040cb86dc8783338c6848d17032a48fc8f38831089a0f0232bc25d048e338c6818cf30cae19b468a47538e1a00046ae803906aa013c2fd85a107e20fdc26c92ef2c2255fc047937700d62dc49f0839b0fde07a464b8c4f029a2c32386c11d0002013c2fd85a10e1a1364b22808f26ee01ac9f08c61192e39e42a78daa8e1b06a40008d5d00720d541ac8331254e190c23e85fb0e3216ac1fe85a10b3207d438687532c86561c8d58d771a0e38643e58e808ea7340c73684d70f591c36000870d26ee135c6e6470d835200046ae803906b24a9c19885fb0a4e1c3426b8d771a0e195c740866d1c320914b1d470d8352047400092a70bf62dc46308e830cc6200a0d4c0011aba00e41aa8359254e17ec6b6870d19f606a40c98e492c86197c33184d70f5a394c96e93770a4e518a386c0011aba00e41aa92a70c8e013c2fd84d9012655fc0479377030a39140358527263e36520d4c0011aba00e41aa86430bf607d467d81a91c8a561c265928f1c1906a601c8359000235741aa8d6d19f6064c2fd805b0352394ca31865d8a4e4e120d4c03906b200046ae83551ada4a9c2fd8715035104760008d5d00720d541ac92a70bf64e14293915b09b2135c2658e950cba35b47258e4919f639140c9805b28c60474729465d8a4e) (ReplayFast.packedGroup 6 0x1e8600992e68ecb004c6bf47478026344a374c0131aa51a3600994588c97004c89d4641802644f230cc0132605121e00991ce87ef004c30c4025802600921e0c64f00b2188c128802d078249f41fb8085075a4c449c843f78c4649321e0c64f0c4609448d9405780ae061c075876500710ef639d868e80c71f9c9c7403b80861252001c003090e000438b83e907ee192c24383c100020fdc1f4835d185a1d1c6d74039805a015c04240038782018c44f8487077a209c6e18dbd0c461c5c2d087150b4e094c88d80030d1a0de473a86410076188c38b91270f3a00e471788a1040a149c19886e90c721a74737468d8c46340c6889111240e0cc441791270fd600e2001c0031b911906417922d21ba39da001c253267a446c311864d2222481c198882f105a449c8d18039253a149c32086b7000519061fe8d8680071c5c6c08d1d0dd2000c31c8d7887fb03b40cd803f19b10ef6413806303ee561c1e0889f090e1f241de83fd2486370c129861b0c8222843d0879d0ece20bc8cc922d0c923434749964125263682320c2770d4a375435e8dd087fb390c67d82550076490c72786490d7a190472586391ca10fee2f8873a8783018c44f84870782587c26484c3077a33fa1e0c487113e018c26484bd0782340c4478e6f188e490c3618e30878313241e08501077a34321e0c1f72b0e18ec26486bd1a120ef66d19289012605a48af91cc80c7227c2438de500020fec1fe83e907ee204403183bd0f521f3c34684c919de34442618cff0c7e20341e0927906b6338c6848cdb055e0cdc1408b388f9f132467d47a9899233ca346c00107ee0fa436c835d10220fc42648cef067212f44488d0325260e6c673836916a90ef644f848710222dc219dc3a926b5089e2d087150b4e53b4b134063913e121c6f282271b7a0ef4943806311ce0cec6b1457f8e2e16642d386e50d5218fc29f43bf8d5247f429f43bd9b66018c4738dbd077a361a19dc715032a0cec99a43bd8e2a063c1b4868d0f521f3c1df833b889a1cf2031c00107d20fdc6f78de9048e018c1ad880d250e37cc6c5862109863b5a031c0011bd2193c6f782470e2e018c6c592871ace48d419d406380021c5c1b4806316360cee8fd8df2844f227c24380010b5616842cc85a710860ef46f78de9048e15fc19d92871b160da40318b1b044e37cc25e8df70a02223c70086bd1bf915fe0008def1bd2091c2bf8d8b031e0da4911457f8002380c1fb83e906ba16642d392870a82359c2968c36877b121c1fb83bd250e0cec44f88e700020fa41ae8b5c877b121c44f88c71b7a0ef447388431b663b5c6c343bd8a02130c1de8e4f1c861af4b0a43bd91ce36cc6c3864f031e0da49a787a90f9e0ef44558339111e15fa463c487118e227a473c253047a3832463d6211b9236f46d992cd1b0d1d1e3a38dbc915b22b434d8699174122b6619869d1751224668a800119de33ec1f883f719e60e7411c88909157390c19c8e648f93379424396288e331c643e447478672376219dc0010e8e37bc701833b1acd1d1e8d68339067a35b2325c80d0c7e0d6c3724487913e121c3a385012c45121eb1087470c96121c5b8464b8e8e192c4558ceb09922dc2455c001049e096c677464b96e600043d688ab1b5e37846b18dc3049e192c91a47478e8e36e2455c06d264d1d1e3a38de4913f19fc6e6488787be1f6a421c0010c46187c7014827800236ba3f5c5270d511f2631886a08f2f17f43814795880e16e47a481c28e37146c29e46158622462a308c43f2a29182e1f983e506b515160ff8284890727245ae83b716d50b96009863d237909fe00982e504fd11fe007922686ff06b41bf81a488fb56c423e8ebb04823f3223ec25b04863ac2009c013118e239c4bd879508fa25a46b888ab02461f2223ec8e712f617542a2861108fe120c2f38561027e427485e881908fa22b42f9447d91ce25ec3ca847d1cd656742f945458a8a239c6af897a8a8b239c4bd8611130e004c3cb85f3103242e44a286ed0e361844473897b130e004c3cb85f3103242e44a290bd0a8a42742a889728a8b231c009cd730a8a1e546bb80128c07110c0b083c526d1004e3f585ed0f2a435c0f38d3d0026227c4bb861117e2210c45582fd2b75004e3ca88e71aee34f400987950c16180c30a87030e7e1b8c8159029125e246c19283c51cc115166fc87950c06185437285448f2b1e543f5c8e712f51e566b888ab0fd61e5444347eb9a56221c09787c88c23004c49f448188061202274d0bd2172427456593fc89030edc22941ed880e209a01ac25103d9006e06088fe802700d400d801311ce25ec463898712b210dc85d85b51a66241a00dc03509d21844305860308fe120430a8d730bd6006c3f5403591ce384469c8981006a145a708c9871c22385435789069c2b3844473897b1abe455c21a89069c23004c274952a9be30c0421a93d88fd71f44289401b89d2004c6d284f7036a1064305801b0e2a4a54aa987ea804310e40104db5878645aa6d5c4352c0136a67b0905d2101369621d8313221d25767ea9023057e3d6247fd5631ec922fe0a084888027004c6b9402187864da2009c8e70a2e008420d940d0026008405d88bf0c22180c3518f1d006a23fc057895c9b3f0e7c11d825520cd2d665ac8fc492c340e44b0824b049e08dc82f496192c2))) (q (q (ReplayFast.packedGroup 6 0x1b643b9883106c50d3e1d3841d101e23da0f5c5c5074e260c21581eb083a0d3c1a88873218e578c47847c781fa229c3e383a710e20f1443a887919f61b642038db912f921e64b286050c2e1b8c07e87c7114e21c41e28875074e101c2df84530fb61dcc0e080fb0e5221e412f88fc90f3229c07e87c710e2101c2df83a7078a21d422987db0ee607042968db890eb108ca24891290e7101c6dc84530fb61dcc2968bec90e3181430b86e510e221cc4be48718bba171c38d90c7033a358c9f047c781fa229c3e3887512fa21c421184292892230a43ac60d0c0a07dc0fa82f30cf2237a439c9652a4e245a438c5c50c0a185c372840708aa53dc3ed8d810ee622723e3c1f701fa1f1c1f095a72892244c20e88a7089a07d44be86f190f6171420384550c4a53da16fc1f903f6374c6ea83fe81fb03f44be82df114d199e48180c711750b7e16f86670852109446193cf1255199e333869912a90b7e1d3896f23c623dc1b0891705be0ea43c8892b279e34f4461813f11a10d8620e81ec81fb220c45380fd12fa0d8437888810b8a203c47b841d122e0c44aa0480f8b8a23fa378c881076e245c20e91e311ed0d86011801902f611341b086f1074e34f443c46f18b8a101c4618883085235f4a92891486c307e40fa887117da343c07d80a506c21b6486d88610fc21bc44078457083a0bcc15346f1804600640bd85c503ee0e9caca81ed122610743788b6d125521c6011801902f611340fb878d10c2395c43883a72b2a07b420e890c90e31e344308e570d261dcc3ed81f903ea203c22b82f321650d860fa83610e520e9c407c80f0852230a407c5c5080e1bc44b78d7d2bc622ca403ccbf10e652a2394c1fb03ea4a32378d5e310e91bbe2cd89428c4b1b643ed898706c107b60fd81f506ba201c1ad414b8856101c2e2814a83d710ac20381fb03ea17146dc93a31595052e6dc92bd159503f645384070c1a07ac30b870316d2260c215887112fa25bc2eb8d7901fa220c6d9898103da199c6dc87d90c4a42e439493fd0d0a1bc4377880e81fb175c4be85c510e210ac20381eb279e230ca348d030cce36e456595cf0fb204fc0a58625217a42e469581dd1aea506c48b80970de21bbc34280fc9af325f40fb81fb074e0e841ce813f1af20f8422187c71186245ca9f81da8f8f07ec0fa87c696d3229c4c181f512fa25bc4958d690de6219c5b48773246223da6c5c69b11ed34ae0fb81fb03ea0f1429c83e10f8f0d6c09487c6921b24346c583b11a55370e2db90e285eb0bd42274db9a9e6114a440c1b7110136ce20393e9299536be22181f703f605d470549138852109445c489d97da225607d90c691031c5422590fc90e722544398880912b225444e891290f70c4418588ea90f321ec43c490d91d621d41d888e890f3243448e83b710f12516209960c86db36bc1b689451f550db61b8836d20a536be837836d1f5936a60ff903e85731aac6d482b9056e3d726d0c4d90a85362e34d89309b0325f465fcd81122d25861218ecc90ef32fc43b905904763baa46fc96111bd361e46f860d0c0a07d40fb86792341360636d896490ef093411b8ede90e721dc08388729aff3efc19e901a913b03fc44e4d7983ee006401181fb02f654140bf445190ba21843dc87e112a60f6c228467b8a2a2354306860503ee004400c81f5011e19ec6bbcfb31d5e3f3411d8fbc921f183430281f703ea3f147eb823d0476405c8e18ec4866f3f147fb8337121d35ce2ab927a9ae323ac008801f112e02dc6b6c0ab1e39359e34d88b29ac7181400884cb092d357e214842b1195256e3ed87730ea2256a5b4c5d7215e4ff41798b6910cd354e2808564921f0ce4a5448958202040c44a487b921e0eb41d4887a921f21dc1d8890e9a7b18340fb861703f60e6c1d084450e051f3619b919b032a1f3269cc0db1d8934ae34d88889a47229c05588f686eb0c8c1ba4d1d8baa583268ad2891b490a2607282890be5344e3a48ef69a23453440c4d0d802a002c05c4d039a46076a67fc32527fd33ee09490c686bf0c941e2835e99e71c3c2de874e99df109c17a92ec99cf10a417e94872959338e2da95fc99b71aac8ab4977888e25da66cc6b909ed2e8620d85c9274e2e8422c4c478bda30ce86491750ec93006291816d0ac50fde37d86f707ed2e86afa891b1bd92dce2ea94ac96ab10249fb845484bf101c055825f2ba90b9e25495c485cb09a417390fb05ca0a9a59cc5e10e7210fc3994b1b8d7244da565c4070f0e07b24c3c0fb0ee62fb24c0c42b12f7100c2e295248e3300046dc888b1b5e1c641278dcc92ef178c912801303c925ce2e4941892d31ad435883f692b30e249a842a385260a8c1ff436d86da0da482d49459f5a0dac7d2493f8112021c012492f848248ea492c62100b209249c99380923702640228012920f43241f081ce91ff0c1c9fc943e91cf57e41ea8658918f2fb46008d0e9157177495b46698cd20b4c3e5822e8e131c2481887028027004c865475380261d4a44fc01327350ca600983288193004c0644891802655f2421c0132aed20be0099460904f004cab248118026523a406c01329e1057e009815e8fd7004c95847e7802654da1eec01307b91f3e0098f4485d7004c17546b380261aca3e4c01312491ea6009929e870f004c1c340cb8026032a138c01304e1) (ReplayFast.packedGroup 6 0x261e037808e930300b480a84bd12df402c447895b8a02133480e474b805a40543a584bd12191d2e3a5890d83aa402a3a5c02d202a193432180971fca49c479080431ef61364a5d9611011e3d647ea806b03de1d2c7d0467da38a3f5204bc0971eb200b480a849d8d82127204bc09701be13647614097805a405404b8ec30d8640741718982812f010c04b44cd8d7a408a04bc6c325324072016c02d1eb218d47bd84cd1d86135402184db233a402c811847700c2194c9b9867d1e423f540478031012e07bc0358fa10cae03ac98b44cd805a3d649b980db1e4100b67bd84cd001601c4034807500e63e84761900b1faa00ac0168fc3121a3f949a0949f12b612fc4c491b11f912436015824111f513366ee896f1f861334805890d1faa013c7bd89811d8600ac25f89871fca4d04a4f9361131337746fd8ff526ae220a266c04f0999261e4b78fc313023b0c6ee890d1faa09047bd81930056016425f92549303013c26d94ba92df3dec4b78fd522a23f949b984d71e4203847618043297525d697c902692df1e0413e8ec3006e064c25f823b24ed00b613e8ec3047600b403880751f4223ec80543fd81d64c3213ec069261508de13e8ec307fa402c11b900109aa1e9e4ba9014846f08dc4b78f58846f0ff4805823700be1404811923b0f4e1e7418588a084fb00b41fe900b04fa0ad24bac6c112d525be1fe87818a06402a15ac5031eb109f615a83fd201608dc4b7827d203a25d43c0901492eb08dc67290d112e91e061fe8781201525be02c879b21a248ec4b5c50120450ff61fe896b097e3b0a4b5c3fd12d612dc800496b9b4e25ba24ec50720450ff64b7865b00ce08dc4c08ec307fa40044479373203a3c84101879b21a20c0411243fd92de260476184dd093a08dc4b583fd230e3fd24c0c981130703847904981805a25bc11b9373200218bc970879b04fa467c80e82770d4925be80a84bd12dd25d601686230f360c2c8cf496f8c4608dc8f943fd87fa4cf47bd43fd8cb6019c1fe87a70fe249f44ba8fc892d708dc2b2865716dd256625a900109a6402c4b28fd5258e408c4ac8ff504a63f0c6fa963092b34b1c811864d12d600fc7bd87e30fca468c94e926d1f423d64168895892d74c5498e818503423e8498f852b1ef52596326823d048e3f0c7fa80411bea11c498e901d204e3e84294929d263e1fc40c491271ef61c341a98f21052e4c6a3d1c64d2c1648d44168f7b23461e8c94e8fa092b701c403a86569297064c0c68f7b12363e824a1c69f160924ee1e38706926300bc262928a925f13149cb417f801e002c0bf492b88260c245cb87209243071487642e988820ba2151c00105452476000932e922b06dca4c4749897e1d2210fc001043d244e2ea9158921b000486a490180024cc247ec059125d1e8e01f87a291e317a460048e9887236d238dc5c70e35239619e94d891170fa444548df800237f2468c0011c0123260008e0687b3110462c42c187b20b02175c1b719650ba617482ea91774d94591489d8892395244ac3f518291f9e22287e6907b000441e48898826471a441c00126d921ee000935e90f300048214875874e40ba438c5e707ee1cca429c51b05cd203e2db8b90900707e40fd8715087e0ffa397c0ad10050dc622483fe86c3184c30286a0857f102417f91670fb6215c91e82b306c2074c15f90250a0e199c7ad42bf83a607dc7eb82b30032007c15f80d91eb50d8615986130c1a0dc435d836120490dc646e88c28047008c35586130c1a1814350867928dd008e40790250046117c6c34023901e07dc7e883e10032008c39e844908961114397902310a621c41b583711fe23e740bc819d08b217243a2487188462474480893105fe102422a87db10ae48f449048538e8a03f449d48318c26183421f91d4901f361c309860d05ae1aec21f831c820b0c8c082401b80363d947aa82b71e8d201e4728dca8f8f1abc10d906a8e5310a49be92648de3174c6f84625880a339a29cc42b2b79114e2068cfc86c31abc4c1434f88be1d120f6c40319c507ae0cf8562829710542db948b067a53da09ac4671fad03f63e380fd114e04d44be81eb069e07dc0fd81f506c2052c0f6845307c20e7437f898288a707d4229880f11d1114e203842526b618946dc436186c2220c1d8892a86c311340fb81fb03ea07b41f08539073a1bfc42986f0869f25f43e380fd114e181400880230c2e20c20f5c97d0f8e03f445386050022008c30b883112fa04d41b088a6826b0e9c3e380fd114e181400880230c2e04d43728133218e201c2298888826b1f1c44180fd03d61bb409a85c70a3622ac6b18d070e3504d61d387c701fa229c30280110046185c0fd81f5026a1b8c1b1834f08a721d46d9896a83d721c43e380fd114e181400880230c2e20c445380fd0f8e21c4229842303d61774394851b0ac6214c38a834f1bba43f2429c4250856357c0ba89328e531f1c45386050022008c30b81fb03ea04d4371834f06c5114e1d3840708a636e43ed86d90ee62fb407d90c7100e1ca44298d6b110521c607e88a710e221d6214842b084a23244c48daf126121ce36c889490e30e9c203895b08a5214e4a5885311e107ae4be87c701fa229c30280110046185c0f588318dca04cc863880683d70e9c20381fb03ea07ac37f834f1102244c2298db90fb6)) (q (ReplayFast.packedGroup 6 0x1e0149001098a001c7ea8029200200d40158f7b005e2e8c7e1402f80b218bc11d8062805700d40158ff5000e3f549b88fc31a8e00bc979901c805f08dc7f2823b005240043178059005e37746f090270a52385c4988e330fca1fb40c2818d04ee0a0486887571f423c8410280ed008a0cc40998139063207140e382b305ae0b3429e822107fe14741b39398806b00ac7fa80071faa01640149001006a407431381871fca025c08693710c0a18cc7e19027047614a470b89311c661f940c6828121a23e84790891b0071061e0158ff5000e3f5402c80292002090411b80631f864dc47bd410da04600d480e86850052400431380071faa19540158ff500b200bc0f784751bb6377c04b93711f8608ec08690270a52385c4988e330fca1fb40c690d1104a1d5c112927d0d9a081415e83df0f8a0dd2086c02b1fea025c08686090cf104361ab8d48812f001c7ea8029200200d480e86271ef64e3c3f291a300b2018c11d8fc328263c8406d810d1eb100d60158ff5000e3f540149001006a08ec1208fc31fca4dc4152960705323dec790833106aa14ac0c990270a86384c3f4877b021602ac4ed83c9063d00d6811802b1fea001c7ea80590052400401a8fc326e23dec03192a10c561d8481390d106aa23f4b038fe4806b001c7ea90230caa00ac7fa8059005240040178ddd1bc208dc3178fe500c63dec01a8f2101b63d6428182cb201623ec7d0819d012e09dc99b919e812f01c418c831f05660b54230822507fe1eac38987f52be100d614f8045063e0c648f4843b286e02ea015c0071faa00a4800802f005600d43d587671bf500ae0158fc30052400425a84bb20161984a3f4035806a402c0038fd5048a016404b85010071025e3c08035800e3f540149001005e00d43fb87691bf500d6003867c8057001c7ea824500b200a4800802f0c5e00ac01a87630ec2449c3ce91a3114208149b58333066a025c086c503238a402a04bd0270c6609dc01490011c5e324c8d190d1000e3f5431781ef08ea376c6ef8f590072444c80e82790d2e1404805865b1c563f2441282bb0a321f5436740399faa408c4ae9362806b001c7ea8029200200ac0178dfa805700a42629000800f00a480080071ef6355476180391f86025c7f291511eb201540158ff526ce00d2015c0391f8600ac6aa8ec3000e3dec92c822925f23e843f4902701d61dec086409780723f0c6aa8ec3005240040038f7b01be09347ac8503201612ec4608974807335547618ddd00723f9407080df1e423d640238073120100e66aa8ec322a2504c04b402b9aaa3b0c0038f7b0322061c7fa92591f41001e01586630052400412b8ec30cfe1344805865700b64964a4b8ff5007224bc003902684af00ac2a484dd258a4a1c32b402b8056095c76184dd0f59095e014900124b23e8411487e910124be481384c5031a14a42c142298052400497c8e17204d00ae33f802b09a2402a01ccddd1bc2094412b8fc31fca012c9a0949f059e0d2c875402b80563b0c02d84b51fea00a480084a10fe21fdc89387691c2e34c481383591f8500ae26e803f239900a60148ec307124054015921b1fa900ae0158389202a00a476184db0072402c10c80670cb64a1c7d0865704fa14d44ae80930342129c7fa87f706d208a21c4c0291d8613641e0403980523b0c26a84cf07824052014c02b0052405431a804d09ae125a014c02b078212d401c8fd50e96402c326853b204e00a47e1825519da20ac0cb818d105a3fd47d091a300ee0e24a389162805300ac1e080391faa1d2c805864d096a190c0148d9b270a01dc7fa85272c4a3e8201cc05904920f0425a802b0996402c29d91f1204d00a60148fe50e9607dc01586431b363fd44c1900b0c9a0f0425a80391f421974b1240398056246c016c0df1eb100a6015804d1bba00a412e82551fea21ec7e140298052463c81140298e96402c32681f7078212d4015804d1bba00a47fa887b1f861a0c790802d1f42063494e91b1007100b60fb802b009a03b47048389045a032c0164683878212d4015853b204e20ac676882d1296468c9368f58805300ac0cb8ced1f86190c93886831e42407401496328e97132c1e046a784b6463c7f243c18782132425e896f1d850f061e08b708c3f139429943c180560f047fa861f1f86095411e8ec30f5a3f5230fc6431b350f0612e82471d863f5402191cc812f3c84016c0db1eb100ae04b8fe5005a40547bd8ddd0e963b0c264802b20160f047fa86a710ca3f0c0279379123a409c7ea861f049220d2432c02d202a025c7f2802b20161a9c3a58ec309923dec311825510ca20d47ea4865805a40543a58ec304aa00ac80583c11fea3dec0c984c9224a069426589c28d4f193c3248fd5204601ec8c743c18056402c01690150e963b0c26480971fca3dec12e86a71f860f0498c87cd1faa19241b3902305a644ba353c02b0d4e402a015cf7b0e963b0c01690150992016c0158ff504ba4724a9e402b805a40543268f7b0e963b0c0c984c90056025c7f28ddd13023f0c0279379204e187c2968865264209247d08fd500ee21ea4c0c19319d91d2e3a58fc31312402c01690150c9a260431180971fca3dec5658ff5160a1fd44198675047a3f5496390230d7a585a582c02d202a1934021929d1f4213649a14acb84a64c624c4c043099e) (q (ReplayFast.packedGroup 6 0x8f476e41f5827e340a0f7c4030e5107167699063209208ec77a4187a02e08f47eb414b9b3e0e7c81b8249209d043620485b701fb1a6c86240b7886a16dcb0040978baa339a03dc41d2061007e09f9506802325f4008807b012e004400f807b01fa1d12031d1770047141c6a64011803e004403d80b70cf601ec008801f0c0a184c3508063014a10840da82f300461cf42048715110243f421184550fb61f7442b8771247a199c07140b7884206d43a08715069e43f2011c011084206d400f807b0e7a433c8ed401f802201ec00f802301fa025e44b932d126d008e347890f11aa243c0fa8fc51bca378c0fb8fd705e61834302861703f6229c15f802321fa492444f829d1e46245c80f8203066e052c3cd83a7084a434422b82230fba193c32a86c6803f00440da842100461cd2008c0111b16181430986a3203d004600888f6803316f4a7b40118c0a184c351869b00223c7405789548023181403d80970c2e07e400f831b219e0064008873d0e2a209c37281fb0c1a06d4138869b0c261a8c0fa81c51eee35fc48b409780f60c6c05b80fd012d02de04b82f3114e478c47a89090451025e30286130d4623ac34d8d7080f701ec23284190022007c20d80b70c0a184c3518d231b163cfa03dc1ef0442184c306821510061aec03d88e311a61abc16f407b842a07bc11090fd0426200c04b86130c1a1aec0fb810d00f60d84112869912be1abc481410d88ce043204bc8b7119622c404b8467030d088610981b71185085610986130c0a0c4c3518215036e359c6e742158c0a184c18986a3042607bc0fb90fd042a0884112869b0453079c459422591be386c11c8e4a8443079c45842158c0a184c18986a308ce061c745869b119d084e302861304260c4c35181ef042a43f46c58dce842b181430983130d46362c6e8421383a607bc309860d0c0a185c3e88213018e34fc6a190fc8427184c30286a112061a646e88dcf21f9084628a800283df185c3028613087a183421d87d1087e10e4418845f03de08440fb88b911621f1c45b4211920a031c3578f6a83df07dc49988cb1216238c063821b1eb9061e306860503ee389c464823d0cf23a0a086c1f7002206dc87e85a11c4e23240f2823b1d2d025e309860d03ee07d439186bb0d5e01ec87e8e4d1c3a08e46ff407b91a2393c11c8e1e80c707e40fa8421055d01562db8b5480733d6c69c8f22806b14cc248888c805f32e467e8ac4805b4a24348402b84120322014c395071e0ffa003c0292002001c80a84c3005e3b0c01580292002001c80a8621005a1d843b391a31066586401a402d805e3b0c015802d000e405401490010072140c25484ab1eb2015489593811ef606140c692571f4100e60149001005e3b0c01580070072405202cc83b03c900be015802d000e4054014900109a61e8c805402b8056407401780631d8500be0178fd5000e40546ee8de104b6097412a8fe51fea01647e14063805a001c80a802900c63f0c12789591fc9018e015901d005e3f5400390151bba37846fa82a50c7a0104ac98fe51e42085c66e829304b23fd441e87cb01ba4d441708f58805f001c80a8249047a090c7618fc31bea3f92015c007202a00ac7f2825b0486093c12c8ec31faa3f0c7fa802f1e42037435f8f592312408a017c471204e01b40168ddd1bc20a841199023005e134c805402f800e40543248029200230240c2819f0a524c7c7d0402b805a00a4003901500563f54124802e805700b40148007202a00ac7e18255005f2564761402b800e4054015918f099900ae0039015005240046ee8de1002a002c039806d00f63d64761900b04ba3fd49ae802f052e0a2c790866900561c32017d35d042208541a285fd0bfe454c11782750f9500b60178ec3005a37846ee8007202a096c7f2825d1fea09247ea82551f86016480e86bd2056408c35382d327da002c18b837d07064d749ac40598c7a0a647078213001a002c1a683452556454c30382750f9608b2016c007202a0164805895b00c63c840178ec300b2402c016829f0d49018e0178ec300b2402c06d82b480b300a4800802f1d86001c1bc901480730de480540358cea00d4805402d8a0600b47f24035800e4054324896a805f2dc40178fd5000e405401c8fc304a63fd43d68f7b006a402c326802920021f8c3f291a3253a461c7d04039805e58447ea4035807200bc7ea8da30a9219bc5c1806d03ee00a48008007202a188435b8231251234847ac8367019e00d47bd87e30fda1d5c02c80411f86466c7fa91251f4201743be405980da07dc9aa802502d20caca134035807e4a1c01280f10ac500be0178fc3121a00a4800802f1f86001c80a803504863f946fa901d00b23c8438687e5234601041238ff526863e84327929c80b3001c80a803504863f94014900119c225948054035805e3f0c01a901d1bea3f9402c900b00c648cc7ac4063806a40740039015005e3f0c6fa849d1fc901660178fc3006a40746fa80399fca001c3d34035805e3f0c0208007202a00a480086c31fca0754805808f006a449c3868f21052e1dda01ac0670fe24a8a017c02f2016001c80a823d006a20b486882190a02140c7ac805f007100d6003901500524c24800402f805240040039015047a00bc3fa88332c1500be003901500ce4a8a015d2472045001e0038d551d85) (ReplayFast.packedGroup 6 0x30322a9d421045a01dc96844f58e7225ca1acc5c9274e116402283588257107c9d385c922fe04ac1ac93fb11763eea1acc44306b2026491244ef9fc2505404c827c84073f84872941502421654059827d04060fac07c815e89db10ac17f90b11d19134617f842723150de620a83790a72133635f8b1289071ce4898447ba0d23ed2199c33326890ff622286ff06e9046e4bf895707fa046a23cc6b105c10d7e36c835e88e3109c241411b88e2046c4bc44758e8a1a3a1bac5eb0c0907a62f4822903d1046e08d88a8831f12c4ae2411b92fe0dd423a84cd08f222142e5857d0ae626144a3893d12e2063c28d85e7118a493c8bb811b2272154a23cc4cd0b9616dc38781b508f611e488e92d3110a15f42b98985128e25c438a851b0236179c2d788c5013a06cc2ea82230e9e12b43c893e1232205dc49644cd8c9a22120c7c5b70e1e11ec23c81b30baa10a43e984d10fb2063c266449b8d3624aa23ac47512ae259c8a08deb2872029449e85b709ea1a7c47c447586ea255c29384ed0c9611d424d8985123233dc2078d1d1189126e29381210c8e4e146cc893c88eb149c325857712ae16dc387847508f611e4354841f282a18cc05284ef093636fc2c887d28937012424d44ef8b6e11d423c84ee89db13b44ab45918baa2312287c5d12bf50dd61ba89710ae615ac2878641095624e2287c5b712e2164432591412872029428788f88c9725c42b589668b2315cc44244ab881210ac2e984778b6e18521bac64b0ba616dc387847b08f20dd40e69141287248741f08401014a1b64a24871f10aa1f4c0d9859086eb192c4b38577095636740b1944928a2108c3198477095216dc4888935123e1b6c1d4837488ef174c23d847708f21594376872710ce3714679464f81320694356803d004918cea2581630242505453181a501320b5c4a344ab830a174c2db870f0c9e04845319415014a12ac1e481a7035a04fc0b3803d004a02cc319843709a118ce23a8633128622d2255d0e50b26165446285d30e4616dc387847b08f206cc21b874f10ce1e4439386ed0ac604fc255464f8cba174c2db870f08f611e43e9864e8cbb06cc462464f90aa389448c464b910a15f4325864d8af2259a325c72308e237e44a39441118a17a4a2882bf125a1cfc49e83cd07623fda08dc5e90a36046c09683f1227208a401284ad07bd0fc62f4851b0b9606d40f190c9120e08a41f8929a83f309940fc462f8db2323a284c6ff1c8214242b446079fc208da302c7450e650466291816d02324b2a27ac47508f213d4aa5450f88ea11e4287459188ea11e445a850f117913be3fc84ee89b710f412b41e1888e032c0f044d584464a0a15fc41b087a0afa267cded0a0e11ca238c4cf08e214542b68946899f136c4b844718b2224f42388967130a1ce42e3941888e3136c4b8862f08e2259c28a8deb0c0a251a238c8a909aa1c8c26781b10e2211ec23c897f0b8a10543d8885f08e11356303862f09b657d49e7813f12e224b42eb84d50eb221a46b4460789b6145430389468c8712c40464629818e055226dc62f0bba190c3148739130a190c15e88c50c864ea4052895709b625fa321c95711520ff44bf4641929a37ac43e44cf899e2312319c8bd1b3a21f2317c591127918ae8bb85112b15189e42b877317da21cc86d46218bba48da30cc5511ae9185e00185ae8c27112c12b45918b22255a306c4970e35136e2e0871108ea11ec23c81b30bb6136a303c9710c0b15d444242cb884242b40598459016a0b2a29dc72306ce14ea2ffc4950926002cadc45a18226057a2c8c4ed12fd160e188815085bf172421090ad05be1162276c4090b8213b22a9c229091a515a29dc7070de6001a276c47508f21a64276923c8a6b0c941e28e708a1f207c34f84f590ba1ff427a43fd88ea11e41fe44db8a1e13ba26ac47b08ee1bcc2a944d1836611ec23c85910f32076a267c5db13091336204946889571b4c0ed84291281127618884918b821a645aa448385fa0542238d23d12ad118634c8e5687fb1a6442243f78e7217e21efc5e927c10f7620b91be87830a4443c412fa60a04bc20f951305220d6a1cfd0871e0e091483343959042120a1c4c0ad295a031c1808ed8870f0d341c1d12308a50df62e095ac86f3105432c437588124b6c871436986d20eb41d88c2686d327ec1d48a0c86c330f466086db19a10d662f1828103c90d5e2f985d30baa2cca1a7c2fd23150d362da95ac8697101429c4133804a04cc09c80b32aa10d1621081ce867b16f41d583378646500219ac3eb21fd0cce3ef87ff062f174c2db85f280cf019c43f91c485d70cf48e082048023004462342e1802221c216fc01112350b5e008893e85ab00444b442cf80220fda165c01112ed0afe0088c32857b00445d040138022004a15dc0110ea50ad600891e0854b004444842a18022210a149c01110210a06008880c82bf00440af427d80221faa13cc0110fcd09c600883dc84b700443e7425980221aca12bc0110f91093e00882ea849b00443d4423780220e1a065c011019508ce00887a0846300443b2422f802238da114c0110d190896008864a84470044320422180221ba210ac0110c3100960088024842707240e583e10407164c0f241fb8a5a00dc1fe41f9886a21aa008c0111b0d07dea1d81f720ca08ec78141f784aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c2f586b9083610ec1e490e5024250545978597014a0fcc1928a9701c519f620c83130cfa079c2db8ab72216206c2f985d516491a0e18988d88cfb0c4c134843b012e34dc896873b0ceb1ae444e8da48ca316dc2f9881b10ae192e3d28bcd1c4a2e92324d263289d164612e8ee089df25b42c88862852b0a2c14a83fe894b164c9fd40b7816e02bc0568a66816f2f140558aa2809f025c05b804f164a192c664404f812e061421e84ef0e763f9c2f694e904ae145c864917503ca1c1c01384b50112141c28180071d8a40948068651094a016c3f887f7224e1da40429411063250848b18b590532013c80f9003149257ca2c8c6370e5913be04b91770182525441b85ef087a145c12b8507004e022409e884921424f0435084ef0b220614233927f1f8e44cc759847d274116462c8932d16ee1cb4431459194ee2a8c52b8a8b0d3234ba277d495278210f42f790a1249e05648bb8715036e37ac20d812b023e44a4172933b0dea3f7c1ff963708ce50f46bd43d58242069a172c6990d362f12095c11f016a1bd205bc70f18fe2fcc63685b705ca50a4996867516062ee454a8715089606dc2f784212282435c86481e518ea311406084ef085a0ba461186ab081e389419188492c1a2184079858f28f21f5204bcccb145202dc1ea8097081204ac18886490d1a1152095c3110b2204ac317c62f0cf91646204859110c21f8422b83b71875190638b916c87ab02dc341864107aa0c4465484910d0b10ac2148b2887ab1a141888ab707aa10a40a88ca88d0b112413481b50e2a10841ff86b9252a1b5434282f31636443caa995188d0b1a14346c42916491a162488ca88d07079c32042cb8b920b2a08dc11b118d002608d80088cfb2a8c95a8a668c8302dc22680970afa1a9418d83110c820c442e08699256a2d542138b9a8c834c8c5e2457d8c8215f433186678852109c571457d8afa198e204831108aa19263ed88570b2348f4654457d884e109453b8beb093710841ac40b7945202dc3264389a2f61e243fe80ad0b8a0f5c6058b250b160e221ebc69909e50f569968b1087771abc174c6990602216436283d707aa4332151c2f704ca222205bc0b71902025c1518b250a2a025c27a93a9014a4f0c20d8ccd008a32a464b8081077637e48ee8c3b081e48f442a885d217a42e43b894832836039c62d86ab05e60ba21ddcc970af632ea151c4f505074ea40528283199a5384605428396522c4457185c12a3d08169c391852415043606380e30eda1dbc85e87fb279252b205bc097057a320204bccc9012e28a2054c5771445025e6658663012e0c1c2db95e3093604343d2869b07b60eec1db885d0f721d6c4a982830d9202a431182050c9215f442540978cc6332c05b8591012e0a8c333867d06220ccc666467d92522f12333cd4f08120c4491e833310c21f8422b83bb17110a8e33382a306220ccc65642a3978a15e4210844b054519ee2db83110d320ccc5aa8427181d199e2db83110d32199c5aa46638b2232021bcc4e525bd02de04b85911996018c0f385b70cc619d405b8c0f0ba60de205bd3010fbe1ffc05b4675990636ac5f94667884e302a331ca951576198c330c4090b6e1982331c1e714ed198617e853886970c1c1a54591999216440f380968b23332c04b85910bde193432ec2bf2af5193655b8641a65a32a2317d1e317a518169ef87088b23332c66685b71b56302a27bc40f2c190a8e0088c9e816f16dc2f985d3265a32b204bccc9016e025c6a78ccb0b6e572c59282a3062f10a42048614854702dc640409799962c9415193950812025c60542e5908e2fca151ca0913d60986204809684331e5448480dd2ab502de66480b7164a175410c82a306264414665826114321a6447380c119b109861308ccb0b6e06d438a88bf05ca316a151c4f7199509862ea826108320c4c66585b70be6206c8858ab684332c942ea80b7043228ac51685b72bf634cc4ee4219816e2c9421d8591036a086413483130c0a0a8c68883168c0b18146674219816e2c942c8841b036a175431785b7054610dc32082f32bf657e48be85f322ae086459f80c10dda2064355846700fe42f476294831ed201ac5d6806d2201190620d843b2a1d18be2ea8bd5170e18bc3b8881d1b2232aa317d1731955164645182618baa098427bc5d507b357ec5e942619572511c5ea40b7816e332c2db8b250baa193413081b50836211c32e85f31032206c5fd90bd10ae1a64b069191234e103c5f586d917c642d41e18325293a40c2196c75f16e5098632685d50b6e211c53b84150be6206440d90bd0ee6215c8c881c11cb6436c5f580fb0c5e2f8a05bd5cb016e0cb42c8864d062e206485e90b927b61b4c1308d7517f604fc376960d0042103c5f140b7964e2b8c05b8b28865b190466742e58baa57ec20d8bd304d20f6406088e70d3232a2151c5d50b6e10ec20d8a2d2bf617cc5eb8819103a09a418990bd0ee2464462e8b89061e01fc07280e70182029427b90fb054e0b9419682a28cbb175442395fb1735193642389ea8c97211c6054641908e303a319c0c7086601fc17d8d448c0b09a4593914d10320d346554261a7b6520c5f54219886e16dc2e98b3f00fe45f42f991570dda206440e90bd0f5e1b4ca41813f175a4d2c1d08ba50432103c1dc82610d7a57da2c8cb2729c2) (ReplayFast.packedGroup 6 0x1c403580388e6b0c4444943cd876e17c41b4c3cd06d2329a1dbc5f1076d1ca6283884886e31c5413483708ccf01c48a145098baa54e2245cb4b15a2211c5c0425b8ac2145c291866683eb179c284405583ea179c21080550b9622943948e6b02464874372848b03a202cc2be923727c247fc256825a8e5307d402a85f11bf20ede3a28377a3260ddc1b4c3b706d2312238bc9ef0af2300a342c6851639015602a85f103ea353c67b8ca303d20462384c5f1290107a62f8933882332c1c2ea85f3103242f45b98bf480ab07d42f88745232654ec39a80552ac21ca41308d4f0e2d01560fa85f10e8a464ca9d8735076e112c05f8d290dee24a416a872906221c5c21380550d26046410581e90e111cd6a9d81f50be21d148c987532ac2175465185f31a9e208c3f087348ea754ec0fa85f10e8a464c494831107a20c7483843b786d20eda3a7c17702de00921bbd19306ed1d2e3a29028876f280c1db8c1c8e6b115c17e8bef182e2db44f7472998c60ec451a471797de0ec44f746cfa3121b3a386cc2719121b6c63c41e9816602d411b81e88e1310848e846e58dca39aa12dc4210242298c12d46e98b2a4d2231ec13f0c791b969f7921c8dab146cae246cf864a0e92366d49f1aba137a2c8c591073d1b2600094de8d8f10d4aee46b381661aca285c2370a46142cae246c38b2a148c4a746bf8be2145a35bd169007e137a359c0b50451028e2cb80a28d471674ae2467b816615f2303c34d16290d3e201834e8677100c19d457d82ce19ea1c4c5e50ba617c4589955b0be6206435580c11b2e16944cf437daab212a42dd425b83a2088e059838883eb096c111837d0afa07d46fc85ce83eb10842e785cb23ba229422c81330852175451b8c410bca12c420183b703ea4f822e7c6b3146d15f61118421039a0e4c30385cf0af9181e2d986a28afb096c1be82230baa10a462084e9880618521becc8b0447096c1be86bf044637e46518fe109d1088e210857d0b6216cc2da834508b202cc650851b0c0e088a2bec4210d6e12042f281d31b2e15f235fc37d04b61afc6fc953a8d7f1084a9d86b78a36172c8ee88a508b204cc303c4b10bca5714910855e86fb181c21081cd19460df231ec6ab255d0df612d837d072613a60e9857d0bca17546cb84e90b2a148c258863c8b7717940e995c50b4a510c2bec81906ad0df621081cd18f60df42dd86d3018204fc21b95590952571466d859c890310842ca8523068a116405a813887e301bca99437d8f2242f442b8819069a31c46358e251841096e12d8b3304b615f41be8df92ac10df6583842b162a0df44db848115dd096e12d83f08d6715e466243f18d6615f41f8817328a20f342f8873f1fee27ec1d88c1c87e31acca28857d0be20cc41e683f106620f3439f8ff7076e0ea450243f186621cfc3548ff720520edc1f846b38d66096e21091dd114a08dc12d46b38afa54ea356c5b30b6a2c3a351c5b5194915f62be8b0716662c542da95ad10461f845989345061a2b5234bc9490be50dce10d83728d1b4fb4a1586108d0b1b6c577467b82ba009233ac15d0226069a333c2d709bd198e24383fe8ca3009416b94308c7b009405983448c0f0e4c2e7d0e514c650542ca80b3004a059c0c7459f854e0aac31893b687e31b6c512425b914a0fc20b9c1191fc2096c11b81730452121c1bc45898232181a2bec39302bd133e03a802482bf51241f5944b02c603340af85a1284d0cb62ea832c888f55ec6644161864a0f1448a944d02c2110c97d8d1a871302d40124287880a16d4057869d071236442c584f310021f843dd82868713101440d882322421f84143c28707b6536a143c0af0d3a0a1a1bec58906990b963758f70809f013c1878b8484fb09a433a41e1872e1b54a8c40cba2f6448c1be4059888e09a4210839300b20784065827d0b3e432202cc159022601620e1c40d0385013e0278cca8507173c42440b780d6060a04bc0430359013e14181bd009e02f435281bd016e0b9478e404f8afa013c21d8283037a025c20c826906261a0c88289510712199c2678d0d05da02648e982252b5d133e1898269083223cc153863d1b3635742a14389a7662d32027c283009e0e24654404f809e15f46f680c1099e333465483bb18150a0e55b804f0afa0a0c04b8deb285e19f49e18113023e106c9d4942f0b9237ac0da843b0bbe14540018651017609bc04e83ff0b5e1b5c292465186261942141c04f0afa198c33d8ab7009e0a0c2be467b857a2ada331c4f5156d193639e8de48afb32042be81e70d1a198a317c5c9072610841108459002a16822bec64d009e32042be862e8c9b193433d46678d5219f47f1464d809e025ca1791410d5219f418e8fe2809f1934226804e8c9b332402784090b6e199c32695cb0d0a462a326cd4f0c99199e0f3864d9992320432686670d451936326867b86361a941728fde8c9b320432685b7081219ec34b464d812e1934353c44b04ae0e4e21083928d4716dc20495fd093a2c4234bc53919591a4618c912c87b31a6437840f9816616540af827d01f1013e02783d9190119f661d86db19750f661ec8cc88ca337ac2f5c6a91fc50f6633e85eb03ce0f642ea8ad923c6291a325d40f0b5d17ae33e81e7012e37ac21d8b250baa17ac39d94230ca117ae6f585b70be6206c40e88570ee2)) (q (ReplayFast.packedGroup 6 0x8c424794208463120428385e50be208c4247ce410e7508c61188005083217c43cc83fb079e001422e848109fa141c35f85e5046217c43a9848f03ca214c3198716891f184420c8a270e86162410485592342123c09885688ea712043ca85890f9d12062f8873b0462001420c843f08d21afc3e388db0ec642d437f921f0a36120409b86a90f421d4a3b1c765079e04fca718e9b0c8637e431987632ac108c62f8800508be119c35f85e504621ea4283873b0c22390468084ef00d21374aa785a68f531ea41fd47d5a90a4abc9b4918f23ea4e22336c5e50aca158435183910cda16a48eb47a984621afc2f2800508be119c3d494851c82463c0bb87668f53179427784dd0b4e553c03587670ec908c63ca85e5000a117c8ba87c708321ea411887ce8fa3263c4e2932d13951f3e5c88a5b0f934cb45bd47c791b61e523ddc4a90b2a248c8ef921e8c67161c2da85b329fa1ab43198a168f6328dc6d589ee8b9f563c2e7832d148a2c3c9968b1e8f5f05a43b3442f885e14223d6cbef065a2bea38bd561065a1c5a3d5d32d198518f65c98dab169d0586ae985f3103242f485c8161065a2d4c8be86d328361bb431e47a9939215e45bf47a78bce39023d1d38529c91e869c2848f25d247623cec0410792350410b86818c021a023ccd5e508d11e4e3c98d9d01251e564078781969e0cb456a477d8a361de43b4808c8ef3010c01f853e8ed301ac03793e08ecf179472086ff1aa51d96254856505ce477c2ce4763865a12245f747619eae3f8c06f8ec08eb30efc2a04643a452343432145598bd206dc38a88490b9a15623a9cab12ac2191c19685ce8e8717940f2816d046d086610c915716a51c261f6846e8d8f0ffc08c8d7b0ac5190ea9681788b774afcac693e68b4f31dc2d3824729ad169e7de82391f9916461238fd6873f0e7c2c88ef50492418a2b4d2810a850656189826908324f94479418183023a7c0ca8eb48acf236c002448f8092123c1b345218bfa4bda245c5a902310df62888d1486f3203c0b0832d2b6614221bbd58f02c20cb45298b5116a6032c5a44367a7720aaa0f4c07f03d10866196821915ad0ae62db85b5143d086621a82b922ad07a6764898b12c23b1a0b7c4fb0b5d058656b8dab158d019e0358f688063328c03380310915054e28d84808233169ca9a83fe821f09ac1bc40e990c6484c6908001051600a42b4408585ce190cae24067891615e44df405582de121c01440318af236ac4e640058eae001428d803100aa563c04280e90d7e17542f9806705ce206409f90bd09122dcc087913117d102162f4803100aa1d5c002958f0a36079ca2886bf0952157c37688dd02a6322a002c005010a17c402a81e71a161d5c6f182dd226200c45588357103242f4583810f027e0df464540858eae1afc02a8ab1006200142f8953b010a0462087c6d306cd042e355954c81d32904584932d1601018e28d855f00f248da018c5f100aa058403181e71a1600143a28de305ba17c43a286bf096a563c28d8527066215246a784a905ce403403087f10ef200c40c281291efa042c20382190b76194c2c140318ea648a40bc9143003a03a47be80b91e4600c40878407043202b42dd40638be2015403181610a361d14ac786bf096a12a4173921f00ce403409f8753046a3f5c32d875880c717c4031874328f505862f880550a42342c38481610b720864203800503d21d0c6f182dd0ca60ddc2b390f08d0b17c46a746538856109457f437786220ddc1998b1e8b7714e458c452183ce148229cc3110a711486031945117e2058420390f102c2101c2dc85210acf1f6c1888773213e215c20385b90a7214b46e18cd68a430c4429c8cc480c717c40314389884a109c5f7416180aa05842b38819217a14845588ac30712292a290c5f11a9e29ec5b98a4a82c317c40f383110a42514a042c4a902c6325404285a702c1159e02a8ab100aa159c2f985d51495159e02a85f30ba62b0c290c055154e24a453d84270a17127456044a185fa22ba24fc6ff07410ede3428b30873316dc2dc8a9a86ef2acc5908369862224221b3c48918990d96281856882a7174c2f986c71a5900162a480050a4e146c3ab8153030a1afc25a84a905ce05a4806880500c1096e24684de847f010c94c41538a3617c41bb83690d7e019e254900d096a0d9c90f82e7071a0e647fb8fd70cb6019c92982b3047e4b0a030c4a1238a127c0308fd70ca63d6c8a39024829f06e4a854065808601340d24005876e061402a854915621afc25a84a90eae053c1b3816923260b9c291900d1f46019400284a10b761fcc1b281531efa04ec02280891e463b14acf80db2ab5001600280650acd053e3ab86bf076e015412d82e70a460f2c0a7408585ce14842d485a70b2a12a42b284b503a61d7ca7391090e0a167432f850b019a0224042475f817e112ca91425b956204fc0b183cb1fee0ebc12d9131091231941c48c4884b751ec08c414f8356069c044813a810b3a9c01381850bca152412d9385009a052c3af876109421fcc3fb83650ed2053c04280eb1d451d867c5904b00ae3c023afcfb11f524e847564759845a0c747eb8fe7159a12240ec80c700cd1d5e2f887448b9f30145fc932d14e90f36893879d1c26239480193851f890ede02a83cd28a20edc55885cf2a760e24ab047539a1a) (ReplayFast.packedGroup 6 0x18f2074c085000a00c40ae87b7083206d4074814b81823794762901706f2092412e8fd71fee508416d87ca81d3545ca288589079d0216002803102ba1edc2f285f1133e16942cb80850cfe12a426e84d72b8a157c11a92810cbe14f433c86010c6e1c146a5838d038a15a2042c0310be2267c27285a5010a03a428b8089021f15f417340e9810a001401885f1133e16940ae85e50832024c64384a92b8a157c46d87bf08720e342364085800a00c42f8899f0b5616b42d2815d0f6e10642b384f902c200e414b828d0bca052ca4287cb072e03a2030c63906c500c6283803080a70f1c1e4845b033e0212018c053000a057401894eb220d014e002841902ba00c4030805308720f1c235405380a60184018815d000a4904884810f0a02350404a410f80a6490488491f5006217c42808517243e137c28d916100923a6a030c03102ba001420c8061012a45541e7810f25e646948d4410f80c2043c81d8501006205740028095079e06a4020820b263a05dca668564835300c40ae800508321c24153410f80620574002810f035200c40ae800500c2025419486ab290a0f3c0e8820b078205dc211843d2b1e11f410c41d1806205740028061290a14042f294eb2482442495b8ab10c7a07a43d841a980623a6a0bbc43f08f1046621c864080c3014c8fa91a9000a00c40ae8061021f10648aa40618062014c0d4888b248200140ae954506524424a4280610126538c254856480c3551427d954708fa15a2029c03102ba53ac0024031800a00c46ce805323ea46a4030810f052e34348c78176821f043c002805323ea46a40188d9d02ba10649d28f230d7e3d6ca4280db09520b843ce8ec4821f001402981d080c3001402991f5235249040188d9d02ba106409581cd274a1b8ca4294ff042e05da029c5e5000a00c4030815d08321c5421f91930e661ac437b82cf00a6043ca9794231bc61c2a087d41702ba464c002843f0832043c106820b0afa378c04286be821f505c0ae9193000a10fc20c82af0c7611b4a118de30d7e081c042c11905cd014e20c81b5025607341ff9423021e15f408c93990d520b9c37a867f092a0a5c14f86448063014c8fa91a9006209b414b8d0d1812463c6bb808484db001402991f5235209b421e843908b65214170c15d1fee1afc80b8fd70952091c0b0426d800a014c8fa815d083209b42368de31eb63c8c441821701b60104762426d800a014c0e8c061083206a41574085901e18f2018c00500a647d48d485e500c253bc0188439290a06a4042829702ed021600285e529de10640e482af0096021410b4031800a1794a7781b500a647d48d4806102ba1064018829702ee52146909243005219b20bbc15d1f8a1afc0c384a902c100c62f294ef036a47d48d4841903520abc00083ff02ee00c4a428d2107220e3c3ea41779b361bd2018c1b500020ffca0b924123ea179401883250d9200ac88481d1096216542af4031842e2294020839f0061014e2f2800502ba106421f91930e661a3435882cf00a647941058177000a3434604815d11b6190c35f8b5910a615a20bbc15d0d621794002843f0e660b3c20c919323ca082c30d83310065014e0ae8005087e464c346871500c2106413b8549036a0ffc0bb80b5016609b44178053096211b40da8135068e0d246fc900d0d7e40a432d8f7d094e12d41e687f084db00140ae9193087e10648f24177800a106438a843f00c206d41ff85e50d62057439994ef059e1bdc8c9868d02ee1cc41059609079e0cbc0e88c870b960e7c2b4417780c2001420c8715087e06d41ff85e502ba53bc8c9868d010a06d42f287330dee464c38a83cf065e321c319406187da0184146826b07e605da103c19f033a01442be417782ba001420c846d1e461afc7ad80db1d8a06840cf942705ad0186145828f051a09b4002815d06ee05dc198806123ea1aec8d4866511d2407c019861d202d0186198828b051a09b41f6815d23260b8430d803384ee15247918fc50d7e00cc25a84a9040e40343cd91a300c10216002815d223a3f847918f5b0b2a036c76294e301090ddea429193268d05de145826d02ba1bec8fa86bb235212bc332856702ee3f140c3837682ef0a2c1f683f3000a106436183a502ee3da46bb87948d8717941468005083215942af92290a361b0a37dc3ed000a057420c919323c918ce0e2856909f6551a2e7c5b51a651566038914482bb05741fd4329828e235c118c69328e50576002815d0626530413e415d8be21cec002841904620ca497f94851b3a0574a98958d0a0e030435f84a90e2a10fc30891031af615642e782e70b5204648db86cd10a6328c35488770f5a10bc1db45cf82ce531447683fe8ab336742b48deb0ab10ca600282311b3a0574a9885070d7e10642f8846708be318457288ed232a47b41ff873b08be119c2f28d9d0f5e1844a4286fb1af650542ac84ef09ba169c14c820b06511566ac7878082bb17c439d86bf0462001420c815d25fe1eec3b28d9d087e11a4881819d08b2121c3d086a90c8e173a243c51b0eb2487a0aec15d07f50586407816082bb001422f84670d7e17941188d9d0be21ebca42876502ce05742ac856909de137404482d70b4e121c14b94168ad3328c3c045598a36487c395899f09ca0b5c247c2250359120643c82a6846317c42f284810a0e))) (q (q (ReplayFast.packedGroup 6 0x430c073828504aa272214cc6990a2a0b144eb8ebd0106037c89a8fde84eb1a6413a427d8826207c42e87b9280627ba13ac0bd1e3a02bc0568990830f287451a86990b8209d424d818727520af427a80a513564f444dd4187946a126c13a8699030e09f414c86af265a0ba44c680c11bd90a669968992830f1ce480f8de51bc61064239843f11361a242368299051e1a843348fc50c62061c3e8449b84ea28d434c85c109364ea427a80a509ce4f444f744e793e60c04086449b89364cb4a70899289374cb44d2899308e6031c35582e884eb09d424d84e7059626da273c1e71319126e9968a3484eb0c4c0398269087628d420c849b0e46453442a952904ea4f0c2a589fb068e1c644e4449ba78a1ce451b427da65a269213aca37058e268208dc11b146901861b383f300c1046e2738a0d04fa286c13a88610fc24c046a789ec81d703ac08d427d89ce283413e8a1c87af06d4210837084fb102491e885f10c21e2c3f0930109e60f5c284827d13561d4424d89928a134ad44f0427d89e609a4204923d10c21f8442f878b0e2a1d44188845704fa01ec20e9297036a26321ebc409247a21843f093010a124ad429e853b07ae279a29ec3d713a514ee204923d10be1e2c34c85c105960c445aa84250ea2265a284c3d7135d13ce214849c89cf139c2798a331422288451c8409247a21843f0930113e6127421489bb05964ad44f244f3946a13cc50644e789ce28844d2932d1471139e2738509143d139e27984e7140d13ce2798a1c8a13283c4d1842b0b0513ce215849c89cf4cb44cc42759462363c5054233846609d2175c62d05d5135e9048304894f105c6a8448184de009217ac405084e0bd2184c405061257f2222c30b17790a2e20c820b07864bf2140c5d5128908ce04f823284d70a2c3054233aa3a2122105c715083a4a5c1358445064a06dc53c820b041208cc14088490d9e33e223cc6650c0911be13783c0850f0c1c143446b8ae60902010c02111d211fc03b91f72a2111462b982e1009d0c1618285448847568462442e185c2079c0858b15000a042c2ea8cb52bf62f221eec9d9288e266a1ebc4250939042e17081e702150f56204960c872f17c4451410b82160e5c4db43cd860a07fc81e4397821617540028a3506fb57ec4f0436f93c202c44d04177860e1014671410b82160dbc057817716610dbe0028adb021717542da85f3103a1d6c3b8881b0ff617c408582e1000a0dbc2ea85b50be6206485e919129822ec21b7c36f06fa0e5a1b7c81d0eb61dc440d87fb0b6a17c4085800515b600141b7881b103a1d6c3b887fb0b6a17c45f0810b815e1a7418584f301c61b14270810a86df20641b786be878311048df43a5987e207c5d34397abb636421cac4291b650e3e56a81ff15b50df62ea8d90846b0f0c11a4377815e02b453442e186ee2ffc1be837705c10df61bb8a1d06ee052c1be85e50af2328415f832d16290df6002837706f32f2465a91e3154d0dde1bb8379015e305c0bbc5b502ed0de61bb800517390dde2da814b065a0ddca1482f7015e2cc42f494ef0182038c3b787710ff620742f9858b0d3a13ca1bbc00517be16d4196837715b617a415f89e10af22f3a1bbd32d14d10dbe254801e86c71a6460b420f8dc204c410743498d321a745d9401fa17242f42f294430da635d42d2801e85c316dc65a42db8b820f5a167c11f0b410ade0da954683eb16940fa42ad87920f5213ec44d072904be1f9812e84ef10e41ee42738a9214ea136c4290ca50906002804e846b0c4c8e54231a20a09a421d8313055a106424042298bca35ca10fc5e52ae108662028450842f10a4681420d84a61f32103c42708522b9a100c427085610a457441e98812101c55441d18d32552a0d4c5b90b6a29ca004c77b001105de4a2881f0d3e162c9dd4161845207920aec9451911052e002815d1676052a0aec0050622052e18d87571fcd028e86483ed0146241a074c4e704e503662638924811710ec1898269031e57141be82ec810b0c4c13e4073828e08c4156405590a6145a029c1371ef100ce6bd86628063456c6c182a8800b00140ae93c5000a0574019809500a60f2401890251fce10642378439087a108c1f692ad1fae0adc02a80c10b760734a7e850915cd01567ad80dd01be3c8c7628ce1033e1a8a029c15d00663f9c002841908de10e421e8423012a00c481292ad1fae0adc02980c106de3b14120880f0a122b1a029cf5b01ba037c7918ec519c2538c3514033800a00c40ae84190f6e021406080550f2601a40198d9d236e03640dd84dd00a64e94a108379202e16447fb403380aa3554002808500aa01a4045958d087a057420c954f08da51441e783311812405c7e2862300650156074800500aa02148a88d9d2b1a0304018815d0f6e058202ac00501d2367404280c1006205743db841906f201541e39421202e3b141248fd680ab56341cf821f284201cc68f8d212aa601542b240e9810a0304002803102ba1edc0749151029656340b0cde31d8a3f5c1bc824516b23fdc145949f08b621e20a5c00501d219fc25484b5010a45440ae841904ee10f4a28874308da0f3c013833104123f5c8068b5904023f12074c085000a00c40ae87b7083203a46f1814a81d303a40428005006205743db8419087a51443a1846d28420f3c1048d772b9a) (ReplayFast.packedGroup 6 0xcb2085c14b09de042c2da8289005e0904286843528520f6456e44ef85c213bc0a5802f051214442ddd58f0659144600285f121ca165ca0a949b133e144492091f51bd61cec37194fe8a230014286c3c9082e10fc18c846889df00bc58a44359b562cd21fdc5b70b722932197c451136507e635781f88297052c027428997ce03ae28880eb182e00bc57383c9082e0a246018deb14f60dec5ce82410baa16dc19785f286f71754afd4289851215ac120432f9032206c85e8d6f24ca0c945f742898baa57ec5ce42838baa511a075cc17005e0a0a02ec05d01d60702141cae70e6a2fd2101c3c502d21c041d0866f0ac906a6ab794f481c71014afe4057829a1222017c02f00ae0cbc5f38bf5087a440c1798d9d009e0f24141820329aa154c0d48a7b0222174421e85ef22ee03042f98289103a01f43b884ef01c602b45a44283887a0a0a1add4e902210cbe02b85108223302c383800718321bcc5f7409f8c124c1a02bc09f0222015c19786a7048217448bb80c1150616e418085f3103a1dc407180ad18610cbe02b8c4100ae027c1208111000a53a4190c707000e0a2e3798c1c819316e469a409f80ae0324180809f22ee0304541884f174d08269e08848813f03242f7844b0e2a044402b802f036e435c8bb924f02b2082420d809f07fe35ec394420998522e7ca148c208193044402b80c91b3a0a2c104426b8dae0cba104c04f04d60822145c5f10e7610f4348426b8ba2511c5d3420994be2a1c3078a848223015c22889fa8193015c0178c26813f45dc2f7844b2676027c850884880af032402b8cf702220a2c225924f027e45dc8819495106e0f24101841d0bde06dc2f884db054a0824a53826b06b61b649ef83fb0dc21cb416a88490dda082419085a70f922e42190c41d04120d6c1908a8f1582296c216821b1d960dec01e87c5156a215c34991a687f717bc91593c11092143421a428b822200bc02b80c9051632241fd932d18dd0fee20e81cd15310a2e67b95088223015c064844b02220a0e18c91028223015c064802f022255bc8bb80c1042904462f88cf7153217bc225841f21ae044210ac84f177904c609a8fc68193015c1fd80c922ee0334927800505060a2c10a81312af50a0e22885bb249e0014a67883722ee17bc22587d111ba13bc2338507050611f2064c05707f645dc06480c108a217344f189a305ee213a064d177019a112c2f7917505c20a4c30e83c3019117364f091e3134110d62e6889487f700bc2288a0c845b15cc50640578c0a00bc1168c8b00ae10d41fd80050c461bb430184228c4716e4a2f43fb80ae174ca238bbc80af08b402b43158ad62aba116c43d07f6508a02bca991916080c090917f0b26435c2f8873f00ae1c1c211800680af50543bb812122fe164c86b841f039a074c2a481632896057c9179597008e0c54ab7822d20823bb47c18ed51f5e41e402b8b67090a2d9230ec43d0a96105c2f694ef03ca45d406682930dea58dc97e8a8c8c1f1a6c378460588a228dc51a83d9143914e62338fc686eb16e46d5423388a227f2105d10d0f4903262f7844b22ea493c0bf80c922ee107c6fc860f0466524205fc451147100be0178be7005e11340db85f1182e16dc204853908960dd43a28311017e1aac35a90c50d362e74002841d048218142e8918d0be6109440d882317de215c3f0820b1b86115c36c83a728d514e60178c17081216dc29c8c188a2311444f7402f805e144412082fd084e463461f4511805e113490c84a10fb60e9642b83a5186113465e78577178111e601e920082230dd43a2951d08f100be268802f05fa11342f88203022100be01782410a22186e21382fd231914462e882fd084e2b041efc5b92b7500be17e842709a2186c017918d009d00be17e84270c36560422a87db0ee611340b18661005e17c41ef87450ebd0f7e6628ac31aca2f82017c163089a17c41ef802f22ee14446a6461b85fa109cac084550fb61dcc2d6cbdf289e2b02268c5ad09a116ee6fc80052af516b61708df92af516ae2d9918a89a313442d0c451134113462d082410ba2101c2dc84d08b4316e485582e12bb116462dc842b04bd0a8e2dc84070c2900be17e84272b0212843ed8773224200bc1518a6d02a22f2a151d44f05462aaa12ac6ab240908ce38a81b70e2608cc1ff423d801e002c0c14239847a0954129823920c909568268247206508f68429045047a4182122c591048a091c12e8edc848b41941228f0284a3168412a825104a63c0a12acef304aa42122d0d045209a09747674591a10a3bcc12490608b173db40c68e9e8b13013424b4447830a524c223432b8656045c9f5457987860c94ad1867924ba197c474456999a61c1c5ee80068acf119c3474479836e45dc2258d29017e4cec23c4545885621ba08ac115024a00920f9c78f24c907c60f881f30efd14f63798a028a77103c20a89948a131a7c40f929110b905862f4816089e70f94137940c85eb109c1d48323110e0bd224dc0af0d3a126c3da44e79be2126e2c393d085d303047dd42c59fba130c7ec429987a60f041e8427d8a563dba13ac7ef1a25061e354901a823728bc50e811b030e1a9451a93530e7228d42e081870d4a1a6413a85c92752106c9fd80a50eee3d4c51b829904fa4f444e74299814a1a6414c8413103e21743b887b90616)) (q (ReplayFast.packedGroup 6 0x36748bb80c103b207740f38bf5177a0bdc10a41dd83b2101c0f3802f27ba549c3b987db0942305a0ecc0eb1b3a2a640758d9d019e079c0178a5d0be20ff40ec84570fb61dcc42b8e250b5903ae2b5804e819f033c07585b903e636740f381dd0ba6082ca238bb68417174c21582a283bb077463e41f381d6033cacd85d303e6511c5e641f3a9d207cc1398baa83e7513c3c290b91ad2315a0eecbd12156301a075caaf019f16cc06781dd03e6174c075944527b907ce2b5804f1b3a322a0eec0cf0b66079c01793dd0ee6206cad6802f27ba1dcc3ed840709423062067c1dd019e367454c41dd8bda435c0f3802f03ba16342c785d314da2a4c17a8a7c83bb079c01781dd0806113452e85aa83bb109c2158a7c83b30ea454741d1875215120e0cac302171bcc54740fd882603f2075c1e7005d01766468687189500e602e83310072042c01780eb0a1e2cc2075c33103820176075958f00b903ae0ee8d3b004101761988039021607cc075805d0416104c2e881d903a1082e6448ac119de32d20e8cce7153101761988039021607cc07584330042077429385d1030a29a45ef8bbd177e01740e88bc883e707741988021007203ac6f585ba824b04945d841dd866200e4017810b0ba2077456d8b31128a2c520eec3310072042c0758549015215ac4898ca083b3192496b41c1807200bc56d405d90aa217c85e878b03b642f438781b303ba07c402e412f80024bf2092d4471525045620a877310ae52bc0e040e38baa2b04209960d154d033e18a8ab68153082c5e94039822a37e40108115025202a401c812f0baa033c1e48dad0db2038ca238ac081c716dc88f95d6819f1754afd8c888073008408a8129015200e40928bbd082e0f2421d80e3064e36b406886d907e6076412c81f3009e146c2f280bd0ed2033c01287790b2e40b4060842f176107ce5348bdf176207cc86d41d98b6e16e45354115815200e40f380210be2076420f8121022a099c1e4843b21ca1bd415680d108da16542c9922f046a0a02133c0212a1231ecaac8c4914c6022416b86850952179412684e51916144c35588ee846b00b41f987250e75076601c8021046a330c2b58577009e076464d4235807204bc1bd80210416013c0ec84d0841715ac5e740e3804200e42f880e318c237920ecca6305ae02f4067412f83ce2cc456d8a4b0416513a092c1e715b50456090841f064a0f1406840e38792105c192811501a102a60548df9024a328cac1812f01c62f7a097d5831125049622681e7025d02a6ac0812506d202a46718aa6824b11340f3802107f604942268a4b15b608d42c883af0a6a2cca092c0212abe04a4598826f14962b6c1d394a30db236b2054c30d060e294201cc021024a0f141e483a703ce00e409090e5034a16c409f812f0152122462440a98baa085c20480a8825f2c545988b07256a2b6a01cc021024a0f241d382d30baa04bc09481a5027e099c1cc80210252069409f85f10d0a1cfc05e803901820762097c2d3004204941e483a70be20cbc5b5812f0d0a1cfc99f432f95621754693958885a7008409283c9074e079c137ca4b0b7208d2133d581042d08d65258b0711fe2b6a0a6c14d042d071602493ee824b17c4137873b04ce00840d68121024a43640d5826f1d8a3fdc0e2823504ba0dba133c1e7004206b4090826f04cd08d62208169094e08d2133c80f04ce0d5a150c2d30bca4a24168859d005904561929477065e0452137c021035a049486c81ab08921a1420b83c30d724a54150914905e20fcc137857d278244a4a3243c380420c94a3b8715065e0454a61929484cf206c3b9826680b7016c9258e7e84cf099c5a1436f8a7a405a197c1bb08dd0a06a0a95b50eee060a133d44f14b508d6027959b2a120c542b5842b0b72097c5e7412f86060c345de402180420cc417f85f1025e342c11a82dd0eae378a11ac0bf00420904240833105fe44c43ab812f8042090405f833105fe08d40428480817f11ac01040b1943e278c05889a2815310145ef402189de114415c82810ba2144440d882310ae1f84197802107b223344f181d113b1008622884ef0502144440d8857103242f419792650b9a0c9419882ff088217441e18267017e114427782810a22206c42b8819217a0cbc93285cd07860dbc20f81b5064a0b8419882ff206209bc09785790042530c3d1829327fe381403c856b09be02a4509436f88a213bc14085111036215c3b9836f0ae117364ff89d3103e2812197c9b11372207c4d4428188a20b841978a1913ba0a04515441188225284aea4021864a105c01044b9831627021aec325078200041ae427584ea1fbc3a484b8817f114405f89e48ae3276450f8813133502fe2288a21128a02fa29ec07722dd02a62b880a88903152438380070a7a28da1cfc48105d907161cf9341038914362288a352c1a287212cc6e10dbe0962277c33103ce0bfe17f85cd0a1a0f0c21c84ee8c0b16dc2dc89a28a1b0a2408582ff08a2173401783c3064a105c288881b0a1a180c4dc8d6f131914361e18417036a143409790308c07206485e92d68b9b1144085802f136e280c93290bd103214462e882b90be514362a4957a89df105c2f89502886b3e8c7ca84671f250bfe144802f08a228344db82ff112628d21ecc9d52bf6283a085c04f0512042c277814b8b6a) (q (ReplayFast.packedGroup 6 0x21610a82f9048217440588085146a103c286408581920c4c69b808485f3008c170804f004628d42e8802306f902c6064958f05f20b8402785d10be6206c3b980b108320c4c4d0910b08a6287a058d58f05c2013c2e885f310361dcc19880b107ba14ecb0642f9ab1e008c12085d102ea206c17c8aa709ee2b0217cc7730192008c18984192216114c65a41758ba217ca07ec2410045032610a817501fa17bc06480050cba0324002817501fa013c2e8802f13421034286417581fa03240518175182e29ec9968bfe82eb03f40179495249e04fc6ce804f0ba205d42db84f70be620643e18c5316f60c8c21682fe82eb03f40179495106e23741808b9118c6529410d853881fb03f44f780fd02ea211c4db4175946a03f60648005009e03f46f581750ad6300a0bacdeb19460014027832d2ab903f606480fd02ea29ec002804f0ba216dc132c0a917fd05d607e8175108e292a0bac0fd0192001402785d10b6e02a44238b1481fb305c07e85bb149903f62dc832d1661032619785ef00460324170865c8193008c06480fd1326478c4e740fd8192008c07e8991265a276207ec32f005e032401180390a761c3c302869b0f4a099417c8855283a57ec07e858f0ba21aac9df899d0c221bfc4cb40c980460cbc01789e313e2268c0d8826508160324a23944f018216342e8878519f228ac9df817514090cbe011832f066e27c41bd89ce866f211c167432f804626da167c023146903e60f08334814703e408982cf0146005411140f98726095c1f58421039203e422c40a38bda047c08982cf046e028a0ecc5d10ba628b20afd44b02be058c0ec41c183822ada195cc67294a2e52193c30106160c3c59b41c3a14e070a18ac403076a0c3422741cba41e4ebc0e543098e221c3c66b426b84d6322a17fc3ab06e5073e2c981ce85a710ac51a82d30a210bde20184ec85eb27a427b89f0846b08d401789ac85d713dc64442d3881a206c96c8822852b01f49fa410f8a46043a143c8571b1e2b02141c4090b6e175419984cd0cb104562e281148503105c2bc426f8b7a0cda135c54908450786b1e81e083a3100c0e84267a962111a12fc0010529096e15c811a84b30a245f240bf830a02fa11ac33105fd03de07b826a842b061422841f98d6e04e20f0c3f303c1038e01b82ea815351148bd402383f202a401180e31bd62b6c2ea82150072364440d8857046a118427b8a5e846b07e45ef421583f22f22109c4671fbd07e60fc85d5288e084c1bd81f8842702a40718deb158107e605480e31bd6008c52591e3166106a63398b0c81c7038c5e781a90baa16cc071803917be1a5c5d341a980462b6c071c0e3004606a458e41f3807230fa071c0e30baa57ec01c80e3187e17542d985f31036448465a8b9102131a74057830481c7008c05480e300722bbc354841b20d21a9408440e383e61754a2380e303e7008c01c81f31496549c59841f395e2478c51f41dda75e4c6c0d6410982122cc20d4c5d52bf6330a0aec12510a904261c78b1d0d361b6c82840a9815204245de414d98f2121463441098152008c58381090baa0572084cc6f015304245e4814d0baa04242da80a90be6100c41187e128d20ed45a140a9821202a20bbc427093905360d48109829a05dc084414d8212008c0ee4109821205340118b15085207cc90e86d9196a16dc18394f683e700e42f886a9186232843a581ed8db632d2084c1f302ee04220eed2b5166104260a681ed02464a0c05281f3004604240ee8b3083e732a420280230ba2042458a8ce717fd0426342810883db328c18480232abd07762848ae683a31094af041098046013c08488cd0fb204940118109080a0c1c6718cb68213042421594db0fbe1ffc3034109963216d40e84009801204220e8c34b1665056e0ad832a81a7219c3c880d2829b07445de81dd050607440a641dd953207460e8802303ba0da456d41dd86d216e4055943f060e097c47f8789084a0e9c3b894470ba2039c027807d035605a457d41d1804607440ee8405060e563cafe41dd8072297c532831103d907465218287147506a60118ada829b008c5834125a17a42e4069c6190da502a601c8ba680a30ea40a64023807217c405480eb004637ac26d9177017a0142011c5f101d6008c092405181a603341128517011212342a193bd00a104968bb80eb81d604946ce804e824b02a4075804f0a36058c0c780392896033411294510796069a088c3830be503ae05480390be203ac0e683e10246145c2f68257091a022486494330a86140c28e8d4904b503ae07585d10a9206a42dc81e729d204946d58110835303ac2e881a901d617442f681e721ae00bc5498a61151229bc20584ec835310f42f681e729d243245498a6114de030418581f881d706a42f681e701d610f486480c104e603245f041a983ce2b0c5348ac10c1e29ea075c5f10351033e20181d08153033c67b80eb009e17440f38cc3194207cca1480a881d7033c67b80ea819f033c0ee8cc3194250a45e741dd819e079c0ee85d303e72e645fc8945180907766638bd1194a50a460340cf819e00e42f881e7005e15ac0278d9d02c61aa439f815f023e084c023921083b3003c08f864f0425033e06781d903ba367463c41dd819e013c5578bcf0ba2511a0ecc1e7019e2f3c55785b92156300a067c0cf01d6) (ReplayFast.packedGroup 6 0x8400886830192008c07e86870506312202bc023000a00e401080110d06015c07e85d10192017457e8b0908620b3a02ec005007200840088683019202a401180fd010a082c02e40c98022001401c826900421a0c20e80850be21d046f18de5078102a602b8a4d0046001401c802100221a0c02b85f101fa0214343874121c22a42011c0a9000a00e401080110d0617c407e85d1010a1d046f18de505ba008c585826d0545008e00280390042004434185f1010a008c3a08de31bca0b7405485b706d2001401080fd00720044341808501f102a601185b7000a008407e85d1002200e43418057010a293c18b8a9c804703240028021007200443418085166a0da46464005800a044409080a923c62e9a002c0d3022204840658005015211ac4fb4005810a02a408580fd0046001420c8011062604c407e85d1021600440118313083204842db80a900ae02140758a86821702a40858175024a04d20bac057010a02a40088a8718560da40f38af28217042c09a8121019602a41058c20826b04840548057095629fa085c0fd0ba202a402b8011010a042c54341218152004408885b90242034c2e99447175234cc0f38af082634bfc1904125842a082c4fa4121822202a4090820b185104860428c428223015c0548a82821730ac1b482a315e61094a448c1e81a7021462080a98152034c090811081a7015c2d040a98152004401183130832034c08580fd024a442c4338d69070e4bfc6294125870e32d2085c05701fa563c2e880230022021466b80eba2163c32069c05701fa563c2e880230022021456185f308320c4c40c90b91ad24bfc54740a981a602a408580eb0ae60b4c1164121842a0e1c50e410b821603ae0f0804e815303f406985d101d6082c02b80850152335a069c0d3010a015cac781311585044602b82150221042e0428573146d034e02b8a98819308d402bc21504ca174c02b802104b617cc40d8857019204c41198d8f13ed032602b802113f600440f381e1009e015c13280c9136e28744f0869d015e27240699121060903261328057136e004450685cf1439015e02b812501920044011805901fa042c58b842b0ba2517c2f986f310362bf457b88571b1d042e08580c90022008c02c8269084204845788333061a2b22090c1b50241042e06480fd0022008c02c8b170ba2042a090c121078a4bf400083c0825f09cc57d40c98022008c02c812f01fa17441348421036a021406485f316022c2440c881b09ee1a6485c885715d6469c57a83c50db20d72097c5b50d5a37ac580412580ae0044011805902e9015eab6805701fa174409285f281d70bac637405781d603f42e8812f00ae021463383d518a904be07584290022008c21081b5010a04d40ec812105ba0f1409741d9986a12746214135885203f42e884e881f3015c62640eb81fa17440118421002202140648c73191a17cc34c84f71032206c61590bd10ae048493291a706be3132064c023010a0e5a017c3131a6d004610a801113de032400880f90ba600bc0758005010a0d6a075c08501d6273ca2389928263174c085c42b09d100be07c85d30022032401781f305e903e607c8011842a04c41ba8011134204d401180c91b3a004409894e904820214383800706ea042a09ac0c90262174c01782f70262559c6d540118192076409a804f083610f40f980112af1076606481f3026200bc2e982b90512283209acd9d05c104c610a8207026202142f8873b0192008c0428b93083210f49d292f508da31942a9821b026904c601182410262186c10040a9810a078402785d10b6e32dc0548ac2826302141328a37010a008c12085d10262109c17e83df158904c6064808504c22e5417d94e9010a2e54064802f0aa6319c195821b0261044615b808503c2269451081d902210ade04285b90b6a2aaa132c2b704ca081a15bc08503c2566a144c427069d09860428c8c846b02145614207810a28da100c08519150326103808503c2572c064817504022c5c6d54201842a0a244d58ae10b6a0e1c1008a3d1bd62b7a103c0c9010a1ab40f095cb0be6206485c81751d1a2b9a100c085040213a20bac0851665052e15b804e8193032407c8bff03c2013c1a68125824a206207cc0851831032642394e10296021465c40bf849a02fa042c207010902fe94a86b901f10216064802f02ea02fc5778175017e02140648261051105d60648289010a109c0178175046a0c440118241231a2cc20bac0c902ea0212130c261187d05d614482f904820bfcab6817485ff0a2417c860304810be62ea8039004618944e84085819200bc0428c89160e03244238288859f0a8c5264265a282008a0f9c0a30045078617080050045032610a80c903e6078420782410ba214320f9c1f3040f021434241f38192081c05181f303c20324002804f0ba216dc30d826514f5081e0f981e1019200140278207081e174423b41f3810a0324002804f0ad631e40f99141153107ce04281e10192001402785d10b6e02a463741e1819228d4002804f03c207cc1678929182d0b3e2b58cc322822b042388cb483e707842018005009e1744598956b085218520f0c085191103261678023010a28344f092b51439021604280c9000a02c61898419252a1ae46d2807303c20dc2042c0b1007202140f98ba706f62bba058c1e70191))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac2d282ef01822b941d3801706221d7200bc4210b92116407d8c270842073463c8c8904de3122008c1670ecd0026004942f014d002601c80b10022106c9e18113023e4ea400485c9002e4fec0e587770d4a22b45ae851508764f5433f808f04a20f1c233839e802f00e4058801108764f0c27a8549005e44141898707033a09a48a78656802300440048c27115a1a94188831f1fbd004600b8009016200e41658111184e2bbc21481d904e645042a480030022307200bc515016100462ef84410b9206d42108269044219041ff801704560354292816f066900260588009057a37ac9e184f501f60064008803700b601449608afb04de2c72028c0091bd602c400c82bd09ea00449e180fb006e016c089811f2752029402c805101f2315c185869b067d016e2078b6301d62dfa02cc40f007210ec134910506260e9c3a381050d562d8c629830f10b100de6328cc5067a2e4a008cb311722318c0088cd6803300246f5803901624ea405284f5057a254469b82f3003200dc56a8b1d01f22b6a01bc0a5006e014402c8b7f03fe5404650405982ba3892028cbcf0ada14545e04037998a2e4c07c8be08033106c9d2803912a24f0c0898deb0a922e445ef81ff17be4ea420d85c9036a32d427986a5281a1a7408c88df013a14942fa85ae801300e4004801900b2016c0f3803704da103c2ec805080b7006402c80091892322c6b4886710ae54a463740379666016c57d4019801200648a081cd080200dc02c80bf01862bec56d83a901462c52061c5d908520146028849d18a502fe0618059806e00246448c6316620c440f7403783ce00e200cc0b10bc200242e48039003202fc01b80c518ae2c741d48059179e028c65040c59c4a21843f081e706762bea01bc40f0bb200dc0288c56806f17640d9840f0e1e1c540da85190b7a389442a88610fa61f8427085af01ee0f5c46680511761006601c8c8918c60c440f781e71661002605880090b921cf49ea400981624f3c2e481bd030a00dc06280190a4e048c8a0831f03961a94207831126462b6c5a183b5001100660588037018a1aa408593cf0b920c4400c80fd163a1b6c18f81cb071e40fa07ec69b062210a495a8b550b7a328200ccadb179e10a436d8018818b00dc061c0b10b9202fc8a08bbd0d360c7c0e58b6b0d4a0f3205fc0b10b9200e4354870d01fa2ef4185831f039636a45b5403781624f3c01c85491912100c5988311085211543ed9121196a2e4408480bf17bd002618881b30bb210a48609469042e36dc7da8f6f018a030c3ec814903e200dc00441118162042e01c80fd8a9202fe0da842104420e4c1b88017017d02c600280b1187903e6712869b09ad03ae36d85bd01d502c600280c91bd61aa41b0841b016241a407c805d0d1e034c18181ff207e119c8749046816303e401c80c90a9202c4002856881f300e40648023000a106c4a890691bd60d84354800500ba519c3528b2d20a1034e0028b8a819f001462f40a3860e1a7c0578219103d01760028bd880b70c440674047800a2caa01cc03901a650bc5f380d3285e00e402382bd09ea03e45778c41018e0eec618404781a650bc01c805d279e011c0858c410bae0a2c9fe862f074a219a023d3cf0b9250bc0c28715249e45dc225883701460564ab7831b049e1454013811f0d4a22b4315920b20ae41f49178049008e196c7749077207a08ec02d405d81a650bc01c8c3f01fa2bbc2ec805c8217034c01c80fda85e309a07cc0d3285e00e461f40eba1361c7a069c039019702a4053c005014d02a60028c3c807300e405480d301d603e406582bd0e7a0c6cab786a51b1241fc34d8699178503e605480cb0072034c07582bd0a4e0cc435486db0e7a0c6cab7908281d70af49e7833122ee112c0518257023e482c91783cb0359016e25d805a81a700146088005077a0014054840f0e1e00e41989495019237ac354836101a6028c5ed86a50e3a3a1c42a9543277d034e0028c512852028c5d740a9982e008c06980a9007218bc2018cd717be126c65a40a98046034c01c93cf0a921c1c15e80a881a700e401180d305fa493c8bb82df018204fc9e78c63084e07443ec87bd0f86205c376884904aa2f7a069c2bd1911032e05180388193001423a405d818e555201cc05d007203248a08ae72ae62b6a064c05d0192152436e85151619017602e84290bb200e420780cb02464504a1c93c7014a11543ec87dd217a1dc40ed829501cd032e02e85d900720c44214840f19ce115465e8c0281930014595803900ba00142ec840f19ce3042054c26b000d0176054805d019237ac601856d0a2a2fda064cbf50153017405480c90072103c06585d70df22c52065c4f51665032658380a980ba02a49d480a5060210cc06385d91f4d02a6063803901524504a1c831b2ade1a94a4d8f5f0d361a645da40a980ba31e42b6851518d101760028b2b000a3044002868f00ba37ac3a2405d80ba00e2042c253218501760028433018e17642078331190a33041de8361060216f4712843f10aa216c85e87bd0f824f340ef8c5f027e0f1c16081a7195e2e2c07d90c30682094c1a14039982e2cc401c84031029015e0028c108073305c59894e11912008c27a8cd6804700146684021800a3212008c3ab0209001600881e70046001401080fd019204bc02b80050072) (ReplayFast.packedGroup 6 0x12c01c4029805202fe233801c80530c4c0ba801d0626029c907940908ca4ebc179931b02e200a483493ab01ae35b405f40d79d7a3fbc12e900e805350246e7931b275e4eac00080fb029209140d195df059200a206ac3b91ee23ad4068cc872699030e75e8f1d01b63d4a013c02700e6009c0a386932b0a009c0da95c111ad009e0b680d5004e0b4418980fd0876030c0b080d103720f9c1fa81bb036e00940bd883f23f203dc368924481a30f9c1fa80d7001620fc06892811b1905861f383f522d6058406b800b01a236340b7867e81af53e406b4161836e06e4a7d80f70a2a0582061c0fd05a2009c0dc85a30b5206dc21d80c322d653ec1b241618126061a061c0fd06260b6416880270186168c2d4874c81871bb40dc83e707ea06dc060807129f615743d38281018603462a380d08187363406140fd86260b64168802703720fd40db80c1087603f40b6839b073a01c40bd86ed0aba1e9c0b080c3836e030c28a816a818703e473380c282c30584049954f09ba201a0b6c4671bc503f618982d1004e06e40db816d29f603dc1e7817281ef06dc07e80f9105203da0b9c02705a20b64189816d036e06e4a7d82f3018211cc28a8172830f36ec6748db1097236120b9c1b5036e024c6dd8ce91b0a062c4c789a7137a49844e6416d82da0f3c049816f8a2a05bc6dd416d879e058203ac1af02da002c13f402780ea009c33f889902e6168c2cd84670bf105ce01383e70876140c2348d1f02d719fc6dd8dc71b62372c12384bd16e101d628b802787ce10ec0138469004e051c34981b903760fe41f381b502d6009403a81730552480446b4173879206e40dd82d70d9905b60d7949f1a323414678824319e905ae0a3869300165612013c1b905660b4416c80270499035e6f393411b19009e0dc81bb05ae12d40c280270a2a00742338dbb19d2374c06b8db082c3379c9d58d8c81af1954854404b82c20af406b801d083610f42f481e50d6607240b68d9d057e236ca28874302e6012c0e286a90a2e140c0fc859f08ce3fcc0b780d281af0af400e82bd01ae05d4352830102c2367408d85e9057e10f48ba88db057a03343a1816b02e20a4c0e2818682e3084c0c840d782c2236c15e80d700ad05ae01f803d0de90586027800902d654349b2816102e2106c2f688bb03de07220b0c16b009e002421e841b02c205fc05a81cf03c90586027800902d654349b2841b02c203b40f781e1039d058615e81610de905c60b5804f001210f420d817f25a212940f2416b887a4c3c027800902d605c40f8914a83233fbc75e81911eed07c60b882bb009e002408d82bd04cd07be21e94ef002607920b0c0b3087a02d40b092d30b96013c00482670235078621e8a010445077e16d87d72a51070e05685c3038507661aa83d2839b130c88b87e28397153c8024005800a2ab208dc005023507160028360832b001466f4145800a05120bac00517b505be00293f282bb00149f1414d800a26d20a4c00513bd04d60028c1282630014657412f800a1602092c0050b09048e0028c1a8243001457c411d800a2bb208cc005185d044600289f8821700146124109800a28ba082c005178d03f600289c681f700145a040f9800a2b4a07bc00516c103ae0028aa4818b001454040c3800a2e3a05fc00514b102c60028bfc81330264a9040a39a1a517201ac5c921ca00ba00ac01509ca00d2045c08b14a202bc52a408b815602b459e405b87c24ca202cc06f096500e60028abc805f002402780c90bba17242fc802f19ee1cf2017c009009e032401780390bba17242fc873d00b200443d780370d5201f410286a500b6485c045842908aa1f743b8831f1fbe3f640738fe30a5213ac650408b96622c5457d8adb15de0ea4051405b977a32246378413015e053427840598b92146c3bc86e4805f00bc01c867e805f032401c8009009e00bc10285dd0b9217e400881b50e7a1ebc02c82750a0213e42aa803706360b1202cd43518d22f0464880a319350146760901323763f4a01cc515019100de1888444806700141b085ea805f4874a1c81c51cd50076002868e8033026c3634017800a3262008c011025600240278421002e09a421d802f09160654059857d0115005e008812b0012013c6f5801d0bba172411085f909ea059c3548515092a19fc25893d700325214a6686a315ca01a42338275002e11f45ab40198012013c00e822102ce00446ce812b0a2a4f5c258867f000637ac24a90ad014a13d40da84391a6e0f1c1799249052e06ac1c8807d00320edc2d38036803319fc354801900661a543398037972653845a74033a12212dc846401d803a007e00283bc803b001400f8011025600240278deb0e2a10fc37f80390d520d8400e8567084206d433a8651002a00ca00ec009009e1bfc2f38011087e459438a812b084206d42a583a7006e00cc00e810e806f00140b38037010e069443b80fb16f22d845ad8b8d0b824fc201cc0050d520d8401c401f800a0044004804f1bd61aa41b0801f02260144111911d0b2a487c01c405180124f5c0274039800a19fc08e9012806f12b404386cc803f0e4c2108459039219ec3744017802e404a00cc0e70b4e1db4567801f16e9005e7f186c12041004606485c90012013c2ee85f904421cf400885dd0b9217e439e90ad014a08840b393d7031e)) (q (ReplayFast.packedGroup 6 0x476030824f033e03741d18007009e09442a882371f2d037612a900504463fea030c24f0cfe065401781a10316096c05181a1005e093c0c5867f000603747fd822300c2401206ec1a1005e093c0c5867f00060954030d57f030a06842a481f30e7a097401785dd032a067c1d387670bee087c27c85030a020f2c2aa811d063a018406e41f39e1e3c6c0c88f1881bb037410581f284bb35846e081911b95096e8018237202d062e021818a84ab08ac11b8ff884a315447cd424f8a2a00ba126c5511e25091e0218495048b171c2fd4243a0ea088c83d41cb845641ca0cac035005d061e1878301168d02a60e58f9a805f01741e283c7005e067c0698021015200e40c3924f008e10a418a87db0ee61d44098418780ba0f1c0ca405d8486034c095805d079204ac98d8187017e3ed20c3c3c9030d090e05383ca824b12d40924017898a005a120c673002d08ee2638016846f130c00b40838106005a11ac575002d08ce2608016845b12fc00b422b897a005a111c4b7002d0886264801682c70a84a42405f80be058a10dc5c9241600fc428416188fe1baa0a4c01702c245e40a442198af6005a10bc27b0a5d08567b180db1e5d084e134841908760ffa040c081002d06061808b4e81eb06b40c0811a81e303c407a81f1834a07c2105c27d1fb1081e0808c78840301bc27c810b096503ee185830f01f50176181805c800b071400241ff80fe034a0feccc50db631020fcc0cf02120eb405441f584ea005a0f7c485002d028605084ce830f04ac07bc0f701a502ae28d868a802f02ac64e81f518d210ac00b8a9f0b06324200bc1f518d2005c0f78b0c802f07d463480ab193a079c5fb80171782101424d8c90802f005c0fa8c69062200d450a85c9015610841a28359014a061cb1c875d0d660ba20facc9b03ea2c340258a9f265a32420fac0ab193a000c00b94e117ee10ec0fa82c704d20c4c54f914d036a17249698855220a32441a39529185907d65e081f5103e32420fac0171782478c54f93a9014a1a6c185841310ba1dc43dc8c910d4a0a14861901f1fbe07f40738467242a2dc2055c01703f231a439c80ab05e653ac1858bc0815707d40558bc083eb005c0fa81f918d237b406095f5027e11cc3558b390dda1ce42258419278a11b45fb83a7071a2dc41618c4e815702ac00b81f918d2326c27a8a9f03ea37b406084730d5650142418bf68157005c0fc8c69193613d454f85c507b607fc5e080ab0d3610420ffc1f5002e07e463495f50e722ce42258419278a11b45fb838d085a313a0fcc1f5002e326c1888c9109224ad4996842717822a7c1658bf683eb07e454f8b0d002e07bc634873903e907e6586801709ea07bc63441f599222c340568c9b22f61e243b8862922622fda0f9c377154202ac5e141f182e2046a0f7cc910852127464d41cd8a9e40220c5c4972c1e12520c3c707000e574464e40d1830e02a401c802901a6042403f830f01fe03420c3c12b00b905de1898419296e4bcc31881cc825704ac088c111007104ae09580110012505402780b30afa0ab208ec1851e963d347a881a103223d02077c1f3187e30dc2de81c501de00445d3818706161a6c390885d031614543ad8bbb185903be08e81c5083617249e18cb1281a04740e284f5188207d41db94e117ce10ec9e193a9008a04e4077841b036a09a410883fe823b1c3408e81ef076d047661881c503e204743868c3f03f22e9c165817717cd07e638692b5187d04764fd811d150507d602581f3950630fc9968c3083e3079c5f381f1038a30fc6ce867d186e14542b68c2c83e307c40178a8283e330c438681c5279e3074216858283df10a461f849d1861047661b870d29961e344308c3f08c230c206bc0d7008d041605e8f17015f0ddc0578104818b047402580c483cb06140de80ff05c90786272874f03e9034675980d11edd073e9698744839b49746d241c98692314a0dcc18b172106be3008796834702a408483b901a5053608e80f9077205320c5cb7f0db62d720c3c40f08262e9a0b7d5291c4a3282002c1370d5200147bc40eb81d62d145be40eb8d361a6459e40af815e02ac0754123824618320b1c6552551057e0498ec482bb03fc0818aae82471c6c02690c6823304040c3410b8b8e47aa06bc0d70096032206bc11101ae042a088c131265a008a085c023014e043c0f3945102ba031408882590246042c0af8415084e0ec422787db0ee61d4408c415d821e0424a2881e7004600e4010815d12f5057e12c82fd0215043e08785150315043e0c5815f28964f3c0878d5b02c636742f49183046e05bc32781a282df0a9401f816e834719fc6ce831d289651241f683e102c606142a481a525de0a9cab790a31e523c4479381918a5607320c5ccf71b3a0652087ccf702c601940b1944b019a08dc291810f2b8a12bca2888f124ea23c4a5a8681093106268ad8abe830f101c3c384a080c310741558061054d05ee080880a82e72c546378aa7072a3282015c02b04bd05c62c5819303123a920b7c3cb035505b62f083f682d7146c291813882c357bc26284bf20e50526aa484bf099241ea07ec42304d6320a042c64b109100a602b80d30626017405f802906260bcc05380230826052434d86a5023203f40428fee829300a40ff831301fb05d43528fbe81ef01740ff80a881af) (ReplayFast.packedGroup 6 0x2c2031c019020a046c00e85e500fa012c0da80bf08be03d407080ed245205e407c80a702720284031877701e64922082c019004204ac0ba86a5045e3f7a07dc18d0209006603e93c301f6046c0cf80cf024211740ce80090b92067c2fa93c3022650bc00893a9083606d428a940d00060062090c0fb023601f400485c9033e033c01385f527524f0c0228011230237aca17841b036a06ac2be809b0a2a000c0fe85570916117c0a441059e86037c7c940fb8a2a020207cc1971b7903de2ee93a9278601142e481b50b5e085c0b540e180fa065c0d040cf80120f1c935400181a6106c000822f003a007c095811b08ce03140d1807f00ce3ad2000c30f087234dc07b8001019e106c0da854b00662294af6811b293e0a44070838101264c7426985650cae013a07bc0cf0066229408d807f1d66355498a91a0819f03ec07b841b08f50316927846700520acc1798319014e04ac0d1811b086a031402380c702863d2c027849f23121e9a062c1bd0566051434680cf01f20484a5280c480db4294687405b820a05a402d815b0a365234af585c7031e13e4001855b03760094112877921f1016e0828169039a0f1429a942f0406249cad281ab007e509405194bb0cfe12c40368cff0d462d7c426831d2406016cab78116839b04140b481cd03563494af494250b9200d4008841b1d3907360828169078e00bc0d291850ece19fc0fa85010a06073418f831d04d21104178838b0e7a06520e6d185044e4614354873d039a081a082c0c9048e34dc09580210209091e064812b045d090e12081b8845f4bc401442298442372a113ceb3002e3f62046c06b01190046a178010844703240258110843f1ce4a644217836a105c85a8439064a09dc924809b2819048e091803880e301ac0388d0d1d3505fe116822b04463acc7ee8da71fb102362e3808d0efa05fa109c5572b8507ae087949503d645da105c0bd21463c72104c6991941081e7858017211d08061b5800683fb17dc30b41f39b82005c04f41ef9aee06e2016c5dd251200b447041b383662e120eecc3902022a120e5c22b1d71027e04f8eba8303081c54c41779e3208dc78d412381fe032a067c141019d047e0498050822f090c11b81ca81c301fc6758eb319d20a5c14d828d0f9635da050c6f52bda04e204fc2371d6d014633f81f48093012479b82231e65012611582371e61009e0c0802105e610ec881811f004e441404a84690e720f9402481dd03de014434084a323fe1c6c09187cf09b2484a028d14f11550126179843b22061aa4013846907ca441408f81dd03fa3fcc7e0824b009224840458f1e80933fcc0ee8fc104960bcc0d381ad28aa11e47bc82171e3d009e08f82f3004210ec88182b3005e027c20c889b04d205dc0f785dd091601243548027034a00b423e81b900a23de2013c41904d210ec245819d2666158c176940b044e009c1094049813e106413482f3004210ec881889b03de122c017811f0092067410080a0809309a40d292e328aa357402482a6813f00bc17980210876440c08b81a501c2171c0b681f30afe027ca5e81ef1156140c2808329045107ce2e3816d218e07ba070c02f023e0bcc21d91030d5207cc76080e1017a3c7a08bc02f023e0bcc21d9103033a080405086a91d821d8407087551e3d02860ce802f05e6008421d91030b8e045c093816d03de17743108681044e47fc6eb80a10ec1080601782f3004210ec36c81f30b8e05b40f785dd0c421c6c9f0868126ea140c74d41ef809e1c1c0f741f385e6440c0fe411f85e6008421d91031bd64f0c9d4811f0a960044354802f03e607f618781b883e747a43b0402183e60c4401041f3825603ea0f7c007061e06ca004c009009d012602491d283d7178c22586fd0a2a141c10486768143171c28d93e1014216ba0c3c311030d06061878180839b0c44386409781ba013404b41b396c61bcc5c941b18086125c01d85fd040104962948e170fd2202409241a19d6a06347ca419f8b9200243c1804e82df137c06e410788ce0c72017c02f0a2a03be030802f0cfe07cc0f78241079206840cf81cd0d52087c9e180ef036205bc56181fd198a041c7c740ef8d5203bc809416f833e087c18483c90342073435493c32bea0f1c0d8840f02de292c5578a8f0dce06cc21b85db1c4a0c8c84c81eb10aa11742318cd5091506c60d88ac0839b171c863851b077e18820d8ccc3020e3dd20b7c3c9078e067c0d08003039a1aa40b78c57020e1b6c7c7416f8342067c00181cd081a06c410f8309079257d41e383a708620c8c9d68b1d0bb607ac2ca878308ba118c24582630efe21540b741eb8342067c00181cd0bba07ac376872710ce215c0b741cd8bba171c0e687690a3608bc29f41ef833e00bc03081f30bba0f240d093c3078e0e9c5ae8a5b16c62e44191820b275a07bc91b8b7e843f11cc0b685010b2a23820f7c06f16ba355c1238b7b25c61aa40dc81ef16fd082e2ee93e1275a2dfa0f7c10703de3e220f9c061034200bc9e1819f03e61ce449d804f0cfe001c3e7824104a107ce017867f03424f542ca824704b507362e3821e835306a456a41958dd21e0a0c5c407062220e208ec1cd1f3d01861278061023a062c021802f033e06842ef803b092e171c12286010bf2013ca5d8657254a16720c5c043130d047608e824f0cfd))) (q (q (ReplayFast.packedGroup 6 0x434c4b140f5814e373c77d8f031a1218d4249849700ba002cb0190de814f373c1108efb1a12029c78480ef9d22038e03184f922e1029e68486711b9e029c80e84ff25263aac8ad8ecf09f203846d185ff03ee14cc0278ea1046a07ea070c4f92526030c8c281f0814f1b2c68486711b9e456c76780a70a4e0174b0281f701c63a84055c06309f214ca053d15b1d9e4614750852d0482038a04fc09f1dfe08ac782409f845a08848494011813e08b4008409f9dca08ac773408780ce017428d86168067027c110803280eb051c1f7910300ea03aa019c12d013d00c635280330cfe03bc018816f0a060a7c33f809f02ee036c0434033806619fc0778031002e1a940b785030e7a2c6c0c34033814e19fc0778031002e1a9420c92ff004d005e0199075002e3b9a018c0e1014e03bc8ae80ab0d4a4ed40f880f50c7600c4231841d27621cf41e5838d04e100c694c800b05c600c48ca8e9a81574ed407a867f00064bac147829d015608a467440aba532002c9da81f101ea041c05580e4820f0dfc1c240e181de079c07093b501ea041c05380ef01c24ed407a82e30c76456c02390d70d4a0d9c231841d0795038633f816f0c56140c87a873c814f03bc08d80a70102042a053c0e1014e03bc0258003276a4a64007800b03e206dc09185030aae452a085c67f013d038608d80ef0cfe0382053c11b01de19fc05380e19d76064c09693b51ee9029e08d80ef0cfe011c09184f9010233a404f80e122ba4ed494c8531014e11fc0f840ef8096000c09780ef0b52042c2908212821719fc11f80dc81df04bc11f867f01ba024c077804709f2016c07081b707ea0fbca0f810a825f024c077823f0cfe069ca12806f01b904b600b8ffa8257048c2a69004824708840e54121a022088475f411f94f6305c0bd8c028227019c02e877c8223086411a8cba821701ac11e808e820b06ec15840879e9a08dc7a8405b80b604140378087021319fc06e405b820a00bc0c28109011200fc02d810b1f0a19fc11b8f868217152408581911fd1042e33f8fec80b700bc084803f034e022402d8041020a15240c2810b2512157433f81110226047c2d387b30f3e2024295812e823f044c7fd820d04023f2a089cf75046e3dca088c1111efe08dc7c041119f7206447de410b811219fc0178089012d042600e808e820b019c0828769264d0416021802f020a13648c2410589b252ca07dc407107102ae03380aa81f3101cac840f78a36033a055c05d015503ce5578ca10e5e330a057d46d015e02741e5866b00ae52f2072c23d0306125407880d08003087c00040e183fa000206fc1eb000102360468000805b00b400040d7832a0002069c1b1000103461228000819f4b8c00040cb82da0002064c21b0001031637780008187042c00040bf8f06000201ac035000102ee1028000816b120c00040b38c4e0002058c8ab000102be38d8000814f431c00040a1a85a000204ed4070001026e9ea800080e311cc00040678bba0002031c5df000101762e3800080af1ce400040558bf20002025c5f70001011e2fa8000807317240004033844208dc771402999ae1bcc631402384220002010cef104563bba00fcf950a9e3faa00ec5150001006e21c90b725fd006686f800b25a90036006800b007a1352008c22120f5000606480cb066200040108111002200646f5801f1a6e0714354843f1dd601742a540018212000406440058102039a000c0010446011a000c1850002074c002804f0286029c06581230072006c00e80291ab21714011401d9f2605847b7401b814e0c2c18080d08003029c0028001009606140a2817d03f20f3c7ca400180360002002c0d7003e001400e80cb0072530402b8301018e070c098401d8a92007401985cb18c2007c0a581e1025a073a019c01f29820324053801b00ae0c040194005814e061400f80c9087e001400d83cf0a95001605380cb003e00740c281d303f20324002851b024600e421f85e718c2145c02a84a90c8648a42af86eb03ca1cac0798d611e1e121c23180bf07fe02bc49180712329006e008811b00c6006c022c235009d006e031801b00220064025809b012619fc033809302364f0c9d480450b9200640da8ceb1d4a050404e80b30142169427c95c4814317740a7810b004a4e1c258811e813b024c00c8ceb27864ea402286a501763af404e80f70391026e031801b27864a1c2e48019036a19fc6758ebb0aae072a033c1a91d75018e28a801a8023006c9e193a9008a106c0da8011033e50bc6f580090226460428a85dd08ce117c0fe805b270e122c04d857d004a06ac0378d5501b9006e00e801b018a007a00dc22f0256029c01480bf05e6006420d804b027e019c75a814d018e10cc75480e48033006400d800903fe046a00dc01b00fe0064069401b803601f4067811a800342d4000401b8032106c025810502360204031801b02ea1a9405093fb0b2a0b9c914866714e1028608d807d01f6030c3bb95b502f1006e0318019020a046c040801d0952179403e80b10142006c74d40a18096199c05040b18032158405381528143046c20d804b036a03d422c817108ba16642ac94c68037046c2f2801901f6064c053815300363dbc06f8f408037029c05a80a5083606d40768133038e47bc03b868b0a0a222c2d784e109f6006c09a825903be) (ReplayFast.packedGroup 6 0x8242e28e5b0f1a21842078720805b2abc014c6db02060cc4354800b00a5009e560810119850096056806d182e11c4644402180ba155c058400f801e00f4064401f805e024a00dcaa71862002c08d80ff16f6002c08d807f01aa0046187807f00223acc0c28016802301fc0c2801107a20c7418f83d3003609a4674807b05ba1cf468b401b863e0c740c2809307a6107413483d1074e006c81d801f0e7a1c5403d929701220abc0ec83531b4205ca00fcde51bc60a6200dc325036a0f5c32682dc8023119c0c28011002f0074049401180fe3b12001c003034a00740089185002b19fc0194011803a008c00181a500c60174093809b00620064008805102464f8496a80a9009d004600e806309f2140433f8033024214cc35e8dca800700740014009861e001e05690a5037d000e00a805b00c601bc95d83a300fa368c00b804f21be001c12880090e6e0fbc0018551046e034c7cb40098012002c02780fd0622004200bc02f0741005633f80dd00ca12548ad84970daa013c7c886d5009e02a431f811d006e00bc00f833904a62d72009c503018500460e080fb014d002e00e867f0022002c2818069264e0372008c011001600b400480a3009e005400b80dd074601bc0ea8da300b2148487a8013001600bc016808f284a069c11e843925720e7417883e3055e0c6200bc00b005a010c01d84970bfa06bc02c859d01a2066c32b4011801600b400480130146013c00a8501002e19fc06e8043092e47d41898010802f002c2808013002a355400b84650136017400d401780260084352866500164b1c016802f004a10ec1668707035e1c0c9ce8641002e373a012c02d0a6d008601683130a6d0056009802d0016002401780710196028400092c70a02355402e8419002a006e01d80dc802b02f435284d906324c6c1598015002f169c07540158472022c79e8f391e6a08747924013802600b4005802f012a013c02b80092a5e02f404c8419220a43d497f8707004e02dc32b912f06da318c629932d151d004e009802d001600bc04a8009002e0224020803f0cfe00c415581a7214600b4005802f012a013c00a804908724bfc1f1941e802f00b4005802f012a013c00e80312656005c00a92ff07c63c5c1939477011d005e0168009214500563528057005a1c1c0138f2d1e56055c01440138016010c016802f012a013c02b94750012008c26c849701a606bc05184d922b6223c1558011a146036c03593268017004c005806300220f1c97f90b51a6e06b40d5947507d201340768165004a187c09d4011802a007400580ef005a368c008401581de002c00a801d0023009c00840158026002c00a81a50046007403380ab2309005600a850321e9005600a819d00f2004c016801d01c90056009802d035a06ac02680ed00f2136c0c14013801603bc016816f002a011c025801d09f2140c0f98da30026185c87a81ab01e24a4c03c801b0305005600e800b012a004e077800b078e009c00b400b803a018c01680ef0016004c02a8467035a06acae185fd0b1200ca009c02d01de01742ff8032801700b402780ef02de004c02e804b22ba124c8c28495003206b40d2800b078e03949e08d29013e00a434c80a6802703bc0b7915b0046018c01680090196015423381ad035616248c2804d035e005404f8013044a02e4010816500ee21d40d9406780e601d2016c0ef00b6019c1e480af1aba0f1c013802d1f6a06147598fdd19da08842658fda805b019c1e480af1aba0f1c23380bf013a165401681ef00ce0f24233809d0d5202bc6ae81851d82404c7e0822119da132c80440af80ce0f1c1e4818502de4a2406781a5015e4f4c0628fd31d823ffc06c9012818b019c0b783c70792033c05781b9019e069403383c702de4a241e4847d1aee119c22d93af018a035ca05825e819f019c1e48185033a03dc35480cf202600cc75d81251ff5033e0b780670792067407b86a9078e4a2406786471fa63b041248b7e819f019c1e4819d01ee00741214067835a019c00e91850065019e0d581670046019c02e851b020a123a053cc530de632da01bc01d006d01860918ebb045a401201bc0f5014e018433f803300ba04a407a80a700c20f140d2803701a2146c02785a90cfe000c24b85fd2782084c095809e806f55a402e809b0cfe00c439e80470006002c07485412b7e033c1a891d1063e00dcac280e3002103a62d285a90a3608f40f3862b063a00440b7803722e24e7a053c05d013600c407a873d025243640d380e9001e010c3bc8041041e00f433f80a70a3a2ad430582d5063e00dc271811704f218ac05b40e9a1b204a40d3806b00ba026c01880f50e7a011c00180d10a36147428f8025020e150c37082d501d209e430980b6820f16a42d29171031103d602e809b006204a41e490d9034e01ac04783c9082e04a40078041007a029c55a92fd016e1daca6940ef803a19fa06dc0db0a9a093206dcf150a9e3cea061c17f1fb50086010822d0429029e28d805d00ce1de43b4808e80bf05740ee401980323af433f90070466403a00cc0190cfe3af411d900e8033029c00c8e7b1cbe18d415a401981ea029c6e784f90a06041c00c80c3270e45e479e80db1ecd00666e780ef22b6140c2808da30bfe00640fb80ab00bd041e053867f2115017e8268f67212a419484b8f8d00be)) (q (ReplayFast.packedGroup 5 0x1dd43b9884110da1b1400c8ac2801b1a941054001800600e400080bd2146012c791400180060014006803900ba1064005811b001e2a9c6508cb516f635ac0088785000242f465b801327b62c52009c00b023601fc0808cb52a1a04fc0cc856f0766013ca288c52801f1a645608009804e00245c8400d86c62ffa002c00518de000c01c800503d20c4402e8ca1154e32d40068455022a1f6a006c429084e003c58a4005800600e4002800d0852109c00381e714f64cb460b400d862200e40a8850a800f00e4598932d149500160018039005e2a62001c01d0006002c08d808102be018c0038003000a029400690a3002a2ffc180800b00ae32dca708b15036e43d421e9175019a004c233801b16f619fc049802b242500569e2803111e50016001800b023600340038aa7196a343c3c48771003a00141878b7a801f079c5ff4007803a000c0058007015a046c00782350432013c08987aa801f02040118ce91d32005411a938726e6013c03080e1001d006635580570279001e00e800d0006002c08d8ac10d32001c10c8aae800f002c08d809b0062006411a8113009d000e00680070006007c0018007005e1d443b987db1b2a4cb459840038006046c0068007154e2c546378d950fb21f6c85e87732b8e532c0278ca1016632d2001c063001a001c02a8021154e2c5463780031b2a10a409f87d90fb642f43b981db0da6497c0eb8587196e013c06080c72b521ebc5ff90a3219e09a435c8b1b02c60bc2010c01d000e008401780ad0ea21e243b987710fb60c4407380f901062b52010c00d000e007e54c8a4b062210a40104007801a079c0c38007003a0094a748037003e00b454c8a8f1506074414387da805b53a40f38187005a00be9968c88805b0e240a8401f821e013ca748c5304e632dc315844b01be095c030801f012d00960318007003a079c0db800d023602040128aa718de2ffc20384a10fb21f7485c87711b2603040f19177219200b465b4025803a046c00681e7030e009454c8a7b084e0082016c44329561abc046804f1d7e13ec04340258102061c012400783ce061c006802d003a00bc087811b010200cc003818b030100ce6508c6f17fe16fc08c402f805e044408d402f80c6015439e8063004606dc8bb924f09fa141c0ac8084805b00345538a9903ce29ec213818700431244560400d803a00b408d800d008a00b40da8087022613e433f8060801b00b400e80bb004200341f881088043007405d8014801f0084a36400d801a003a016c00b006900a60148ac1005a0cc4014805f0d52002c09b8f7903da002419881b8805b00a4661400980fe0022014c029005a) (q (ReplayFast.packedGroup 2 0xc01c8005000202d40f380070016017408d932d0011001e5538cb506f232dc1638b148003000c002800b0236017401c8001000e2a9c650817b1969001e0008005000600e402e800b0236047c00380ad14b601fc02580171d89001e031830100720174079800b023616c408684e7000e43d406081550ede) (ReplayFast.packedGroup 1 0x600e402e80050016046c0148001016a079c003800915822a0c34c800d14b608c4189807f061e34346048eb28013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31177 : (runProg 6 (evenMask 217) (s31177,get4 s31177 0) p31177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h60 h64 h72 h80 h84 h102 h103 h104 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R (R Z7451 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z904,Z4997,Z904,Z904⟩,⟨Z1500,Z5566,Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z6388,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z159 8),Z4094,(R Z7684 u64 64),(R u8 Z159 8)⟩,⟨Z1114,Z5122,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5740 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6668,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z472,Z4374,Z472,Z472⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5259 u102 102),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5994,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z3045,(R Z6855 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z563,(R (R (R Z4724 u60 60) u124 124) u126 126),Z563,Z563⟩,⟨Z1390,(R (R Z5401 u84 84) u126 126),Z1390,Z1390⟩,⟨(R (R u44 Z2265 44) u60 60),Z6224,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3430,Z7209,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R (R Z7483 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z957,(R Z5028 u102 102),Z957,Z957⟩,⟨(R u93 Z1534 93),(R Z5599 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),Z6440,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,(R Z5158 u102 102),Z1138,Z1138⟩,⟨(R Z1787 u39 39),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6759,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z497,(R Z4478 u102 102),Z497,Z497⟩,⟨Z1254,Z5297,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3182 u64 64),(R (R Z6944 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z605,(R (R Z4918 u60 60) u124 124),Z605,Z605⟩,⟨Z1410,(R Z5434 u102 102),Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6280,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3495,(R (R Z7305 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R Z7511 u64 64),(R u65 Z64 65)⟩,⟨Z995,Z5062,Z995,Z995⟩,⟨(R u93 Z1590 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),(R Z6492 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z4229,Z300,Z300⟩,⟨Z1169,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1169,Z1169⟩,⟨Z1828,(R (R Z5844 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u56 Z2847 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z518,Z4551,Z518,Z518⟩,⟨Z1330,(R Z5322 u84 84),Z1330,Z1330⟩,⟨(R Z2185 u108 108),(R (R Z6111 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7038 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4940 u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1439 u60 60),(R (R Z5470 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2337 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3566,(R (R Z7408 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,Z7583,(R u1 Z101 1)⟩,⟨Z1014,Z5090,Z1014,Z1014⟩,⟨Z1643,Z5701,Z1643,Z1643⟩,⟨(R u113 Z2604 113),Z6554,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4308 u84 84) u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1191,(R Z5226 u102 102),Z1191,Z1191⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨Z2992,(R Z6817 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z544,(R Z4620 u102 102),Z544,Z544⟩,⟨Z1357,(R Z5358 u84 84),Z1357,Z1357⟩,⟨(R Z2237 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3351,(R Z7117 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4963 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3619,(R (R Z7430 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R (R Z7458 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z926,Z5006,Z926,Z926⟩,⟨(R u29 Z1504 29),Z5572,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),Z6402,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,(R Z4114 u126 126),Z7735,Z182⟩,⟨Z1121,Z5127,Z1121,Z1121⟩,⟨Z1736,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2708 113),Z6680,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z481,(R Z4416 u126 126),Z481,Z481⟩,⟨(R u56 Z1216 56),(R Z5266 u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2015 103),Z6012,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z3049 u124 124),Z6875,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4730 u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1394,(R Z5407 u84 84),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6238,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,Z7254,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z962,(R (R Z5044 u60 60) u124 124),Z962,Z962⟩,⟨(R u29 Z1556 29),(R Z5606 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),Z6452,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z259 8),(R (R Z4179 u60 60) u124 124),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1143,(R (R Z5163 u102 102) u126 126),Z1143,Z1143⟩,⟨(R u103 Z1796 103),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6770,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z501,Z4496,Z501,Z501⟩,⟨(R u93 Z1287 93),Z5302,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2150 44),Z6062,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3235 u64 64),Z6976,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4922,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1414,(R Z5441 u126 126),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6288,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3503,(R Z7331 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R Z7521 u64 64),(R u65 Z68 65)⟩,⟨Z999,Z5068,Z999,Z999⟩,⟨(R u93 Z1594 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z6512,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4246 u126 126),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1175,(R Z5195 u84 84),Z1175,Z1175⟩,⟨(R u44 Z1838 44),(R (R Z5854 u60 60) u124 124),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z6794,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4580 u60 60) u124 124),Z525,Z525⟩,⟨Z1337,(R (R Z5331 u84 84) u102 102),Z1337,Z1337⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨Z3318,(R (R Z7070 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4949 u60 60) u84 84) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1451,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2359 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3577,(R (R Z7412 u16 16) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,Z7624,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1653 u80 80),(R (R Z5714 u60 60) u124 124),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2614 113),Z6564,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z4322,Z406,Z406⟩,⟨Z1196,Z5234,Z1196,Z1196⟩,⟨Z1931,(R (R Z5970 u16 16) u80 80),Z1931,Z1931⟩,⟨(R Z2997 u126 126),Z6824,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z548,(R (R Z4664 u60 60) u124 124),Z548,Z548⟩,⟨Z1368,(R Z5368 u84 84),Z1368,Z1368⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨Z3359,(R Z7162 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z776,(R Z4970 u102 102),Z776,Z776⟩,⟨(R u93 Z1488 93),Z5521,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6352,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3637,(R (R Z7434 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R (R Z7475 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),Z5011,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1508 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),Z6412,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4132,Z7784,(R Z191 u84 84)⟩,⟨Z1127,(R Z5136 u126 126),Z1127,Z1127⟩,⟨Z1758,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1758,Z1758⟩,⟨Z2731,Z6694,Z2731,Z2731⟩⟩,⟨⟨Z485,Z4431,Z485,Z485⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5279 u102 102),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u103 Z2022 103),Z6020,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6905,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z579,Z4906,Z579,Z579⟩,⟨Z1401,(R (R (R (R Z5415 u60 60) u84 84) u124 124) u126 126),Z1401,Z1401⟩,⟨(R u45 Z2312 45),Z6246,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3462,(R (R Z7293 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3797,Z7495,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),(R Z5049 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1566 29),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6460,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,(R Z4190 u84 84),Z267,Z267⟩,⟨Z1147,(R Z5176 u126 126),Z1147,Z1147⟩,⟨(R u103 Z1809 103),(R (R Z5809 u102 102) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2827 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z505,(R Z4506 u126 126),Z505,Z505⟩,⟨Z1307,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1307,Z1307⟩,⟨Z2170,Z6082,Z2170,Z2170⟩,⟨Z3259,Z6992,Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4928 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,(R (R Z5451 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2329,(R (R Z6298 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3524,(R Z7369 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z7558,Z87⟩,⟨Z1003,(R Z5073 u84 84),Z1003,Z1003⟩,⟨(R Z1628 u64 64),(R Z5675 u102 102),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2586 49),Z6524,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,(R Z4256 u84 84),Z343,Z343⟩,⟨Z1180,(R Z5201 u84 84),Z1180,Z1180⟩,⟨(R u104 Z1850 104),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2921 113),Z6803,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z535,(R Z4600 u102 102),Z535,Z535⟩,⟨Z1346,(R (R Z5338 u84 84) u126 126),Z1346,Z1346⟩,⟨(R u44 Z2199 44),Z6136,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3325,(R (R Z7076 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z722,Z4953,Z722,Z722⟩,⟨(R (R Z1464 u84 84) u124 124),Z5493,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R (R Z7419 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3963 u60 60) u124 124),(R Z7642 u64 64),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5104,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1657 u80 80),(R (R Z5723 u102 102) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2628,Z6586,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z4342,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1200,(R Z5245 u126 126),Z1200,Z1200⟩,⟨(R Z1947 u40 40),Z5978,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z3016,Z6833,Z3016,Z3016⟩⟩,⟨⟨Z555,(R (R Z4683 u60 60) u124 124),Z555,Z555⟩,⟨Z1380,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1380,Z1380⟩,⟨(R u44 Z2247 44),Z6196,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3395,(R (R Z7191 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4977 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1492 93),Z5531,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6362,Z2435,Z2435⟩,⟨Z3644,(R (R Z7440 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R (R Z7479 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z936,(R Z5023 u102 102),Z936,Z936⟩,⟨(R u93 Z1528 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z6428,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R Z7841 u64 64),(R u65 Z221 65)⟩,⟨Z1134,(R (R Z5145 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1762,(R (R Z5780 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u56 Z2748 56),(R (R Z6716 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z491,(R (R Z4459 u60 60) u124 124),Z491,Z491⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5284 u102 102),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6936 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4910,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1406,Z5424,Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6256,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3467,(R (R Z7298 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,Z7501,(R u1 Z44 1)⟩,⟨Z991,(R Z5056 u126 126),Z991,Z991⟩,⟨(R u93 Z1580 93),(R Z5636 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6476,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4206,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1158,(R Z5181 u126 126),Z1158,Z1158⟩,⟨Z1821,(R (R Z5816 u102 102) u126 126),Z1821,Z1821⟩,⟨(R u103 Z2833 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z509,(R Z4519 u102 102),Z509,Z509⟩,⟨Z1322,(R Z5314 u84 84),Z1322,Z1322⟩,⟨Z2181,Z6096,Z2181,Z2181⟩,⟨Z3300,Z7004,Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4935 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1427,Z5458,Z1427,Z1427⟩,⟨(R u45 Z2333 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3531,(R (R Z7401 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7575,(R u1 Z91 1)⟩,⟨Z1007,(R Z5083 u84 84),Z1007,Z1007⟩,⟨(R (R Z1632 u16 16) u64 64),Z5693,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4276 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1184,Z5216,Z1184,Z1184⟩,⟨(R u104 Z1857 104),Z5954,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2946,Z6809,Z2946,Z2946⟩⟩,⟨⟨Z539,(R (R (R Z4612 u60 60) u102 102) u124 124),Z539,Z539⟩,⟨Z1353,(R Z5345 u84 84),Z1353,Z1353⟩,⟨Z2231,Z6156,Z2231,Z2231⟩,⟨Z3333,(R (R Z7080 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z746 u16 16),(R Z4957 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3614,(R (R Z7424 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R Z7651 u64 64),(R u65 Z129 65)⟩,⟨Z1102,Z5110,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5735 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6600 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z455,(R (R Z4359 u60 60) u124 124),Z455,Z455⟩,⟨(R u56 Z1205 56),Z5253,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5986,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3038,Z6842,Z3038,Z3038⟩⟩,⟨⟨Z559,(R (R Z4699 u60 60) u124 124),Z559,Z559⟩,⟨Z1385,(R (R Z5385 u84 84) u102 102),Z1385,Z1385⟩,⟨(R u44 Z2255 44),Z6216,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3413,(R (R Z7199 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5552 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6378,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3671,(R (R Z7444 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨Z906,(R (R Z4999 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1501 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z6392,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z160 8),(R (R Z4110 u60 60) u124 124),(R Z7686 u64 64),(R u8 Z160 8)⟩,⟨Z1117,(R (R Z5124 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5742,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,(R Z6672 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z475,(R Z4386 u102 102),Z475,Z475⟩,⟨(R u8 Z1213 8),Z5262,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5996,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z3046 u124 124),Z6869,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z564,(R (R Z4726 u60 60) u124 124),Z564,Z564⟩,⟨Z1391,(R Z5403 u84 84),Z1391,Z1391⟩,⟨(R (R u44 Z2266 44) u60 60),Z6226,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3433,(R Z7237 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R (R Z7484 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z958,Z5036,Z958,Z958⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R u49 Z2526 49),Z6444,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z4170,Z244,Z244⟩,⟨Z1139,(R Z5159 u102 102),Z1139,Z1139⟩,⟨(R Z1788 u39 39),(R (R Z5800 u102 102) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6763 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z498,Z4493,Z498,Z498⟩,⟨(R u29 Z1255 29),Z5298,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6050,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3211,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z612 u80 80),(R Z4919 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1411,Z5436,Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6282,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3496,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,Z7516,(R u65 Z65 65)⟩,⟨Z996,(R Z5064 u102 102),Z996,Z996⟩,⟨(R u93 Z1591 93),(R Z5652 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z6496,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4242 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1171,(R (R Z5191 u60 60) u124 124),Z1171,Z1171⟩,⟨(R u44 Z1832 44),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2853 56),(R (R Z6791 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z519,(R Z4556 u102 102),Z519,Z519⟩,⟨Z1332,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1332,Z1332⟩,⟨(R Z2186 u108 108),(R (R Z6112 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7053 u16 16) u80 80),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4942 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,(R Z5474 u102 102),Z1440,Z1440⟩,⟨(R u45 Z2338 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3572,(R (R Z7409 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R Z7587 u64 64),(R u1 Z102 1)⟩,⟨Z1042,Z5091,Z1042,Z1042⟩,⟨Z1645,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1645,Z1645⟩,⟨(R u113 Z2605 113),Z6556,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4310 u84 84),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1192,Z5229,Z1192,Z1192⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5964,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6819,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z545,Z4649,Z545,Z545⟩,⟨Z1358,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R (R Z6176 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩,⟨⟨(R Z772 u80 80),(R Z4964 u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),Z5515,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3620,(R (R Z7431 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R (R Z7459 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z927,Z5007,Z927,Z927⟩,⟨(R u29 Z1505 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),Z6406,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4124,Z7754,(R (R Z188 u72 72) u84 84)⟩,⟨Z1122,Z5132,Z1122,Z1122⟩,⟨Z1752,(R (R Z5751 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2713 113),(R Z6688 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z482,Z4418,Z482,Z482⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5267,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u103 Z2016 103),Z6014,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3050 u124 124),(R Z6882 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z573,(R Z4732 u126 126),Z573,Z573⟩,⟨Z1395,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z6240,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3456,(R Z7264 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z979,(R Z5045 u126 126),Z979,Z979⟩,⟨(R u29 Z1557 29),Z5607,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),Z6454,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4180 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1144,(R Z5164 u102 102),Z1144,Z1144⟩,⟨(R u103 Z1798 103),(R (R Z5805 u102 102) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2787,Z6774,Z2787,Z2787⟩⟩,⟨⟨Z502,(R (R Z4502 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1292 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2151 44),Z6068,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3242,Z6977,Z3242,Z3242⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4923,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1415,Z5447,Z1415,Z1415⟩,⟨(R u109 Z2325 109),(R Z6292 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3505,Z7332,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R Z7538 u64 64),(R u65 Z69 65)⟩,⟨Z1000,(R (R Z5070 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u93 Z1595 93),(R Z5661 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z6516,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z340,Z4250,Z340,Z340⟩,⟨Z1177,(R Z5196 u84 84),Z1177,Z1177⟩,⟨(R u104 Z1845 104),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2895 49),Z6795,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z530,(R Z4594 u102 102),Z530,Z530⟩,⟨Z1341,(R Z5333 u84 84),Z1341,Z1341⟩,⟨(R u44 Z2191 44),Z6126,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3319,(R (R Z7071 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4950 u84 84) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5480 u102 102),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2362 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3581,(R (R Z7413 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R Z7629 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z5100 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1654,(R Z5718 u102 102),Z1654,Z1654⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1197,Z5236,Z1197,Z1197⟩,⟨Z1943,(R (R Z5972 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R Z2998 u124 124) u126 126),Z6826,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z550,(R Z4666 u126 126),Z550,Z550⟩,⟨Z1369,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1369,Z1369⟩,⟨(R u44 Z2243 44),Z6186,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3388,(R Z7169 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z830,Z4973,Z830,Z830⟩,⟨(R u93 Z1489 93),Z5526,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6354,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3639,(R (R Z7435 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R (R Z7476 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),Z5014,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1509 29),(R Z5579 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),Z6414,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4136,Z7785,(R (R Z192 u72 72) u84 84)⟩,⟨Z1128,Z5137,Z1128,Z1128⟩,⟨(R Z1759 u102 102),(R (R Z5771 u60 60) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2734,Z6696,Z2734,Z2734⟩⟩,⟨⟨Z486,Z4442,Z486,Z486⟩,⟨Z1229,(R Z5280 u102 102),Z1229,Z1229⟩,⟨(R u103 Z2029 103),Z6022,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6923,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u44 Z580 44),Z4907,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1402,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z6248,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3463,(R (R Z7295 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7496,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),Z5050,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1567 29),(R (R Z5623 u102 102) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6470,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z4194,Z281,Z281⟩,⟨Z1148,Z5177,Z1148,Z1148⟩,⟨Z1815,(R Z5810 u102 102),Z1815,Z1815⟩,⟨(R u103 Z2829 103),(R (R Z6781 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z506,Z4510,Z506,Z506⟩,⟨Z1309,(R (R Z5311 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨Z3260,Z6995,Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4931,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1421,(R Z5452 u126 126),Z1421,Z1421⟩,⟨(R u45 Z2330 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3527,(R (R Z7398 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7567,Z88⟩,⟨Z1004,(R Z5074 u84 84),Z1004,Z1004⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5677 u60 60) u102 102) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),Z6528,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4258 u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1181,(R Z5203 u84 84),Z1181,Z1181⟩,⟨(R u104 Z1851 104),(R (R Z5867 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2933 113),(R Z6805 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,(R Z4604 u102 102),Z536,Z536⟩,⟨Z1347,(R Z5339 u84 84),Z1347,Z1347⟩,⟨Z2215,Z6146,Z2215,Z2215⟩,⟨Z3326,(R (R Z7077 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z724,Z4954,Z724,Z724⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5496 u60 60) u124 124),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2385 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3591,(R (R Z7420 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4050,Z7643,(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z5106 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1658 u80 80),(R Z5724 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2647 56),Z6588,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4345,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1201,Z5246,Z1201,Z1201⟩,⟨(R Z1948 u40 40),Z5980,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3018,Z6834,Z3018,Z3018⟩⟩,⟨⟨Z556,(R (R Z4684 u60 60) u124 124),Z556,Z556⟩,⟨Z1381,(R (R Z5380 u84 84) u126 126),Z1381,Z1381⟩,⟨(R u44 Z2249 44),Z6200,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3397,(R (R Z7192 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4978,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1493 93),Z5536,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6364,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3647,(R (R Z7441 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z7480 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z941,(R Z5024 u102 102),Z941,Z941⟩,⟨(R u93 Z1529 93),Z5593,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,Z6432,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),(R Z4156 u102 102),(R Z7851 u64 64),(R u65 Z226 65)⟩,⟨Z1135,(R Z5146 u126 126),Z1135,Z1135⟩,⟨(R Z1763 u102 102),(R (R (R Z5786 u60 60) u124 124) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2749 56),(R (R Z6733 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z492,(R (R Z4460 u60 60) u124 124),Z492,Z492⟩,⟨(R (R Z1251 u72 72) u120 120),Z5292,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),Z6034,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3179 u64 64),(R (R Z6940 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z593,(R Z4912 u102 102),Z593,Z593⟩,⟨Z1407,Z5425,Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6260,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3488,(R (R Z7301 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,Z7506,(R u1 Z45 1)⟩,⟨Z992,Z5058,Z992,Z992⟩,⟨(R u93 Z1581 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z6480,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4218 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1165,Z5182,Z1165,Z1165⟩,⟨Z1822,(R (R Z5840 u60 60) u124 124),Z1822,Z1822⟩,⟨(R Z2835 u120 120),(R (R Z6787 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z510,(R (R Z4542 u60 60) u124 124),Z510,Z510⟩,⟨Z1323,(R Z5316 u84 84),Z1323,Z1323⟩,⟨Z2182,Z6102,Z2182,Z2182⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7007,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4936,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1430,Z5459,Z1430,Z1430⟩,⟨(R u45 Z2334 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3534,(R (R Z7402 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,Z7576,(R u1 Z92 1)⟩,⟨Z1008,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1008,Z1008⟩,⟨Z1637,(R (R Z5695 u60 60) u124 124),Z1637,Z1637⟩,⟨(R u49 Z2591 49),Z6546,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4280 u84 84) u102 102),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1186,(R (R Z5219 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨Z2965,Z6812,Z2965,Z2965⟩⟩,⟨⟨Z541,(R (R Z4614 u102 102) u126 126),Z541,Z541⟩,⟨Z1354,(R Z5347 u84 84),Z1354,Z1354⟩,⟨Z2232,Z6158,Z2232,Z2232⟩,⟨Z3335,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z747 u16 16),Z4959,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5501 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2398 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3615,(R (R Z7425 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,Z7654,(R u65 Z130 65)⟩,⟨Z1107,(R (R Z5112 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5736 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6656,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z459,(R (R Z4360 u60 60) u124 124),Z459,Z459⟩,⟨(R u8 Z1207 8),(R (R Z5255 u60 60) u124 124),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5988,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z3042,Z6843,Z3042,Z3042⟩⟩,⟨⟨Z560,(R (R Z4700 u60 60) u124 124),Z560,Z560⟩,⟨Z1386,(R (R (R (R Z5387 u60 60) u84 84) u102 102) u124 124),Z1386,Z1386⟩,⟨(R u44 Z2257 44),Z6218,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3417,(R (R Z7200 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4988 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1497 93),(R Z5553 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6382,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3672,(R (R Z7447 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R (R Z7455 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z907,(R Z5000 u126 126),Z907,Z907⟩,⟨(R u29 Z1502 29),(R Z5570 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R Z6398 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z165,(R (R Z4111 u60 60) u124 124),Z7718,Z165⟩,⟨Z1118,(R Z5125 u126 126),Z1118,Z1118⟩,⟨Z1723,(R (R Z5744 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,(R (R Z4410 u60 60) u124 124),Z476,Z476⟩,⟨(R u56 Z1214 56),Z5263,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6006,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R Z3047 u124 124),Z6872,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4727 u60 60) u124 124),Z565,Z565⟩,⟨Z1392,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1392,Z1392⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z6234 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3451,Z7238,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z959,(R (R Z5039 u60 60) u124 124),Z959,Z959⟩,⟨(R u29 Z1554 29),Z5603,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),(R Z6446 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨Z1140,(R Z5160 u102 102),Z1140,Z1140⟩,⟨Z1789,(R Z5801 u102 102),Z1789,Z1789⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z6764 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z499,Z4494,Z499,Z499⟩,⟨(R u93 Z1281 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6054,Z2133,Z2133⟩,⟨(R Z3233 u64 64),Z6966,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4920,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1412,Z5437,Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6284,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3498,Z7320,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,Z7517,(R u65 Z66 65)⟩,⟨Z997,Z5066,Z997,Z997⟩,⟨(R u93 Z1592 93),Z5657,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2574,Z6500,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4243 u60 60) u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1172,(R Z5192 u126 126),Z1172,Z1172⟩,⟨(R u44 Z1833 44),(R (R Z5851 u60 60) u124 124),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z522,Z4564,Z522,Z522⟩,⟨Z1335,(R (R Z5325 u84 84) u126 126),Z1335,Z1335⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7056,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z714,(R (R Z4943 u84 84) u102 102),Z714,Z714⟩,⟨Z1442,(R Z5475 u102 102),Z1442,Z1442⟩,⟨(R u45 Z2339 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3574,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,Z7618,(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R Z5093 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1647,(R (R Z5706 u60 60) u124 124),Z1647,Z1647⟩,⟨(R u113 Z2612 113),Z6560,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4314,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1193,Z5230,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5966,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6820,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z546,(R (R Z4662 u60 60) u124 124),Z546,Z546⟩,⟨Z1359,(R (R Z5364 u84 84) u102 102),Z1359,Z1359⟩,⟨(R Z2239 u108 108),Z6178,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3355,(R Z7127 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z773 u80 80),Z4965,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3632,(R (R Z7432 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z928,(R (R Z5009 u60 60) u124 124),Z928,Z928⟩,⟨(R u29 Z1506 29),(R Z5575 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),Z6408,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4126 u84 84),Z7756,(R Z189 u72 72)⟩,⟨Z1124,Z5133,Z1124,Z1124⟩,⟨Z1753,(R Z5752 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2714 113),Z6690,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,Z4422,Z483,Z483⟩,⟨(R u8 Z1218 8),(R (R Z5274 u60 60) u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u103 Z2019 103),Z6016,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3051,(R (R Z6886 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u44 Z574 44),Z4904,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1396,(R (R Z5410 u84 84) u126 126),Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z6242,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3458,Z7278,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7489,(R u1 Z38 1)⟩,⟨(R Z983 u84 84),Z5046,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),Z6456,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4184 u126 126),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1145,Z5173,Z1145,Z1145⟩,⟨Z1800,(R Z5806 u102 102),Z1800,Z1800⟩,⟨(R u56 Z2789 56),(R Z6778 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z503,(R (R Z4503 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1293 93),(R Z5305 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2152 44),Z6078,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3243,Z6980,Z3243,Z3243⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4924,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1416,Z5448,Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3506,Z7341,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,Z7552,(R u65 Z70 65)⟩,⟨Z1001,(R Z5071 u126 126),Z1001,Z1001⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z6518,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4252,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1178,(R Z5197 u84 84),Z1178,Z1178⟩,⟨Z1847,(R (R Z5861 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2902 49),Z6800,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z531,(R Z4595 u102 102),Z531,Z531⟩,⟨Z1344,(R Z5335 u84 84),Z1344,Z1344⟩,⟨(R u44 Z2197 44),Z6130,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3320,(R (R Z7072 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u80 80),(R Z4951 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1462 u124 124),Z5488,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6328 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3582,(R (R Z7417 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7637,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5101,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1655 u80 80),(R Z5719 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),Z6580,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4334 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1198,Z5242,Z1198,Z1198⟩,⟨(R Z1945 u40 40),Z5974,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2999,(R Z6828 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z551,(R (R Z4681 u60 60) u124 124),Z551,Z551⟩,⟨Z1370,(R Z5375 u84 84),Z1370,Z1370⟩,⟨(R u44 Z2244 44),Z6192,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3392,(R (R Z7173 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4974,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),Z5527,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6358,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3641,(R (R Z7438 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R (R Z7477 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R (R Z5018 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1510 29),Z5580,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2518 113),Z6416,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4138,Z7833,(R (R Z193 u72 72) u84 84)⟩,⟨Z1132,Z5142,Z1132,Z1132⟩,⟨(R Z1760 u102 102),(R Z5772 u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2742,Z6704,Z2742,Z2742⟩⟩,⟨⟨Z488,Z4446,Z488,Z488⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5282 u60 60) u102 102) u124 124),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6024,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6930,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u44 Z581 44),Z4908,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1403,(R (R Z5417 u84 84) u126 126),Z1403,Z1403⟩,⟨(R u109 Z2314 109),Z6252,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3464,(R (R Z7296 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7498,(R u1 Z42 1)⟩,⟨Z988,(R (R (R Z5054 u60 60) u124 124) u126 126),Z988,Z988⟩,⟨(R u29 Z1568 29),(R Z5624 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z6472,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z4195,Z290,Z290⟩,⟨Z1154,Z5178,Z1154,Z1154⟩,⟨Z1818,(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),Z1818,Z1818⟩,⟨(R u103 Z2830 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z507,Z4515,Z507,Z507⟩,⟨Z1318,(R Z5312 u126 126),Z1318,Z1318⟩,⟨Z2179,Z6090,Z2179,Z2179⟩,⟨Z3261,Z6996,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4932,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1424,(R Z5455 u102 102),Z1424,Z1424⟩,⟨(R u45 Z2331 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3528,(R (R Z7399 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,Z7572,(R u1 Z89 1)⟩,⟨Z1005,(R (R Z5079 u84 84) u102 102),Z1005,Z1005⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5679 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R Z6532 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4270 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1182,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1182,Z1182⟩,⟨Z1854,(R Z5868 u126 126),Z1854,Z1854⟩,⟨(R u113 Z2934 113),Z6806,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z537,(R (R (R Z4610 u60 60) u102 102) u124 124),Z537,Z537⟩,⟨Z1348,(R Z5340 u84 84),Z1348,Z1348⟩,⟨Z2229,Z6150,Z2229,Z2229⟩,⟨Z3327,(R (R Z7078 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z741,Z4955,Z741,Z741⟩,⟨(R u29 Z1468 29),(R Z5497 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3596,(R (R Z7421 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,Z7646,(R u65 Z127 65)⟩,⟨Z1091,Z5108,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5732,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2652 u60 60),Z6592,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4350,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1203,Z5247,Z1203,Z1203⟩,⟨Z1949,Z5982,Z1949,Z1949⟩,⟨(R Z3023 u60 60),(R Z6838 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z557,Z4689,Z557,Z557⟩,⟨Z1383,(R Z5381 u84 84),Z1383,Z1383⟩,⟨(R u44 Z2251 44),Z6210,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3399,(R (R Z7196 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4980,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2469 104),Z6366,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3649,(R (R Z7442 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R (R Z7481 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z944,(R (R (R Z5026 u60 60) u102 102) u124 124),Z944,Z944⟩,⟨(R u93 Z1531 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),Z6434,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1136,Z5147,Z1136,Z1136⟩,⟨Z1765,(R (R Z5787 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u56 Z2750 56),(R Z6747 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z495,Z4470,Z495,Z495⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5295 u60 60) u124 124),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2115 109),Z6036,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3180 u64 64),(R (R Z6941 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z594,Z4915,Z594,Z594⟩,⟨Z1408,(R (R Z5428 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6270,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3489,(R (R Z7303 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7507,(R u65 Z62 65)⟩,⟨Z993,Z5059,Z993,Z993⟩,⟨(R u93 Z1582 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),Z6484,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4219 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1166,(R (R Z5184 u60 60) u124 124),Z1166,Z1166⟩,⟨(R u44 Z1826 44),(R Z5841 u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2841 56),(R (R Z6788 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z511,(R (R Z4543 u60 60) u124 124),Z511,Z511⟩,⟨Z1327,(R (R Z5318 u84 84) u102 102),Z1327,Z1327⟩,⟨(R Z2183 u108 108),Z6108,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7022,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z671,(R Z4937 u84 84),Z671,Z671⟩,⟨(R Z1437 u60 60),(R (R Z5461 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2335 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3536,(R (R Z7405 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R Z7577 u64 64),(R u1 Z99 1)⟩,⟨Z1009,Z5088,Z1009,Z1009⟩,⟨Z1639,Z5697,Z1639,Z1639⟩,⟨(R u113 Z2602 113),Z6548,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4296 u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1187,Z5221,Z1187,Z1187⟩,⟨(R u104 Z1863 104),Z5958,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2970 u60 60),Z6813,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z542,(R (R Z4616 u102 102) u126 126),Z542,Z542⟩,⟨Z1355,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1355,Z1355⟩,⟨Z2235,Z6170,Z2235,Z2235⟩,⟨Z3337,(R Z7106 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z748 u16 16),Z4960,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),Z5502,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3617,(R (R Z7428 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,(R Z4087 u102 102),Z7655,Z141⟩,⟨Z1108,Z5114,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5737,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6664,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z465,(R Z4362 u126 126),Z465,Z465⟩,⟨(R u8 Z1209 8),(R Z5256 u126 126),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5990,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z3043,Z6850,Z3043,Z3043⟩⟩,⟨⟨Z561,(R (R (R Z4722 u60 60) u124 124) u126 126),Z561,Z561⟩,⟨Z1388,(R (R (R Z5388 u84 84) u102 102) u126 126),Z1388,Z1388⟩,⟨(R u44 Z2260 44),Z6220,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3422,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z883,(R Z4989 u126 126),Z883,Z883⟩,⟨(R u93 Z1498 93),(R Z5554 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z6384,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3675,(R (R Z7448 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R (R Z7456 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z908,(R Z5003 u102 102),Z908,Z908⟩,⟨(R u29 Z1503 29),Z5571,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),(R Z6400 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,(R (R Z4112 u60 60) u124 124),(R Z7722 u64 64),Z176⟩,⟨Z1119,Z5126,Z1119,Z1119⟩,⟨Z1735,Z5746,Z1735,Z1735⟩,⟨(R u49 Z2688 49),Z6677,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,(R (R Z4412 u60 60) u124 124),Z478,Z478⟩,⟨(R u8 Z1215 8),(R (R Z5265 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6008,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z3048 u124 124),(R Z6873 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z567,(R (R Z4728 u60 60) u124 124),Z567,Z567⟩,⟨Z1393,(R (R Z5406 u84 84) u126 126),Z1393,Z1393⟩,⟨(R u45 Z2297 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3452,Z7242,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R (R Z7486 u16 16) u80 80),Z35⟩,⟨Z960,Z5042,Z960,Z960⟩,⟨(R u29 Z1555 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R Z6448 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4178 u60 60) u124 124),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1142,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1142,Z1142⟩,⟨(R Z1791 u39 39),(R Z5802 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6766,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z500,Z4495,Z500,Z500⟩,⟨(R u93 Z1286 93),(R Z5301 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨(R Z3234 u64 64),Z6972,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4921 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1413,(R (R Z5440 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6286,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3500,Z7323,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,Z7519,(R u65 Z67 65)⟩,⟨Z998,Z5067,Z998,Z998⟩,⟨(R u93 Z1593 93),Z5658,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z6510,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4244 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1173,(R Z5194 u84 84),Z1173,Z1173⟩,⟨Z1834,(R Z5852 u126 126),Z1834,Z1834⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z6793,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4579 u60 60) u124 124),Z524,Z524⟩,⟨Z1336,(R Z5329 u84 84),Z1336,Z1336⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,(R (R Z7069 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z715,(R Z4947 u84 84),Z715,Z715⟩,⟨Z1445,(R Z5476 u102 102),Z1445,Z1445⟩,⟨(R u109 Z2356 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3575,(R (R Z7411 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R Z7622 u64 64),(R u1 Z104 1)⟩,⟨Z1065,Z5096,Z1065,Z1065⟩,⟨Z1650,(R Z5707 u126 126),Z1650,Z1650⟩,⟨(R u113 Z2613 113),Z6562,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4316,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1195,(R (R Z5232 u60 60) u124 124),Z1195,Z1195⟩,⟨(R u109 Z1917 109),Z5968,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6823,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z547,(R (R Z4663 u60 60) u124 124),Z547,Z547⟩,⟨Z1360,(R Z5366 u84 84),Z1360,Z1360⟩,⟨(R Z2240 u108 108),Z6180,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩,⟨⟨(R Z774 u80 80),Z4967,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6350,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3633,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R Z7474 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z929,(R Z5010 u126 126),Z929,Z929⟩,⟨(R u29 Z1507 29),Z5576,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2515 113),Z6410,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4128 u84 84),(R Z7767 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨Z1125,(R (R Z5135 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1754,(R Z5754 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2720 113),Z6692,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z484,Z4426,Z484,Z484⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5278 u102 102),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u103 Z2021 103),Z6018,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6902 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4905 u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1400,(R Z5411 u84 84),Z1400,Z1400⟩,⟨(R u45 Z2305 45),Z6244,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3460,Z7280,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z7490,(R u1 Z39 1)⟩,⟨(R Z984 u84 84),(R (R Z5048 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5620 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),Z6458,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4188,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1146,(R (R Z5175 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u103 Z1808 103),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2796 56),(R (R Z6779 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z504,(R (R Z4504 u60 60) u124 124),Z504,Z504⟩,⟨Z1304,Z5306,Z1304,Z1304⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨Z3244,Z6983,Z3244,Z3244⟩⟩,⟨⟨Z618,Z4925,Z618,Z618⟩,⟨Z1418,Z5449,Z1418,Z1418⟩,⟨(R u109 Z2328 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3512,(R Z7342 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7556 u64 64),(R u65 Z71 65)⟩,⟨Z1002,Z5072,Z1002,Z1002⟩,⟨(R Z1627 u16 16),(R (R Z5669 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2579 49),Z6520,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4254 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1179,(R Z5198 u84 84),Z1179,Z1179⟩,⟨Z1848,(R Z5862 u126 126),Z1848,Z1848⟩,⟨Z2916,Z6801,Z2916,Z2916⟩⟩,⟨⟨Z534,(R Z4596 u102 102),Z534,Z534⟩,⟨Z1345,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1345,Z1345⟩,⟨(R u44 Z2198 44),Z6134,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3323,(R (R Z7073 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z721 u80 80),Z4952,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5491 u60 60) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2382,(R (R Z6330 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3585,(R (R Z7418 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7641,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5103,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1656 u80 80),(R (R (R Z5722 u60 60) u102 102) u124 124),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2617 113),Z6584,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1199,(R (R Z5244 u60 60) u124 124),Z1199,Z1199⟩,⟨(R Z1946 u40 40),Z5976,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3011,Z6830,Z3011,Z3011⟩⟩,⟨⟨Z554,(R (R Z4682 u60 60) u124 124),Z554,Z554⟩,⟨Z1374,(R Z5376 u84 84),Z1374,Z1374⟩,⟨(R u44 Z2246 44),Z6194,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3393,(R (R Z7190 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4976 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6360,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3642,(R (R Z7439 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R Z5022 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1527 93),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z6426,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4146,Z7834,(R u1 Z195 1)⟩,⟨Z1133,Z5143,Z1133,Z1133⟩,⟨(R Z1761 u102 102),(R (R Z5776 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2744,(R Z6708 u64 64),Z2744,Z2744⟩⟩,⟨⟨Z489,(R (R Z4458 u60 60) u124 124),Z489,Z489⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z5283 u102 102) u126 126),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z6028 u64 64),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6934 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z585 44),Z4909,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1404,Z5420,Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z6254,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,(R (R Z7297 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7500 u64 64),(R u1 Z43 1)⟩,⟨Z990,(R (R Z5055 u60 60) u124 124),Z990,Z990⟩,⟨(R u29 Z1569 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),Z6474,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4198,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1155,(R (R Z5180 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u44 Z1820 44),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u103 Z2832 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z508,(R Z4518 u102 102),Z508,Z508⟩,⟨Z1321,(R Z5313 u84 84),Z1321,Z1321⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨Z3263,Z7003,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4934 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1425,Z5457,Z1425,Z1425⟩,⟨(R u45 Z2332 45),(R (R Z6303 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3530,(R (R Z7400 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,Z7573,(R u1 Z90 1)⟩,⟨Z1006,(R Z5082 u84 84),Z1006,Z1006⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5690 u60 60) u124 124),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2589 49),Z6534,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4272 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1183,(R Z5207 u84 84),Z1183,Z1183⟩,⟨(R u104 Z1856 104),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2939 113),Z6807,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z538,(R (R (R Z4611 u60 60) u102 102) u124 124),Z538,Z538⟩,⟨Z1349,(R Z5342 u84 84),Z1349,Z1349⟩,⟨Z2230,Z6154,Z2230,Z2230⟩,⟨Z3328,(R (R Z7079 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z745 u16 16),Z4956,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1470 29),Z5498,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3613,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,Z7647,(R u65 Z128 65)⟩,⟨Z1095,Z5109,Z1095,Z1095⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6596,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4358 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u8 Z1204 8),(R Z5249 u102 102),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1950 u40 40),Z5984,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3037,Z6839,Z3037,Z3037⟩⟩,⟨⟨Z558,Z4692,Z558,Z558⟩,⟨Z1384,(R (R Z5384 u84 84) u102 102),Z1384,Z1384⟩,⟨(R u44 Z2253 44),Z6212,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3412,(R (R Z7197 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4982 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1495 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2475 104),Z6368,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3651,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z945,(R (R Z5027 u102 102) u126 126),Z945,Z945⟩,⟨(R u93 Z1532 93),Z5597,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,(R (R Z5154 u60 60) u124 124),Z1137,Z1137⟩,⟨(R Z1786 u39 39),(R Z5796 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2754,(R (R Z6749 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z496,Z4475,Z496,Z496⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5296 u126 126),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2116 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3181 u64 64),(R (R Z6943 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z599,Z4916,Z599,Z599⟩,⟨Z1409,Z5432,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6276,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3493,(R (R Z7304 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7509,(R u65 Z63 65)⟩,⟨Z994,Z5060,Z994,Z994⟩,⟨(R u93 Z1583 93),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z6488,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4220 u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨(R u44 Z1827 44),Z5842,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2844 56),(R (R Z6789 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z512,(R (R Z4544 u60 60) u124 124),Z512,Z512⟩,⟨Z1328,(R Z5321 u84 84),Z1328,Z1328⟩,⟨(R Z2184 u108 108),(R (R Z6110 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7030 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4938 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1438 u60 60),(R Z5462 u126 126),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2336 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3540,(R (R Z7406 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,Z7582,(R u1 Z100 1)⟩,⟨Z1010,Z5089,Z1010,Z1010⟩,⟨Z1641,(R (R Z5699 u60 60) u124 124),Z1641,Z1641⟩,⟨(R u113 Z2603 113),Z6552,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1190,Z5224,Z1190,Z1190⟩,⟨(R Z1868 u108 108),Z5960,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2982,Z6815,Z2982,Z2982⟩⟩,⟨⟨Z543,(R Z4618 u102 102),Z543,Z543⟩,⟨Z1356,(R Z5353 u84 84),Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z6172,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3339,Z7113,Z3339,Z3339⟩⟩,⟨⟨Z750,Z4961,Z750,Z750⟩,⟨(R u29 Z1483 29),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6343 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3618,(R (R Z7429 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4088 u102 102),(R Z7681 u64 64),(R u8 Z158 8)⟩,⟨Z1111,Z5116,Z1111,Z1111⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6666,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z471,(R Z4364 u126 126),Z471,Z471⟩,⟨(R u56 Z1210 56),Z5257,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5992,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z3044,Z6854,Z3044,Z3044⟩⟩,⟨⟨Z562,(R (R (R Z4723 u60 60) u124 124) u126 126),Z562,Z562⟩,⟨Z1389,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1389,Z1389⟩,⟨(R (R u44 Z2263 44) u60 60),Z6222,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3427,Z7205,Z3427,Z3427⟩⟩,⟨⟨Z894,(R Z4993 u102 102),Z894,Z894⟩,⟨(R u93 Z1499 93),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),Z6386,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3677,(R (R Z7450 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31177 ok31177)
