import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 17181212708) (lf 57349)) (node (lf 85837127663780156267462668) (lf 94563234840592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864792845495992472) (lf 810742495758942252) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 936849887965347896) (lf 6510338079) (lf 6510338079))) (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 1153040262869221412) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 774702704026288152) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 954862082686779444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 135249057988616) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854093) (lf 89620667285532) (lf 1153051261475323992) (lf 26939175854093)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 85221681618958) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919761) (lf 747674507178983436) (lf 17248919761) (lf 17248919761))) (node (node (lf 118207768879251) (lf 117660831105096) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 10603790366) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 1071941933398343700) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 8560181040999756775438) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3277113) (lf 16375513136) (lf 1597587)) (node (lf 999903581552459926) (lf 98961281417232) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548443) (lf 105564659515436) (lf 1548443) (lf 1548443)) (node (lf 123710025179345) (lf 1107999867945271376) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2885787659) (lf 3244399) (lf 1107986671322202160) (lf 2885787659)) (node (lf 57728186064937) (lf 105563317338136) (lf 57728186064937) (lf 57728186064937)) (node (lf 47833655336967) (lf 12214403126) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577847527) (lf 7969822176946659196936) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 92363808899107) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365777) (lf 954848888547278876) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396576851988690042896) (lf 1071941932593037320) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679253) (lf 8560262104693537964044) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026205551489900690) (lf 783709901133381648) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505339063) (lf 774711499985092648) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 11141341222) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 91269397528596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 130855172161606) (lf 10000375941)) (node (lf 99517413531813) (lf 5235081232) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 123156845821996) (lf 12953559197) (lf 12953559197)) (node (lf 827427) (lf 630578717843881992) (lf 827427) (lf 827427))) (node (node (lf 42334217805837) (lf 94568939094032) (lf 9076689898154307928120) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 6198817663272125448220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453641) (lf 12885524544) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 8707908112678497615880) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 11543085091) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 756691603649003550) (lf 12148170899) (lf 12148170899)) (node (lf 5973385237) (lf 1044920335097200652) (lf 5973385237) (lf 5973385237)) (node (lf 135805995245751) (lf 90169483231246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028832560988180) (lf 85766739034128) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772813353) (lf 8264952085320225423400) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866671256) (lf 16509788278) (lf 123159866671256) (lf 123159866671256)) (node (lf 3178773) (lf 90170020102166) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 135255500439656) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 7895909108658213191704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 11677532206) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 81372987424776) (lf 1990851) (lf 1990851))) (node (node (lf 25840603750411) (lf 864780748853870616) (lf 1153040265150922822) (lf 25840603750411)) (node (lf 26941055082509) (lf 6420241642551826022428) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 15033172040) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 1153003977374351372) (lf 1941677) (lf 1941677))) (node (node (lf 7822230220957885309074) (lf 864791188308672547) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322573477) (lf 8264925058224903012382) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 1044920335231418382) (lf 48934106488855) (lf 48934106488855)) (node (lf 7047159865) (lf 747675606690611214) (lf 7047159865) (lf 7047159865))) (node (node (lf 972878684850667656) (lf 774711497837576208) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543145) (lf 11274879016) (lf 4362543145) (lf 4362543145)) (node (lf 999920077649821850) (lf 936839992360697894) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3408159) (lf 7969885235038023893014) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 127554489745446) (lf 1138821)) (node (lf 990895282651873428) (lf 810743593928343568) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 972886381565771846) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869320014209030) (lf 3514795) (lf 8560118003799113007142) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 8264925054926368129048) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 963869282075770932) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 8560027915313891016712) (lf 7986815079) (lf 7986815079))) (node (node (lf 44533509398543) (lf 13087506460) (lf 1153056760107286632) (lf 44533509398543)) (node (lf 61026049777679) (lf 8264961085922410414108) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 130852286586990) (lf 1712209) (lf 1712209)) (node (lf 140753462198480) (lf 1153012773467504652) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 100615582834823) (lf 116561319460942) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 1008893184392658974) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 747682760361295894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 1153035863346249742) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 114361557975096) (lf 1409359877)) (node (lf 319523) (lf 864791188308672528) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 94563235102764) (lf 1466539) (lf 1466539)) (node (lf 141302345474265) (lf 1062977065811017832) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11476770955) (lf 3482023) (lf 140750776483888) (lf 11476770955)) (node (lf 101716168335525) (lf 83568118824984) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023044231) (lf 1008906378532208694) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 7674737322161552801800) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 954848888547295260) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 698139315498287116) (lf 5704933395) (lf 5704933395)) (node (lf 134706483601589) (lf 1153049057351761932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1253401) (lf 83567715745808) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 94569274638376) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 12349038648) (lf 6510288969) (lf 6510288969)) (node (lf 3195149) (lf 118757188632596) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3211591) (lf 127557308317776) (lf 1105927)) (node (lf 125906229469349) (lf 123151745384464) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548469) (lf 7896026214343152943150) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 1152998479547695112) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 107214597963792) (lf 9076770962947600744504) (lf 95118293049477)) (node (lf 1400875) (lf 7822131141761518780444) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 8265096213702441074752) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 819750800632234030) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 92369580261406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 1107970729880502284) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805928128694) (lf 108861181181966) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462613) (lf 10469212176) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558553) (lf 819747496393097256) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 828752501791981604) (lf 778323) (lf 778323)) (node (lf 3277079) (lf 108861718052886) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 135255903092846) (lf 11208351879)) (node (lf 96218610196615) (lf 711652309108768792) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 1008901980485697582) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 6789077433839769534472) (lf 7852597349) (lf 7852597349))) (node (node (lf 43433863667727) (lf 1008913529116033048) (lf 1153049061244076102) (lf 43433863667727)) (node (lf 90671650296583557193433100) (lf 7822194192156302082076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996941) (lf 1008922871206674508) (lf 5167996941) (lf 5167996941)) (node (lf 13503516619794991923246) (lf 101164465455116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 12214255651) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 810734799580200990) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 1107970730014720014) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007731) (lf 828740400520232974) (lf 1007731) (lf 1007731))) (node (node (lf 253979) (lf 864783491727163408) (lf 253979) (lf 253979)) (node (lf 106115288719541) (lf 1008898681950814248) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 1071947981182058534) (lf 6510321693) (lf 6510321693)) (node (lf 3178789) (lf 8707800033984021921814) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 17181229094) (lf 1138823)) (node (lf 10551816850382935736334) (lf 95662612267024) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516147) (lf 819749695416352812) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 1098987171132375110) (lf 1843297) (lf 1843297))) (node (node (lf 756688309476966532) (lf 3211625) (lf 9076770953051996094502) (lf 756688309476966532)) (node (lf 57727112241161) (lf 810731500642664472) (lf 57727112241161) (lf 57727112241161)) (node (lf 6778691661) (lf 12080234548) (lf 6778691661) (lf 6778691661)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398537) (lf 810737553727979550) (lf 44533509398537) (lf 44533509398537)) (node (lf 855780147877691534) (lf 7896071240443822080028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412361) (lf 10402988040) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 972854491231944716) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532435) (lf 1597518) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 7896161313535881281566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 936833944711200790) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 9076770939857856561166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 130854232637496) (lf 2483134469)) (node (lf 1466531) (lf 1008906378532012048) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 11543347244) (lf 4362575925) (lf 4362575925)) (node (lf 1013431976714764496) (lf 1071986464089030764) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624500363) (lf 3424633) (lf 1062968266563715120) (lf 13624500363)) (node (lf 128105521160359) (lf 10201169944) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 123157516910646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047028777) (lf 7969930263337716285448) (lf 7047028777) (lf 7047028777))) (node (node (lf 46731190509587) (lf 864785697394393132) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215908654132681343016) (lf 8265096193911231774748) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916691) (lf 9396248588) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 666610813397794830) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301641) (lf 10200743952) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 783718699374067752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 14496784472) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 135249863294996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 135253889826896) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 14362001424) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 864786791067549742) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 639585917098639368) (lf 1876131) (lf 1876131))) (node (node (lf 94568470126730) (lf 13086851088) (lf 7969930297422576746566) (lf 94568470126730)) (node (lf 15772000427) (lf 6346436651858344083484) (lf 15772000427) (lf 15772000427)) (node (lf 5973286921) (lf 123158187999296) (lf 5973286921) (lf 5973286921)) (node (lf 13429720636300764741676) (lf 7969633027961332547596) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525703317) (lf 95668451000366) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 7822194193255813709854) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 10403037198) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913369) (lf 129751902421006) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007063) (lf 810734797835190288) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655833) (lf 864783492666884136) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 1062939682415673380) (lf 1810643) (lf 1810643)) (node (lf 3424537) (lf 135249997512726) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 747687701318516772) (lf 13356032135)) (node (lf 127005875364007) (lf 6641584554839210524696) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 117659421818926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 9127198728) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 1153040265822011472) (lf 96217938911367)) (node (lf 95119232770189) (lf 783712102170083356) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 1008922871206674510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960233) (lf 127552744914956) (lf 16040960233) (lf 16040960233))) (node (node (lf 30238650327059) (lf 963875879145439267) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322458773) (lf 8264961087021922041886) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 738675560972320788) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753864851676) (lf 1044913185855242254) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1269907) (lf 1008898681950502928) (lf 1269907) (lf 1269907)) (node (lf 106115288719513) (lf 117659019165736) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 101165472088112) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 14496235568) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 11677319184) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 864785691690139692) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348696) (lf 1044949473161969744) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92369178402950) (lf 3244397) (lf 891813885987192880) (lf 92369178402950)) (node (lf 31338833158153) (lf 8264961083723387158552) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459221260487163908) (lf 123157382692916) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16040927463) (lf 1044909887320358920) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750792) (lf 13087522846) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176664227982) (lf 85767142047772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388905489) (lf 891797947497889800) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 7969885229540465754124) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 6420241649148895789096) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 1098963531296833558) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 82473304375316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3522881) (lf 114362497499206) (lf 303109)) (node (lf 88255274414894044227608610) (lf 954868679756480528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 7896161321232462676012) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214430691536) (lf 140753864188020) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 24740957921293) (lf 3219847) (lf 140753461166128) (lf 24740957921293)) (node (lf 128104447385737) (lf 8265096191712208519192) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028807) (lf 12885491776) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542568) (lf 8560262102494514708488) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 29139004465157) (lf 107213927055404) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 6346436652957855711262) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 828747552983023628) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7305586271203111387150) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945329673) (lf 783712100156669968) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 95668786282536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687700) (lf 15973179502) (lf 123159866687700) (lf 123159866687700)) (node (lf 3457297) (lf 7674674278363839266836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 130856380121176) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 702645109585575960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 8265006131814288850990) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 8559928836122088685576) (lf 1892515) (lf 1892515))) (node (node (lf 25839664226315) (lf 756694357796782104) (lf 8560262136579375169606) (lf 25839664226315)) (node (lf 8633859947400709554314) (lf 756690504405811228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 639048) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 666609713886167052) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670533) (lf 819754099167117364) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568007182266614972436) (lf 7084333437505344225310) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1098999269653364884) (lf 828747553117241358) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986683961) (lf 17181032462) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007049) (lf 86866519113744) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339638497305) (lf 92364077596712) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 140748495478820) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 1107967979624464406) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 972867685371478052) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 8264898033328603856920) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187618913452080) (lf 100067638165556) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 118756383326216) (lf 15906709733) (lf 15906709733))) (node (node (lf 95668115988618) (lf 864780749122306076) (lf 1153056758496673872) (lf 95668115988618)) (node (lf 1062944631225090188) (lf 810733699665920028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556295) (lf 117661971955796) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040927441) (lf 17181016076) (lf 16040927441) (lf 16040927441))) (node (node (lf 84022336846697872777953286) (lf 13087801408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 8265006123018195828766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 891797948303196180) (lf 135804250415303) (lf 135804250415303)) (node (lf 134156258083004) (lf 7969822180245194080270) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10478020865789331144716) (lf 819749693805658128) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101716973658265) (lf 7895990184446622285868) (lf 101716973658265) (lf 101716973658265)) (node (lf 14832803997) (lf 129752774836272) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 127554355527716) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3457321) (lf 11140464678) (lf 90119)) (node (lf 103914386137229) (lf 954857684640038928) (lf 103914386137229) (lf 103914386137229)) (node (lf 833265998702641304) (lf 810742496027377708) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054863) (lf 1044936279022436408) (lf 6376054863) (lf 6376054863))) (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 828753594659766310) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 7895981166252251250712) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922748) (lf 1008905279020531764) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547813) (lf 17180983304) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 954870333855924252) (lf 1153052360986968152) (lf 44531361898509)) (node (lf 26941189316623) (lf 819740899189112860) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 10402881584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248886993) (lf 7305658327697637818380) (lf 17248886993) (lf 17248886993))) (node (node (lf 87421443301511) (lf 1597512) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 86866653708318) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 10403102742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 9076689875064563744782) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 16509747248) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 954862082686615568) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564851) (lf 94563100852268) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 140751448268880) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 5033271307) (lf 3285391) (lf 140749836845104) (lf 5033271307)) (node (lf 57727649128457) (lf 954846689523990552) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027664488512367419398) (lf 963870381587398710) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040911047) (lf 8560117987306438590472) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 107213658619944) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 963856087936237596) (lf 35737416622121) (lf 35737416622121)) (node (lf 1835217) (lf 1098963530357309448) (lf 1835217) (lf 1835217)) (node (lf 7852433461) (lf 8707836057283482812428) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026202252887867526) (lf 810731499300257808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 774711500119310376) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1269808) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 9932505108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 135253218738246) (lf 11074117765)) (node (lf 95119098552453) (lf 116553870278672) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581245) (lf 8264952088618760306734) (lf 1581245) (lf 1581245)) (node (lf 876647) (lf 7305541231908302716936) (lf 876647) (lf 876647))) (node (node (lf 81000834017446539126980612) (lf 107213926793232) (lf 8560226100085774745656) (lf 81000834017446539126980612)) (node (lf 8560118005452542083208) (lf 6346391615862070296604) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745223) (lf 954868679756595264) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 1153049057083326472) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657363) (lf 11544059948) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308936883) (lf 756691604051656734) (lf 16308936883) (lf 16308936883)) (node (lf 6241820693) (lf 1062934733606715404) (lf 6241820693) (lf 6241820693)) (node (lf 135805189939383) (lf 91268994875406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330573028832560988168) (lf 85767141687312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 98967321215016) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 2097307) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 91269531746326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 17181769832) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 8264843990133075312664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 1008901980485681198) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 6789068426640514777096) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794827) (lf 107212584845336) (lf 8707908146763358076998) (lf 43432789794827)) (node (lf 59926672416805) (lf 6715389547731715719196) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214667) (lf 123151745400908) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 90169349013516) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230218758660702340) (lf 864791194952532022) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 95668115193886) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 1062934733740933134) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862694456) (lf 7969741115451901263886) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 972878684850651272) (lf 783718697226534928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543129) (lf 954855485617045544) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 972868789379727398) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 8560181045397803286550) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 130853024677926) (lf 1204357)) (node (lf 990895282651873420) (lf 819750793317302288) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499763) (lf 98967589650476) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 1044943975603830854) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869320014209028) (lf 3539297) (lf 8707800042780114944038) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 95667712540696) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 1008905279020564532) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 6789149491433807593480) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175837705) (lf 774708756708950046) (lf 1153056760912593012) (lf 26939175837705)) (node (lf 91276186993368266130636814) (lf 100066027552796) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 698134917183275016) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753462165712) (lf 828739301008605196) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 118207768879239) (lf 117660831105102) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633258007) (lf 10603823134) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 85222217875478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 8560262105793049591822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 118759604551736) (lf 2483101701)) (node (lf 1351843) (lf 100060390408208) (lf 1351843) (lf 1351843)) (node (lf 1466523) (lf 954857684640301100) (lf 1466523) (lf 1466523)) (node (lf 141302345474257) (lf 1071984265065775208) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624254603) (lf 3211639) (lf 1107999865461932080) (lf 13624254603)) (node (lf 92919941079177) (lf 954846689524023320) (lf 92919941079177) (lf 92919941079177)) (node (lf 126458200121538) (lf 12214452278) (lf 126458200121538) (lf 126458200121538)) (node (lf 15503777959) (lf 7969885227341442498568) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 783720904101576748) (lf 1220629) (lf 1220629)) (node (lf 26941055115281) (lf 1008892084881047580) (lf 26941055115281) (lf 26941055115281)) (node (lf 12470512451469814947858) (lf 698140415009931276) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443547861) (lf 1153051256375050252) (lf 16443547861) (lf 16443547861))) (node (node (lf 13745439023113) (lf 83567984181264) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 7084333443002902364200) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287234073) (lf 13288824902) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 127553281785876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 129756331606096) (lf 1006706695)) (node (lf 99517413499013) (lf 622608) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 8264961095818015064110) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 78074452492296) (lf 1925349) (lf 1925349))) (node (node (lf 774704907278172292) (lf 10939334672) (lf 1153049060304551992) (lf 774704907278172292)) (node (lf 3154485291) (lf 7895918118056491204636) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 116561118134336) (lf 7047094345) (lf 7047094345)) (node (lf 59930564993069) (lf 6051171644292049518604) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108525670547) (lf 864786796906020910) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 140747891376140) (lf 119311307530389) (lf 119311307530389)) (node (lf 1112522164304265398) (lf 114358739402766) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507029) (lf 756691601501437968) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543159) (lf 8264961092519480180776) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 891802896575283236) (lf 1007711) (lf 1007711)) (node (lf 3293463) (lf 114359276273686) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 17181818990) (lf 13355835527)) (node (lf 127005338443943) (lf 711652309242986520) (lf 127005338443943) (lf 127005338443943)) (node (lf 864796144030826654) (lf 11677581358) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 860261) (lf 7969669054559328321544) (lf 860261) (lf 860261))) (node (node (lf 81604190059559036492267526) (lf 10939990040) (lf 1153051260267364422) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651620) (lf 7895981168451274506268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7315529805) (lf 14227767372) (lf 7315529805) (lf 7315529805)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650343447) (lf 12215148598) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025301) (lf 8264952079822667284510) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 140747018821646) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007723) (lf 891790796242944014) (lf 1007723) (lf 1007723))) (node (node (lf 221203) (lf 92363808899088) (lf 221203) (lf 221203)) (node (lf 101717107974313) (lf 11274928168) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820749) (lf 1098969578946330662) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 1153035863883120662) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 12348489776) (lf 1204359)) (node (lf 10551960965571011592206) (lf 95662746484752) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516139) (lf 8264961094718503436332) (lf 516139) (lf 516139)) (node (lf 53332555800657) (lf 1107994370387132486) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 83572078723204) (lf 3309929) (lf 1153040263003439142) (lf 83572078723204)) (node (lf 31339370061861) (lf 8264952076524132401176) (lf 31339370061861) (lf 31339370061861)) (node (lf 5704884229) (lf 8265096207105371308084) (lf 5704884229) (lf 5704884229)) (node (lf 7986798663) (lf 828737101985349640) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035244958226898321416) (lf 107212987498526) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1071961176664260774) (lf 8265006121918684200988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523123217) (lf 738675560167014408) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 1044912086343614476) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145171) (lf 963886881576763476) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 116558836432926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603545) (lf 972862741730230294) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 9076842997451894620174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106501) (lf 3440961) (lf 134152767569976) (lf 106501)) (node (lf 1351717) (lf 12214255632) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 954857684640317484) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 1099009161364930670) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 1108004263508508720) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 963853888912998424) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575395639430) (lf 105558351347776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282128667113555558440) (lf 8560226073697495678984) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004497941) (lf 94562832187427) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 116558702215196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1153002877996924942) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 711654505045000208) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 7822203205952626606120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 14496522328) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244303) (lf 17181081620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 17181573200) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 15033171984) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 864786791201767470) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 6789041405042750504968) (lf 1925351) (lf 1925351))) (node (node (lf 774704907278172292) (lf 286736) (lf 8560226107782356140102) (lf 774704907278172292)) (node (lf 11745452171) (lf 6715371533333206204444) (lf 11745452171) (lf 11745452171)) (node (lf 7047028745) (lf 5235114056) (lf 7047028745) (lf 7047028745)) (node (lf 1639370194860736556) (lf 8707502790911056789516) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 99516071190661) (lf 1008901984982138926) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 7895981169550786134046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990910679573217428) (lf 738675560569667598) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986913337) (lf 130851414065166) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094446217) (lf 819741997224149008) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542185) (lf 7822284270745919422504) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 1071946881670430756) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 17181098006) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 6789149506826970382372) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 6715371531134182948888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 958565) (lf 101164197019656) (lf 958565) (lf 958565))) (node (node (lf 783713206178758790) (lf 878296495806578716) (lf 8707908152260916215888) (lf 783713206178758790)) (node (lf 130303739076749) (lf 7895990175650529263644) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806791) (lf 14227767374) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248936173) (lf 129751768203276) (lf 17248936173) (lf 17248936173))) (node (node (lf 47830836371475) (lf 1008911880586788928) (lf 47830836371475) (lf 47830836371475)) (node (lf 6936804533563976614036) (lf 100066161770526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 747682760227078164) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753864851644) (lf 1062927584633159694) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1269899) (lf 11274616848) (lf 1269899) (lf 1269899)) (node (lf 101717107875993) (lf 123156577386536) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843421) (lf 108862053597232) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 11006246948) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 15570108464) (lf 1335435)) (node (lf 105014031999119) (lf 819754091852234768) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 7822284272944942678060) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 1062963871671484496) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92369178402948) (lf 3309933) (lf 936849882931986480) (lf 92369178402948)) (node (lf 57728185999397) (lf 100065759117336) (lf 57728185999397) (lf 57728185999397)) (node (lf 1459221260487196676) (lf 7822284278442500816950) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16577798375) (lf 140746615554056) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605734408) (lf 774711505823563816) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959233624260750) (lf 954848888547246108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 936833943771676680) (lf 53331750395921) (lf 53331750395921)) (node (lf 16309182643) (lf 8560181039900245147660) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 702645106632753168) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669491) (lf 6641602578033813061672) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401673) (lf 1107970730551590934) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 6789077440436839301140) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 118760544075846) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 1008911876090232848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 8265096202707324796972) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 140753998405750) (lf 843877) (lf 843877))) (node (node (lf 42333143965709) (lf 3416479) (lf 7674737348549831868472) (lf 42333143965709)) (node (lf 128105521160329) (lf 116558433779736) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899528713) (lf 105558351380544) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 8707836055084459556872) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509573) (lf 94568939372588) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691421747) (lf 6420223629252828135454) (lf 3691421747) (lf 3691421747)) (node (lf 7852433491) (lf 891797947766325260) (lf 7852433491) (lf 7852433491)) (node (lf 7986798647) (lf 7969669057857863204878) (lf 7986798647) (lf 7986798647))) (node (node (lf 48932092846101) (lf 810733698323546128) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 7084360464600666636328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638552) (lf 16375832692) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3490065) (lf 7969822183543728963604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 135254426697816) (lf 4764917767)) (node (lf 1368103) (lf 702645109854011416) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 105564793733166) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 8781289765007005958152) (lf 1990891) (lf 1990891))) (node (node (lf 25840603766799) (lf 774708756306296856) (lf 8707836089169320017990) (lf 25840603766799)) (node (lf 1417261) (lf 7822176177757792567324) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 963886874261880904) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 7305577262904345001996) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136348821) (lf 864790095440904244) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593222676) (lf 783713201681711134) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716052) (lf 891797947900542990) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7852597337) (lf 6125057700878335901710) (lf 7852597337) (lf 7852597337))) (node (node (lf 828746454143238280) (lf 954849988058529808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639465) (lf 92364211814440) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 91269867372582) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 7305739397988488773654) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3539291) (lf 140748494602276) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 92369177608216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744825) (lf 8265006135112823734324) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645))) (node (node (lf 95668115988614) (lf 107212853280796) (lf 8707908156658962727000) (lf 95668115988614)) (node (lf 1062952877763674252) (lf 810733700068573212) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 43435743043599) (lf 123159530176596) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248936145) (lf 738667307924226060) (lf 17248936145) (lf 17248936145))) (node (node (lf 84023517546404981246148614) (lf 5100863523) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 105563719991326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 936833944576983060) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105569) (lf 8560117990604973473806) (lf 2105569) (lf 2105569))) (node (node (lf 10478164980977407000588) (lf 864785690750451728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288604825) (lf 8264925065921484406828) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810589) (lf 130852286480432) (lf 1810589) (lf 1810589)) (node (lf 3260711) (lf 129753378816036) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3375405) (lf 101166210285606) (lf 9518673074317735018500)) (node (lf 846763051944411276) (lf 1008900880973791248) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845495894168) (lf 810742496161595436) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6376054815) (lf 1071957876786708536) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 1107976775717486630) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 8264916047727113371672) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922744) (lf 12080185396) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 6125057697579801018376) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 1008895937198424092) (lf 1153051262549065832) (lf 26939175854089)) (node (lf 61026184060967) (lf 819740899323330588) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 108862054031430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753462198504) (lf 7969741114352389636108) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 100615985504407) (lf 116561319460940) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 954849988058906654) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 10067337238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 1153030365788028942) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3391803) (lf 2097200) (lf 1089541)) (node (lf 8191210140077751713934) (lf 1008905279020367888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564843) (lf 94563235069996) (lf 1564843) (lf 1564843)) (node (lf 141302345490641) (lf 1044953871208480856) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 80396297311661228071944203) (lf 3309935) (lf 972886377069330480) (lf 80396297311661228071944203)) (node (lf 57728185999369) (lf 963853888912949272) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736546106405347334) (lf 1008906378532192310) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040911015) (lf 9076626821371245559816) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 11274616867) (lf 12013723795) (lf 12013723795)) (node (lf 26941189333009) (lf 1008892084881031196) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728595) (lf 140747891343368) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 8781623033578455236620) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026205551489900678) (lf 819738698689216528) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 7895981175048344272936) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 12348489755) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 101165002326036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 17181491270) (lf 11074183301)) (node (lf 125905692598437) (lf 123151745351696) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 98967723868206) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 7969624018563054534664) (lf 843811) (lf 843811))) (node (node (lf 81000834017453136398098436) (lf 95668450738192) (lf 1153035866164822072) (lf 81000834017453136398098436)) (node (lf 1044936279962468488) (lf 7084261378811794538524) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166964745) (lf 1008911876090347584) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 1153051256106614792) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 13087637548) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 7822176178857304195102) (lf 12282388627) (lf 12282388627)) (node (lf 7852433429) (lf 1071941932861472780) (lf 7852433429) (lf 7852433429)) (node (lf 135805928259798) (lf 9529851918) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330573028832560971784) (lf 954848888546885648) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655861) (lf 7084369471799921393704) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 747687708499165220) (lf 761939) (lf 761939)) (node (lf 3162391) (lf 10066722838) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 135255768875116) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 85772107743256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 11677564974) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 7969660047360073564168) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863536651) (lf 107212584878104) (lf 9003056051943247773766) (lf 43433863536651)) (node (lf 59926672416781) (lf 774704902646890524) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 639052) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 91268860657676) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 107214598111286) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 810734799177547806) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003847) (lf 1071941932995690510) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693418338057388088) (lf 8560036925811680657422) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1269787) (lf 810740295393411088) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 1008898681950797864) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 1044926383417786406) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 1153030366324899862) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 134151559610406) (lf 1335429)) (node (lf 8117414155484147122316) (lf 864786790262095888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 7084369473998944649260) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 1062958374113345606) (lf 14967038111) (lf 14967038111))) (node (node (lf 92919001325703) (lf 3162467) (lf 1153035864956862502) (lf 92919001325703)) (node (lf 31338833174537) (lf 6715425574329711493144) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728707) (lf 12080218164) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 7969741112153366380552) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361882121) (lf 878296495940796446) (lf 44531361882121) (lf 44531361882121)) (node (lf 96218744414351) (lf 864776895597117468) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 698136016694919176) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753327947984) (lf 891789696731316236) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 118209782161559) (lf 123156241842254) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 1008893184392675358) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 828747553654112278) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 8707836058382994440206) (lf 3260675) (lf 3260675)))) (node (node (node (lf 73733) (lf 3350935) (lf 127555697705016) (lf 73733)) (node (lf 1368227) (lf 100060658843664) (lf 1368227) (lf 1368227)) (node (lf 1400987) (lf 963864884029259820) (lf 1400987) (lf 1400987)) (node (lf 141302345441489) (lf 1108013062084804712) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11476787339) (lf 3252619) (lf 140751447654448) (lf 11476787339)) (node (lf 128104447402149) (lf 963853888912982040) (lf 128104447402149) (lf 128104447402149)) (node (lf 117661100425350) (lf 116560447045686) (lf 117661100425350) (lf 117661100425350)) (node (lf 9076870068535266164902) (lf 8560181037701221892104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29138736029715) (lf 878297596391964716) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416605713) (lf 10469621788) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 9395462156) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 1153056753933271052) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301653) (lf 83568118398992) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505322663) (lf 783718698971414568) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 13959913552) (lf 6510288921) (lf 6510288921)) (node (lf 3293453) (lf 129752305074196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 130855843250256) (lf 1543577607)) (node (lf 125906229502117) (lf 638992) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548461) (lf 100067235512366) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 6051171642093026263048) (lf 1990885) (lf 1990885))) (node (node (lf 85771370446980) (lf 13086818320) (lf 1153055657374416952) (lf 85771370446980)) (node (lf 11745468587) (lf 8264852999531353325596) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 8265105220901695832128) (lf 5436416009) (lf 5436416009)) (node (lf 59930162339885) (lf 639588116121894924) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 86321931657349) (lf 107214061240366) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 698139315632504846) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805122822326) (lf 118756785979406) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715094462601) (lf 774706000279355408) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772715033) (lf 100066832859176) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 972867689868099620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375385) (lf 118757322850326) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 135256305746036) (lf 11208417415)) (node (lf 100616656707719) (lf 8264852997332330070040) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 8265096203806836424750) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149))) (node (node (lf 81605370723237347941498886) (lf 13087473688) (lf 1153056757825585222) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651596) (lf 8264916049926136627228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448781) (lf 14362001484) (lf 5436448781) (lf 5436448781)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836387863) (lf 13087719478) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 98966650126366) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 698140415546802196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248985325) (lf 936826793187737614) (lf 17248985325) (lf 17248985325))) (node (node (lf 1286299) (lf 92364077334544) (lf 1286299) (lf 1286299)) (node (lf 101717107974297) (lf 8265096200508301541416) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820701) (lf 1107976778201088038) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 8560262110191096102934) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 13288128560) (lf 1335431)) (node (lf 10551960982613777399830) (lf 954858784151683088) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516123) (lf 100067101294636) (lf 516123) (lf 516123)) (node (lf 12986944728738600517712) (lf 140750777180230) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92368171745412) (lf 3342697) (lf 1153049059096592422) (lf 92368171745412)) (node (lf 26940786647049) (lf 98966247473176) (lf 26940786647049) (lf 26940786647049)) (node (lf 1459212463857270788) (lf 116560312827956) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7986798631) (lf 891787497708060680) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389073414974177288) (lf 89620801503262) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071952929991475342) (lf 105563585773596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412305) (lf 747682759421771784) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 1071933684510490636) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488007) (lf 14228676692) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 117658348077086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 1044920335768289302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 1153049057485979662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 135252279214136) (lf 2483200005)) (node (lf 29140078370853) (lf 105557948629008) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575901) (lf 1008900880974069804) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 1108016360619688046) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155085) (lf 3539321) (lf 140751984590896) (lf 1155085)) (node (lf 101716168319113) (lf 10201186328) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416071) (lf 954868679756546112) (lf 5436416071) (lf 5436416071)) (node (lf 15638257833) (lf 8707800026287440527368) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190542357) (lf 107213927022636) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 117658213859356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 747682759690207244) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 82472901722126) (lf 7986896983) (lf 7986896983))) (node (node (lf 48932092846103) (lf 756690501989793808) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 7895990182247599030312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 15570526312) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375377) (lf 828743699055116308) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 127557845188696) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 5829873772398985314328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 7305550239107557474312) (lf 1990887) (lf 1990887))) (node (node (lf 94568470126724) (lf 1335312) (lf 9002947965552190685254) (lf 94568470126724)) (node (lf 15772016811) (lf 7084306414808068325404) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 116553870311496) (lf 57730333810761) (lf 57730333810761)) (node (lf 1639370194458083372) (lf 1152999579327774732) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 117110136316053) (lf 11678277678) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 8264916051025648255006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 747682759824424974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986815065) (lf 134149948997646) (lf 7986815065) (lf 7986815065))) (node (node (lf 119307280490633) (lf 864777994168942608) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542169) (lf 8265006128515753967656) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 1098968479434702884) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 747680004737122326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3440987) (lf 8560036937906308562980) (lf 1122313)) (node (lf 8486322024707362447522) (lf 7084306412609045069848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702576) (lf 7084369478396991160372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 108860778528776) (lf 7852564517) (lf 7852564517))) (node (node (lf 86871016292486) (lf 783715955829489692) (lf 9003056057440805912656) (lf 86871016292486)) (node (lf 846771849111306380) (lf 8264925057125391384604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523106831) (lf 14362001486) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960209) (lf 134149814779916) (lf 16040960209) (lf 16040960209))) (node (node (lf 47832446984211) (lf 1008913531800387648) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 864777995108745246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 85222083657748) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753864720572) (lf 140747018207246) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1286173) (lf 783720896249823248) (lf 1286173) (lf 1286173)) (node (lf 106115288703145) (lf 7084333445201925619756) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101304989) (lf 114359611818032) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 101166076067876) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 15838576688) (lf 1597579)) (node (lf 855771350710796430) (lf 864790088797028368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548467) (lf 7896071249239915102252) (lf 1548467) (lf 1548467)) (node (lf 1585320401457315920) (lf 1071971070926241872) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3342701) (lf 1062950674377408560) (lf 1138699)) (node (lf 57727112224777) (lf 864774696573861912) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 7305739390291907379208) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 878296496611885096) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 1008892084880998428) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750363153) (lf 1044920334828765192) (lf 53331750363153) (lf 53331750363153)) (node (lf 1108019665060905138) (lf 1153030365653811212) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 6715326495144419672198) (lf 711652306021711888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 6715389554328785485864) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 140747891458070) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 7969669061156398088212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 127556637229126) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 12885426192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 116559775957036) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 5239505895649074839560) (lf 876645) (lf 876645))) (node (node (lf 42334217707533) (lf 3383707) (lf 7969885253729721565240) (lf 42334217707533)) (node (lf 828755251310133384) (lf 117657945423896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852103) (lf 954868679756578880) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 8781623031379431981064) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 107213927071788) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 6715371534432717832222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704933397) (lf 936833944040112140) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 9076473702282449567758) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846089) (lf 819740897712504848) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 810740296735686696) (lf 1515577) (lf 1515577)) (node (lf 119311374647448) (lf 16509747227) (lf 119311374647448) (lf 119311374647448)) (node (lf 3522833) (lf 8707800032884510294036) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 17181638744) (lf 4765048839)) (node (lf 30239724216359) (lf 702645109988229144) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 95662746697774) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1152999579059339272) (lf 1925315) (lf 1925315))) (node (node (lf 43432789811215) (lf 810737553325326360) (lf 8781623065464292442182) (lf 43432789811215)) (node (lf 26941055131685) (lf 8264898035527627112476) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 14227767368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941733) (lf 1153002877862707212) (lf 1941733) (lf 1941733))) (node (node (lf 6641530511650192507012) (lf 12080930868) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 783713201815928862) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 936833944174329870) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 738668407435853838) (lf 7852597305) (lf 7852597305))) (node (node (lf 972861642219094152) (lf 1008893184392282128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639449) (lf 963862685005971496) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 828753601303609382) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 7969822184643240591382) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 8560118002699601379364) (lf 40134926016521)) (node (lf 1384489) (lf 7084324427007554584600) (lf 1384489) (lf 1384489)) (node (lf 106115624304824) (lf 105565196386356) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 129751499767816) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206178758790) (lf 89620667269148) (lf 9076843038133824847960) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 8264952078723155656732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029271330887) (lf 123159664394326) (lf 61029271330887) (lf 61029271330887)) (node (lf 17248919785) (lf 7969732107153134878732) (lf 17248919785) (lf 17248919785))) (node (node (lf 87421443301523) (lf 13086851144) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424645268) (lf 86866519457822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 972862741596012564) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105537) (lf 9076626824669780443150) (lf 2105537) (lf 2105537))) (node (node (lf 10478164998020038606868) (lf 94562832187408) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7084382990303170461848) (lf 95669054717996) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510338135) (lf 17181138992) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 134151425392676) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1106053) (lf 3391789) (lf 114360350015526) (lf 1106053)) (node (lf 990878240020267148) (lf 11543085072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845361676440) (lf 7822230229749414133804) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6375989279) (lf 936857584546742342) (lf 6375989279) (lf 6375989279))) (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 140748628820006) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 94568200896536) (lf 31339370061863) (lf 31339370061863)) (node (lf 140750441906360) (lf 98961281613876) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 6789140484234552836104) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 10940022812) (lf 1153055660595642472) (lf 44531361898505)) (node (lf 61026184060943) (lf 7822239228152575868956) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929432590) (lf 129752774959212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130857723298000) (lf 8707610877302113878028) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 118208171548823) (lf 1597516) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 963857187447865374) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 738675561106538518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 7969930266636251168782) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3440955) (lf 108863999754296) (lf 872488965)) (node (lf 303139) (lf 12080021520) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 11543314476) (lf 1564827) (lf 1564827)) (node (lf 123709890961617) (lf 1071975468972752984) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9597722763) (lf 3342703) (lf 1044943972181000240) (lf 9597722763)) (node (lf 89464347826477860678565896) (lf 10201137176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027736550504451858438) (lf 12214435894) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577781959) (lf 1153022668803866632) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 11275624488) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622097) (lf 10469605404) (lf 35737416622097) (lf 35737416622097)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 1153040261258608652) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026205551422750854) (lf 864774695634010128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 8264916056523206393896) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385241) (lf 12349300792) (lf 5973385241) (lf 5973385241)) (node (lf 3457291) (lf 114359142055956) (lf 3457291) (lf 3457291)))) (node (node (node (lf 738671712145571973) (lf 3162439) (lf 118761215164496) (lf 738671712145571973)) (node (lf 99517145063557) (lf 589840) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 819750794927980590) (lf 12685058205) (lf 12685058205)) (node (lf 13060808272824844976162) (lf 8559919828922833928200) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 95118293049483) (lf 107214061027344) (lf 8560262128882793775160) (lf 95118293049483)) (node (lf 1044936279962452104) (lf 711654508132024348) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 12885540928) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071986469458493610) (lf 1153052355618258952) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108257235091) (lf 810743601377476654) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308953267) (lf 8264898036627138740254) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1098963530625744908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259766) (lf 101164599672846) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84122774184073) (lf 1008892084880637968) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558569) (lf 819747495990444072) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007709) (lf 90170355744804) (lf 1007709) (lf 1007709)) (node (lf 3211543) (lf 101165136543766) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 17181802604) (lf 10134610055)) (node (lf 100617059377319) (lf 6346391613663047041048) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 963865983540903982) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 82472499068936) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789794823) (lf 954870333587488792) (lf 9076843028238220197958) (lf 43432789794823)) (node (lf 59926403915789) (lf 774704902915325980) (lf 59926403915789) (lf 59926403915789)) (node (lf 128656485138570) (lf 963886874261880908) (lf 128656485138570) (lf 128656485138570)) (node (lf 1648378493627318318) (lf 9395634188) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7822230220957885309060) (lf 100066497511478) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 810734799445983262) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 1098963530759962638) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693417238545760312) (lf 1153012773601722382) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 237595) (lf 819747494782369808) (lf 237595) (lf 237595)) (node (lf 94298575369917379513745432) (lf 11274911784) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510321741) (lf 1062940781927301158) (lf 6510321741) (lf 6510321741)) (node (lf 3522847) (lf 7969930271034297679894) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 135251071254566) (lf 1597573)) (node (lf 1302559) (lf 95662343831568) (lf 1302559) (lf 1302559)) (node (lf 1007677) (lf 819749695282135084) (lf 1007677) (lf 1007677)) (node (lf 123160269340830) (lf 1071965573368102982) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 92919001325701) (lf 3178857) (lf 8707836071577133973542) (lf 92919001325701)) (node (lf 57728185999399) (lf 7084360455804573614104) (lf 57728185999399) (lf 57728185999399)) (node (lf 5704884297) (lf 1008905279020580916) (lf 5704884297) (lf 5704884297)) (node (lf 7449927751) (lf 8560036922513145774088) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398541) (lf 783715955963707422) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403384938639) (lf 7822284264148849655836) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523155985) (lf 698139315229851656) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986896979) (lf 936825693676109836) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615985488019) (lf 1335374) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 10603839518) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 891797948437413910) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 8781623034677966864398) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 129754720993336) (lf 1409392645)) (node (lf 1400995) (lf 954863182198259728) (lf 1400995) (lf 1400995)) (node (lf 855787295240175770) (lf 1008900880974053420) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9445746397716005191888) (lf 140753058881640) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13624270987) (lf 3309943) (lf 1044953867785797680) (lf 13624270987)) (node (lf 101716168335497) (lf 1008889885857775640) (lf 101716168335497) (lf 101716168335497)) (node (lf 126457193447558) (lf 117659958689846) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908841) (lf 1153030365385375752) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465171) (lf 810742501865848876) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416572945) (lf 7896161312436369653788) (lf 35737416572945) (lf 35737416572945)) (node (lf 16309199059) (lf 10403020812) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 81373390077966) (lf 16443416757) (lf 16443416757))) (node (node (lf 48929945346069) (lf 954846689523597328) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968320663) (lf 783718699239850024) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973286937) (lf 14496235547) (lf 5973286937) (lf 5973286937)) (node (lf 3162383) (lf 134150351650836) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 134154378182736) (lf 2617319431)) (node (lf 125906229436549) (lf 14227767312) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548445) (lf 864786790799114286) (lf 1548445) (lf 1548445)) (node (lf 1876163) (lf 6124958618387998687240) (lf 1876163) (lf 1876163))) (node (node (lf 94567463469188) (lf 5100560400) (lf 1153056756886061112) (lf 94567463469188)) (node (lf 11611234443) (lf 86871887822876) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 117660629778496) (lf 7047159881) (lf 7047159881)) (node (lf 1639370194860933164) (lf 7305550241306580729868) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 99516339658901) (lf 107214061273134) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864357) (lf 774706002426953758) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 698140415144149006) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913385) (lf 127552879132686) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307280507017) (lf 783713199668314128) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655849) (lf 864783492532666408) (lf 3825655849) (lf 3825655849)) (node (lf 1827037) (lf 1044925283906158628) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 127553416003606) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 17181884534) (lf 13355901063)) (node (lf 100617059360903) (lf 86871619387416) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 116559910174766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 893029) (lf 91268592222216) (lf 893029) (lf 893029))) (node (node (lf 96217938911371) (lf 878294296783290396) (lf 8560262142076933308496) (lf 96217938911371)) (node (lf 90673421238059478307602444) (lf 94568469331996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7315496973) (lf 15033172044) (lf 7315496973) (lf 7315496973)) (node (lf 131407344877742) (lf 118756651761676) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 105564055650368) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702859460757) (lf 7084369466302363254814) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 10403086356) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443613373) (lf 972855590743572494) (lf 16443613373) (lf 16443613373))) (node (node (lf 1302683) (lf 92364211552272) (lf 1302683) (lf 1302683)) (node (lf 106115288719529) (lf 116559507521576) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241755165) (lf 140748629696550) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 9076843001849941131286) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 13959299120) (lf 1597575)) (node (lf 10551960982613777399822) (lf 1008901980485435408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1007679) (lf 864785691555921964) (lf 1007679) (lf 1007679)) (node (lf 12986944728738600517712) (lf 972891879123910736) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 756688309476966532) (lf 3195245) (lf 1153052357631524902) (lf 756688309476966532)) (node (lf 57727649128485) (lf 7084369463003828371480) (lf 57727649128485) (lf 57727649128485)) (node (lf 1459221259950292996) (lf 117659824472116) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 6912794663) (lf 972852292208689160) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389090457605750796) (lf 10940039198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1071961176664260750) (lf 85767007830044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 85221278351368) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 140746883989516) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 123155906297886) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1071941933532561430) (lf 6510288983) (lf 6510288983)) (node (lf 3514795) (lf 1153052356020912142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3506497) (lf 17181376568) (lf 172037)) (node (lf 88253503491431971867082756) (lf 105558351282192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074925) (lf 11543363628) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564909264) (lf 140753461534830) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 24740957888523) (lf 3187075) (lf 140753058463792) (lf 24740957888523)) (node (lf 128105521160357) (lf 7896161310237346398232) (lf 128105521160357) (lf 128105521160357)) (node (lf 5973286983) (lf 1008911876090298432) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 1153035862943596552) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801155093) (lf 94568939356204) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681310224) (lf 123155772080156) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8929188018558074372242) (lf 85221546786828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 675618012652552206) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 774704900767711248) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 8264925063722461151272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493337) (lf 15838961772) (lf 123709622493337) (lf 123709622493337)) (node (lf 3408145) (lf 7305739396888977145876) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 129756868477016) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 6346382606463792283672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 7896071250339426730030) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 7969633025762309292040) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 1597456) (lf 1153035867104346182) (lf 1171471)) (node (lf 15771984011) (lf 756690504137375772) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 622664) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941739) (lf 81373255860236) (lf 1941739) (lf 1941739))) (node (node (lf 99516339626117) (lf 13087653934) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 94568603549726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109332) (lf 85221681004558) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986815033) (lf 135249460641806) (lf 7986815033) (lf 7986815033))) (node (node (lf 119309428007061) (lf 86866250678288) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543157) (lf 105564391079976) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 1107975678689460260) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 828744798566744086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271623) (lf 3473755) (lf 828752495148138532) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 756688305114120216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047669808) (lf 8264961099116549947444) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 827429) (lf 114358336749576) (lf 827429) (lf 827429))) (node (node (lf 95667109314694) (lf 878297595318222876) (lf 1153049061915164752) (lf 95667109314694)) (node (lf 1062952877763674276) (lf 95667980976156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 15033172046) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936169) (lf 135249326424076) (lf 17248936169) (lf 17248936169))) (node (node (lf 47832447049751) (lf 12885426211) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 7822284265248361283614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 828747553519894548) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753327849660) (lf 7674674275065304383502) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 33537050976269) (lf 810742494416699408) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115288703129) (lf 783720898263105580) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810645) (lf 127553751547952) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 114360215797796) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 15972810800) (lf 1335443)) (node (lf 999886538786652302) (lf 98960878764048) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548459) (lf 8265006130714777223212) (lf 1548459) (lf 1548459)) (node (lf 1585320401323098192) (lf 1098992668690514000) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1006739467) (lf 3162479) (lf 1098979471933243440) (lf 1006739467)) (node (lf 31339370061833) (lf 8265006119719660945432) (lf 31339370061833) (lf 31339370061833)) (node (lf 47834058006599) (lf 105565330604086) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 7674674271766769500168) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 864783498371137576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622125) (lf 10469572636) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 1062934733338279944) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007157) (lf 1153035863212032012) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 774702701744422928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 7084324435803647606824) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401625) (lf 11007123492) (lf 5973401625) (lf 5973401625)) (node (lf 3227913) (lf 90169885884436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 129755660517446) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 5100863504) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 117659287601196) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 76974940848136) (lf 942181) (lf 942181))) (node (node (lf 24740957888517) (lf 107213658325008) (lf 8560181064089500958776) (lf 24740957888517)) (node (lf 1044936279962468516) (lf 123155503644696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 1008911876090331200) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 1153040260990173192) (lf 15906726091) (lf 15906726091))) (node (node (lf 83417800140907063963435012) (lf 1008900885470511148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 7084306415907579953182) (lf 12282405043) (lf 12282405043)) (node (lf 7852466261) (lf 972862741059141644) (lf 7852466261) (lf 7852466261)) (node (lf 13798700558169410289718) (lf 1153003977508569102) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330428896601853558792) (lf 864776894657298448) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 810740297004122152) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687640) (lf 16510050422) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522835) (lf 1153035863748902932) (lf 3522835) (lf 3522835)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 130857453863016) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 7822122132363240767512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 963865983540854830) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 5534689829625983565832) (lf 1925283) (lf 1925283))) (node (node (lf 43433863553039) (lf 819744752580083736) (lf 9076770970644182138950) (lf 43433863553039)) (node (lf 33538393350181) (lf 92369446043676) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 14362001480) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 82472767504396) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822122132367603810436) (lf 13087703092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 7895990176750040891422) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 972862741193359374) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852466233) (lf 1153011674090078222) (lf 7852466233) (lf 7852466233))) (node (node (lf 972878684850667668) (lf 10603446288) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953443865) (lf 1008898681950765096) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 891803996086911014) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 9076626829067826954262) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 8707836070477622345764) (lf 40134926082057)) (node (lf 26940786663461) (lf 774702703892070424) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151800) (lf 98961147363380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 107212853313564) (lf 1153049062452035672) (lf 9346855575561)) (node (lf 1062952877763625100) (lf 98966515908636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232104501263) (lf 85221547401228) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906709713) (lf 1153011673955860492) (lf 15906709713) (lf 15906709713))) (node (node (lf 100615582834835) (lf 116561319460936) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 86866653675550) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1044920335634071572) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248821441) (lf 7969885230639977381902) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164998020038606860) (lf 94563100622864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864792845495992488) (lf 7084360466799689891884) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338127) (lf 891813891691561016) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 135250937036836) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p32650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ae16a842e907f47ac41f525b805a162234ac2290d2a0e3c13152598e221d1292bc2290d2e098a8d9c69f236549561818260a4a70c0407e5251909a4924130524f8082470a926d1711091492e2a8836b02c5492643e87fc8aef15dc2b985e0a48f47644475245860a09822c4c6730a7e12622c3c5870baa1622921c071232149062968584a47f150424c5231871e48c291ec6930ad6129a91dc0870f4721f43d144b1839e018404b43b98d4e019425843b7876e108c1dc523980761d3291bc67b0d71472e11391caa46308a491847b3915a1eca91ac00b000e0672919c007033d48c6346805904c512ae24484aaa45f05ec3fd922d91461f22915c2bb01310df603584ae86f30df420e8378a2df01c48b75229830e18342c252278af212aa0d2c1a51f4a06e481541a5836e06f47d441a1834a004c0d04ff9a44e48a47fc8299205948a614e82a51fe9489e73d8e73053639b2912c22b00860942911c4570c0246e2910c3d907820f4c54b521f87ca0f84547521d82420572405c8a91015486e1038121225d486605380ca8447108420d860b04450e6e1d0839b085d485e23283b0a42b04840cf4895905a2252909c12102c548460ad8376a41f029c07b520b814e03ca3a6c0a7019d1d263a486550e99052e0a5920a84f708b4354827a8c7311848c142fd81ee0b3c05382fc8c6f18e42e78636903b22cc40e520d8e7a2a6a905c5f908f1482617b82ff059e0332105c1ed0415481e05380cca40b07cc0f680cca40714bc38e5201814e03d28ffc22f059e008a8f2c05123c947f6230847ca3f71a5c25251f980ba129a8fbc33f085d47d6210842d05e947ce11686a50cc947c607d879aa3df049c2b98536a3db02143f5c7eb23d722e43ce4813915a204a8f4c6b304c2479e07d888e901f22dc40751e5894a0214423c847116e1e6a8f1c013003203d28f0c2cd0621219e4598866a09f1d3c82751df8e2e17828eec45508e122c621a84728f271e4c45851db8fd2476645b8846a3af475c8ec900904fe3fe28ecc29705163fc28ebcff320360a14801423b844e08ea8eac0610125474e6df8db10eaa36d28e8c66b0996125a8e7c7ab0fd9473638985e0a3970d3433680350479472616680ad01e5471e8e3810f02023d2a8e3cec902123bb28e2c72f0ee9470e090815e81ab061c306822481a3034400480d4911b119c44651b9a37218628e0c1e908b605ac10a51bf83d211740748216a37b1cac3928664a377186c8dcc475236f221c4448836844307bc11047898ada121e43787e282cf1dd43bb87110cfe19920b0c1610016059a242c22b007e1a0c1b482b504ad026e243841b0909026604d800701311e1e00287890f0d46d636184e68fa302ac06744b380de12ca2c0c8b30fa112ce24485810d4e12ca8d9c22d07460ac413c51af80a2042c8d79014a36319b411d51af8216013c02491aea33b12248ce51afa322400a8d6c5510b753e4e1a3842e9efb122434e84b09ef70cfc1d94f798242068a3acc7591f263e443b08f7c8eb31d647c587571ef11d663ac87551ef520864518820895b122425651ab859a0bd244fc8b7113d46a66b285e0a34f4694448484390fa210a8d2c8b90fd51d2e388874aa3470d2c20051a1877e29c2256c57b0959467e34e9196a33b15ec25847f3808a0dc40b147918f221fca059c1f30165466e05780f4a33312242565197891212ba8cac6a323271aac1895191891246428c3d1611aad1f9e12180228f331f9c30d879911151f7e8c387dea3231aac257518f845a09ea8c6c1250339462e090819ca23317d488c5189889608228c3c8bd10fd46160ac814b0045460e1668316841317e41045181891212ca8bfc4890d5612ca8bec22d0d5609ea8bdc441090545e642087ab915a1eaa8bbc443090545b60f6916c90af22f442b47c391461f0a44cc8ad113145d62f9917388921dda8b8c8b9107d45be355827890d722f4435485b8f7622023cac79510b5201e45d880690df1e4c436481f90de222440f515f83da457a8b6c441041545ae421887d0fe145a621f914ea2cf206445987d6a2cb061c0f0515f8bf6457a8b1c83f117222428b0c1ef03e603d28afc44f041545761668312a2b719243a3435586720d528acc43f08f9455e1fd847ca2ab0fdc88f5153877610a418d5151845e08c4217514f859a0bea8a6c05f012a002407a514b8f2a1ee408b47d590621eee45d87d48f2f1e5c3dd51498802404a8a3c241088a0bd28a2c0f10445450e41888179176205a8a0c48b091a178289fc33b06ad44f62c885270a8d44ee2d3902aa273149c2b65137867e44d61668445085d44ce223814f08f144c652080e913ad44be1058207088e058a896c15503c522360f78185044120e63f480fb916e1fd207cc0f9002203ea3c2c7991071191e3c2888d0c8d44ae1f9808d03120782406c8bd101944a60908022a24f07bc11145558a5a1552892c82f224722f43ef512187ea447e21e847ca23b111417b511b8c8e223c45b888ca233112c10547db88aa10d40f3831f08ea02e441b81ff0f2e1f6a88bc1e7017207fc08b91158faa22ec3db51138bfe186a888c65b0c96113c2fd847904121de40a78730841307b40a8820888f307b4104447788f2102423b510f83ce17a421a81fc8c3f07a430084570429187630f85c30c3944361e4845308ed) (ReplayFast.packedGroup 6 0x26b298dc677047645ac24c53198d3e19f498bc08904ee095c89b8254a62b109417d47ef807e09423e1c7c30fdd4c4e2a88162a56f00e424c823d0a724ada988c68d05220982978c0fb115e495c00c92f0916f1a5c02e830509e622da97cc03725f122be34b805d01f622bc1305163861e1a948c748b3861e22ca2a7d163225d152e2a7854aa53f016c94f530187e211f2360c6c126014c3e22f847ea61b00cc2769308a61718643df8880a613148442f885d22e24764941527780ae4a141839276a60f0cfc1b9530585aa1992926d24d25094c0e1838a12a60302a416c52ff850e21c297ec46309054bee969912ea2f319bc04f803305ca030c8bc8496a3a313ac8e852f98a82125297bd13708094bd63dd910ea4db016493652f388960832978c37f034544be019912ea5df19cc24c52ed82de129a975c66b10f94ba61818260a5cf106c1dd478b8f1603b2972c69b0d714b8e34c86b8a5c3110423c52df88c608728a2c38322894b7605580cca5b70d0409452718d3649c2623cc6702ee311a96cc2b300c6025296bc69b24b11e2e3d9878aa5ab493425352d390522102968c60b043d4b3e0329198a59b01947be52cb93de14444f852ab9b9617828a9c46522a54a9e21483baa53b13b424b5283892e18ec2525163a2c647a292ac0ab236949468f4866b006e22448b88498954b165c2d68aa4a4971a2c252521b80aa0c0c3468260a3d319ac35951b18d4646028a2d1fb075b0eb492b47f58fea097a897c4ed23a122de45b91faa22f1e0404d48bd88ce22ee3059126917317d410348b7909e1ffc13048b38d4a09da456d141254d22a60f6921a911307b489748878876445a43ec68d23d121ee34792508117016c045487783ae492a43ac04b253921ce027925490e301749414863844e46c20fec1e703f908460f48210842f07a410b4239844e08e211fc227047d08de1138236847b089c11e41ff83ce07fa100c1e7040107e60f381f883f7079c0fd421983d2086210ac1e90429084e0f4821284cb08a4132425f8452097a130c22904c1218623491449077133c955411f9076047a3eec83b0fb91ef641d87bc905b2224443478f905a1e3a3d2c82d0f49213643e884c8f9721f43e547ad90fa1eb2052c8a901492156454885490a322a442848039152200a3dcc8a90f7120664598818900322cc40047bf91761efa3c6c8bb0f19214e45d8852902b22f440a481b917a206a414c8ad10c114ae45c852a8f5322e43d4433d916e0cf23c1c8b70f05173643d85cc904f21d42e6482590ee173240ac8710b991efe43985cc8a57218c2954419904e10623d3c82908311e364128418867b205419e411f8f7e047a052c7a7014900163c680048f171e2c00247838f0600123c7c78f00094b2634b805d09ea129293ac1ed24e94b1e35184aaa50b015c94252c583b248aa92bc05d24ad0ee624483b886fb12241be51ef891a47ba8fdc05d23f503560f780d4a36b122c8da51bf8c0e46fa8e5c29b239545662309158895b01bc256519d80de467288cc1ed223104a60f8812885b308bc16c4277845a09da13ac22d04e9139e24584e6840b07b4102420783da081a106c1ed04190966115825884af08ac12b42538456094a12ac22b04a909ce1168272869308c41a44537891a14da128c22b04a1087e0f7821e844b07bc112421d83de08728d9c06d236545f6038917ca587008c32b827690f305f401142ff8c7a1ba217cc2f9083e0bfa415c5cd083220ac43c52c18d4e465a955c03725554afe0ae8019019547a614591e8a57b019495dc6a3232d4ae62448579077144de23291369057222441552b78696058a3ffc82d0ffd49b6147926ca56b0e5c21751e984520c148f451e7a3ce1aca959c0af01ed4ac600480f6a48f491c35952af845a0e943548274a4c308b493052278d4e489a956c88110cb22ec43252ab8cd648fa954c7d508dd1d2e35483a50e954a9e8e685e1024e14da952c07122fd098e1148262a4db08a4346926ca5471124217525184524a141849250a54303fc042516f845a45ba94fc561094d4916114924490db173443688b310e945be1d1916ea53b1a3492a529b8156178294cc06b23014a5e33586870d654a560858084a4c31aa493048958f4a22543595293912a1e92451c1d31145498e03792628a97152c2f052918d3a12be2448065095d4a3e15e86b8a51b122403884aea5171aec37448979172225a3d7c8b70f5d228645688a08da30b9433784ef0da148be02881ab023a48ba944c7f5066549ae0e8926aa45f0e3c2b5922f24ad229e0ea88a3807a025a411c6e90ffe20b445347c9917a208c20c47a18f92228c3d0525584520a2492a52878d761b3a942c68f0a021292941c38324ad4a060ea927f807a024a93ec7110e8d49ee116916ea4f3071c04b455b8aa217022abc5570ba2156a93bc0ed0f66212a93ac5f9040d203e21483108feb203c3fa5273883e0c42938c6b90c9a1d12937c45f0762107423e47c5916e1f12936c38304c549ae2be83a7034149a61b585510e611b4635d86d0a4cf0dac0b05265823a05ea931c69d2339492632b8659004522be18080f6875b492442643ab8e2a10ba13cc3ab075a10ba045c693247a15ac426873f10fa22ba044c22d04f100060448001011549861d28278a4bf00b424c4f7983923de292ec7bb0fc1)) (q (ReplayFast.packedGroup 6 0x193c244948705ca13bc49c548783e207b469d8d330cde095413e82a905560ab469c8d0b1a8200b426980510d161acc448889322e21e8c24c80870a7206a40db815f1a5151e6210842d05f6350c69b81f103e63514a42822d28f2008c13e82970c9e095469954859a8a350c3338421085a0bec69b81f1084e07cc69a8313060a52041718d330456008c2448d3b00ba12e443e548183e207cc496892b004551e6343866703e207cc1168023091234ec25c86b3111e4764a40947929070b8c6995481845a07c40f9948104fa0a8c685803f0046193c12a548183e607c4343822d28fa008c2448d3b09724a14a3fd1611a4d51f6012803f008a342c69484d324a21acc2a288931a8e1e8c341947b036e34e41549472a8f707cc0f782df01ea349aa3cc4891a7651de25c8934a8eb05b410951c58bee11248e2547386d2094aa38c0c103fd51be13383f3058951b637691968d5b09ac356546b8d861782a34c22f045a0c42a33c5f9015e1782a32c5e92771518e8af80412831065e0c881970045509e1b89426a8c30b4c18b545f8bce4fd288dc6dd0dae199239bc7270e5a1992390c7370e421d8a366c32b00f2046a365c6cd0d96446aa2ec4670c1a0664110545b8bfa333aa2cc6550c921cc2a2bc5e92871515623381850439514e3068187043d514630681870441513e2338195043951361339217058a10a437b8312a89717a4a1c944990b61862a23c5150bfe51162f494392887216c30d544181ba145410b87df0c3950fe30e81170f7b1ef4445543d842e50ee3ef8618a83b16cca0e5439887602e40ff54378c022deaa1aceb30976434aa19c267062950c613683b6a237446c35946bf8d7e139aa17c44f0ee950b629385930a8d50062fd9400a85720c423854198bf65062a14c14f06f15086219831f2841509e3418258a84b17ec899431987e609b415e43158632109418a542382a249d2a10c2cb05d9507e13383b6a83b05442a953cf87ae4f3aa0dc5f5226550662278478a7f317cc9fc54178a6a04a2a0ac46122ad504e221877f134150462218776a81f01a4139540da13a1db484f540b88c245529fcc77f0eed1c5e38b8536a3170e8c036918a85df10dc19d83c1046a0d4c9fc82eea8131a0412953a98be24ea2a03c267062550163be809aa8071a0c3408778a803113c3bb53ff8dba1f449dd53fd889e08229fdc2ed06ae4fe640c8808a7ef10441ab53f589c213c29f9c6090c694fc62a885bca7df09bc90b53ed8dbe4fae36c8664a603117c98053e987de11f29e3c44d278d4f9e1208372a7cb0cfc1bb53e38be61dd29f0c5f5223211e402080c70286008a9efc81d0fc54f1e2f993c6a7bb1a9413a53db80d20c5a434c53102511f763ee8868916b1e1445a53c78ef64f1a9ecc2f50d02095a9ebc24127aa1db417b53d584820dd29e9c43f27654f462968582a79f1c8c3b153cd8c1216d431953cb82aa0dda9e4c06900454f1e3708776a74f0ad49d353c58c1622329e1c44327654f062cb861ca77f1a9c25553bd8efe120a9ddd1cd0e614ee609981fca76f10a417b53b582b611e29d9c46109054ec623083168a9315242f053af8bea4b829d6c16f07214ea630493a8840304f410053ab87f6026a9d4c5b10c654e9e01f8096a74b1a9c25753a38d06094a9d0c4e70bc14e7e3dd87cea73b1dfc9ce511f88be0fa488f539d88be45da9cdc04504a14e660b4873307694e5e1338310a72b19f412953938bea45b29c8c5f504154c4e03791989343117c1f88480933b1ee43f247a78cee4cea271c9ad134203a44ce438d85264cea16fc04b020a020216ec1b726721fac00041758242072c0209312814b089c3ce879b234a03ec8ec823b24ae129425382df05ba0e341c481750f4e1e1c27180a4a253019c894538f8d2e0982951c731067e4a8a9c6d33b021647b29c5c06922c51fce2a887f2a71300ac08591ed26e146be04391af00014e1e03592baa5df151497748b380d222ca9c2c44108f94e0e0b88786a70300a4268923ea6ff010c12a4237869a08da9bec2950cea0d4404087eb04794d7e022935ea56f19dc95b537b8c1a449a9bcc00704ad1c5638a8348a6ef09dc89b8088a6eb01b41d18088a6e70114341837104ad4dc6336933aa51b1a94946536f8d16131c015936d8cda22529b5c02d010d4da632d864b0e614d9e336868726424cea950c02700964a829b2c2a922dd225644a80848aeb15d42b785e08f871f0c11e53638cd64d82923c68709e6491a9b0c499092e17ac293882589e221544125319855a4c62922c69124894d7e15b867d26bb0d9c12b535b8d2221ca9aac34f26a94d66037919ea6af19dc24b534d8d22009c07f934ca6ab19d411e529d8cee4a729a9c68f004e043427991e4a6a30cfc1da534f8d3a0df23e1c7c302814d36184808523e209829a5c67d0d714d2634e86b8a68f01b498c53458d5609da9a1c84701054d0625f86b2a67f073c8ea5247a48e129299ec05f014e22ba99dc03105c208ea99cc037069a08f2258c03f057212c299bc0590706098a99ac57b259d4cce3418256a6630cfc23283b4a65f173c2c2532d8c920952995c445229d15560aa8554a65305fc8ff532780c2073404b5325857200fc0319318a64719f412a5321a34a2244359531f807219dc91f834d108a1e4411e531b852e133c98d531d8a1a) (ReplayFast.packedGroup 6 0x525c71c4d9d9c6e1db47194d9980a2129a6a5cd9d2916352a2c4c2a3005a19ac41d84990b1214e46d3918b021646bc04281a91b32013c0f68deb24ce35ca6ccd18b0216021402891af036606a40f881f3045a45bc1548d991af2011ca4c4d9983da07bc6cc518b83da34a46a3836b02c206a40e48087009a34aa8b7c1ed03de042c8d78085035206cc028916f1b33462c0b0836b1b3145be6bc916f1ad9526e0f881ed008a057aa4cc4890045525e33f87110eda38dc6f786bd23e5525670a876d1c2152361428dc6a91706cc8d75343a47a06ac9a1548983e207bc2bd819ea90f092c17a548580a2013c0268df31bb645bc6c5535d84fa0a9414e8df126ba371aa41c4ed2919520614681bd010d49260f881f3249145e61848dda9ba3174c2ee8cd518fe1cbc2ac49ff8dfa37f2274c4e91b4524f608784ed13fd13a62748db6810301340d580808dd3027c08080c289d3108421682fb09d21ba48bc8d11127a00f417284ef1ba252046bd810f13fd51b6352946d04ed520627792bb184635e425c86f91afd374695d8c231ba251e66d584b91b6951de4ff810f1b59374601f803d28ee1a646e89236a8ef07b457384210ba610ac2ee837b0ab2300c09e8c2a9ba307b4573803d007e1084215808f057629fc1b98133180524f601284210856342c01f803d290634cca3b8d410d32374437c893d246e023c15d8a7f1a720dcc1ee8c029ba334a469984210ba610ac2ee8d4706f615646e854778cde0a5c43191a511224aec69d84b90d161aca8bccd2f0dd213a40128421085a0bec085947728f245e444a947da2c2358244ac0510cce0a8c263868b112945e608584bb22f151e695d82e51c1613bc2698c22a8ef1ba4a45810b05ca108421682fb13fd4e060f981ef24cb0c3c07e517989de45e2718c67d269138a644d8843092d38362b58c2c9bcf03d418b4dd18a8a0d446034811a34a2042374c42d084e1ba46a1d161062d229642688a49a3f0e8c91a4d1783e207bc0d481b7035637246c383a30339344e300943c9a1f4a4c042490d809a06ac93246e99a5e108421682fb0dd2520c486494f860e0404199494d81fa46a2374c6e91b7123de34f82768dd313a4022803f004a108421682fb0d7623dc4a68d0b1a5219bc3748d3504ee1a1434f8d41054651f2374c2890dd12536172890d89de30c247bc045007e009412388f705ca07b4277866f0da22fdc5738c0311360c144218497093604f46b98d0f055a134c6bf48f784fa1aec022803f004a342c694866f0dd234d41568d410d0e51f2374c1f303de0c14348804f04c21fdc3fc87fd22e222843d193810dd234fc07e8d270a020b7c69d81ab095a34aa274c421085a0bec0f8842703e613a4689822b0466242c68b80230912243447b82e5290e351469d8d35290a0c4c1828d410572342c25d894c91ef122421681ed084e350c7188e0d1a3e0c4c6f38305129e030447b4d1f8d1e00cc13e82ab055a347c714810b09760144a484d63a52647a2486cdb7084210b417d81f303e2344c11580231a2e08cc2748427290e0c4c4864d1389d2108421682fb03e2109c0f98d632906344c6e88313045a008ca3b893d09de51e46a087031a9551dea4181ed11e6350c05d88c29ba3520c0f881f3290252544868e311ba20c146f3822d0046195ca3b82771c5209f4a44490da90207cc0f780fd03e207cc929822d121a008aa4ad48103e607bc6a2830701fa349aa41d4952906350aa4ac2e105ca3742929d253060e0c0c6f452538bbe17642e985dd1aaa0c148d44df983e607bc07e4d63884210b417d8df91ac634da274c421085a0bec2748df91a6e345c6b1cdc705ce13bc6894d179a6e37e4210842d05f607c40f9822b1216008c24484ef1be625f425c84bb1bee0ae468b490b83e207cc6b144e989d207c40f9890b05c60b94699822b0046122469d9253127a34f4a46c4b512f9494e21085d30df61dda70dd1f10109358e12a822b0c9e008a485c421085a0bec70d84e922c2242a68ac45708e5344e0f881f3126e24e4011493d89d613bc69e490b885a07c421381f303de0c44a40890d004624ec4858d13126d24360f7893d12722434689c0e909de349a683cd0704fe0a5468a4d079b8a0a24689492d925a0a5c1458dc4925b373c13f8de489d3108421682fb1c3607c40f984e90046379c1158dd104fe350c32c87a70fd203ec49691971c1924b60f981ef0d2e017449644e9884210b417d8e1b1bce350c37281f303de122470680330d2e01742748dd105c219dc13f823b1a0e1fa2274cde70912383402e86970066193c0f981ef04aa09f42748e290572347c08584bb010a1e6c683c0fb125b4ba46b144e984fa379c2448e0d00ba1a5c0198d07085a07940f68427097219ac9298843109a126424b912f094a129c2f584e90a4e180c3df88590a0a035c181831111ee0304496525380ba1a5c0f981ef0ffa486c6b1c26124a6358a70dc1f103e608b401184890c9e52346a18e0d0066386c6e8825504fa0aac1568d1f1c52042c269949380a21a2ca48c66b1129386e170893909da386ca3b86f91c51522633b82e100661224706891d0566347c25d9488a8ef1224a3b8e0ca91b1224a4382e30ce224e42778d3b007252346a0868b0972523e14b932110c552361718939291713bc27586f91a795226028938ca90f))) (q (q (ReplayFast.packedGroup 6 0x13cc19e8d971a12028231dd35f00a221143d2808501060a2431d81a903e207bc6b981ab037236246f1926b033e37b42ae86931b3118ee02888450f4a020c8d9930909e61bc48e7833c8a8701440138543051237743cf879d10be020c31d88410f561ba46ac88b31c0a20ae27985208c7706a40f881ef092e125431d85391b32526c2ae8d77033e06ac6c6479fa2e21ea424b86e90c76356425288b309e638122a1c1f303e208ac0f6808517422b64491879d004645c4022824b092a35dc09e8bbe866b0ab415b8ddd259245846ac41f7804e368c8c78e3709d20ccc93b80a30cf20b6c17083350f3a1e6c3cf917123b220a40fb85430de225ec13e82b7105637fa4bdc90b008a25ec29084f31bfe35e4a3992ef1c2125ee19e8e0525de51cc71945438bbe17642e985dd25563724028897b056246cc9308d87247a375a0fbc3350f3603ec3ce8da305c2009c8c78e3709d20ccc93b80a3053e150c41581f692f737149648d2290574d4c8b880270bbe17642e985dd0de2125c31d91e509ea19068b091a883ef45c417082db03da372c37884971c1e190433992451c22377c6a382ad1af22b6405b81f68a87368c14f918f1c6e0ccc93b80a300a2013c6ef8dcb055a27b219acda305c20b6c8c78e37066649dc051833500a2013c0268ddf1b96363c156890b236601146ff8d79053e06dc00043359b460b84013918f1c6e0ccc93b80a3010a020c144829f066a377c6e58dff23664d7c6c781ab1af10cd66d1829f231e38dc2a1852110ba4764252868f066918fe3788dd28a87368c14f84f3066b368c1708333231e49dc05184e90de20cd419ecdd31c0a4d7c6c04335825607b458b813502663742051c1f103da07cc0f78d411a3a386470580271c6e130402884ed01460b846e7822b162e25ec4be80b7004601146bf81f70f3a02140418289053e06a40d58de52326380a0fbd1710f0e04c424a40a39a82347470c8e0b1c6e13b402884c1004e07c40f681f30146373c1158b17184625f40118045049635fc63f8133027a020c41f8494814713b402884c1004e0a54042879d0f521ba4a3e40a1809a04740d580830f3a1e6c3cf91710f521f144098497092a030c062817b02f20cd431f86410a8614f409e80a3014207dc3028457067a20aa93bc333233e36d26becd7d037a35da933d2e50b09349637e8d24a39f06ac6cb51b1804e46c46f08dc50f4e45ac94e51b1804e013c042879d0f36469407d92450f4e374a8c7c333231e36d28d7c1f103da01141b381d702b9467614f8e02a327347c6ca518f8dfe13a28c5cd351bd2377c6a58d549bf30c4c6fc516f8d1e47928b1c6772719389e14a829f1b91387e8e780c29b9b20e49224d9d8056009c6994d47808a509a199c3331a8e352626984cb1a35351e19984e909a6367269fc0c113e9343e216842703e607bc07e919306f933566b28d811b2e21d408e81ab1bd205ec1bf918e8eab4a5c7134685809601346af919d1a9d16262d991808667368c68882a30b1213a46878e370eaa009c199868519aa1a2c71c91e51fee13d4691d1611aa5335615186af0bbe17642e985dd25564e249b3804f009601347078ddf1ab6363c459916307460b1a342ce370546009c34294931c0d1a16115802703e207b40f9912f09da153c422897d17b22c5c34587a50046091c8d7804518fe04cc6bc43339a2213a46d185891a1e1d5401382a303e207b42e985dd03e612241998e170d0a37341158023008a44bc27685531afa211458b8cd5026a1e948d7468585464e249b3804f0096389c6f193811abd0cce2748da30b12344468787551c6e0ccc6cf8d0f09d2368c68885890eaa34fc71b8489004e0a8c3428891112645c43d18d47225e46bc04081a929123642342d29723d21a143448d231c6934fe71b83330912009c15186bd0de61a8c69f879d0f4645c44498dd904561a046a38665225e47a497786891c3e1c447104d4783e207cc1158023008a44bc6bd4d3f804e46bc95080850352013c02694891b124e046a74333804e0a8c170937127121fb43f8804b009a204c3d18333235e0c040d494891bf2353a3aace37054634fc8b78d471a6619b40158d490f46224c35986870d1235143aa857923613526a3d8085035201346a44d47854645bc24481f103e608ac3408023004a01146948d4728f602040d48d49a91234aa6a3c79d0f4645c444992ef252e47a46a38d450d121a3435e8d491a6a1c448f9516f9a761a2c71dc051005a524271bc111021634f2687cd111b4638dc687810b1a5d38e6028936e9a1f13a437a8da3054638e46a28d3b005a4a5c0288d0e9c730a8c71d8e0f0d1638e271dc2a30d0e38e601391e911261e8c04280511b5538de6d18d11054616246d884e90dea45846d1842d0842109c21583171c6e27ac50792530d56463c8bf919d0af20ed415483ef05ea28d418f89fc9c6f04140858d269b3b1c046924d6380ba21f26a5c09f0202140493b4d238af246023adc29726e11d2e2bc874a8eab0a8c6a48dd727124d9c027804b1c6a37b49c08d688b13368c274875b0eaa0a8c2c447559a461db4692458989d2368c3b08d630b1245c444891e91b4613a43b08d630b1245c44489297005a1d543ad868b09d23674a4a86f31c7612cc6a54d638eaa1d6c3d18893252e36746b1868b0d1a525424486f31c76) (ReplayFast.packedGroup 6 0x356c7098e0f1c120c241c7856318912d766dc81ef16ba357c6b48561071e32ba5aec3090a02311c5ae41f78bb210b4213831b0bba160c6c98d4f1b12363c6cb8d9b0abe0c240fb4d338076025a42fc2f310bd34a6003803b0141348e2b58c66925b24b46fb948d1bb5348613e80988f8719d41a887c29a3b009c950809f1a3703ac3cd4d19856e4d2212fc289060606c41c182df23e2097a685c42d084207b40f980cd01a2010c17b4d0789761292682c03b01292f660f881f3045a01c40114bbf8cee00e48f6823a8f5f07b4068417185060212061c1f103e6030a075c2290f5e03ec12f80eb02e21e0a51fc5b50955284614184d90d1a4db2500c303142127b633382910d6525ee6fa8e1d248a37824a6cdfd051237ba49ecdfb051237a2491d1bf1217449423948d19bee131c6f9489f8f3e13dc27a8e0e905701c49a24829901620d23d4c4f71a891e7e2ef85d90ba617746ae91a909e6356a3adcda31b6a0a2c6d0463f8c7e376c1518de48c7f0a241488df689d31bcc6e1433583de272c2ef842d0bb2109c2e985dd062e27bc4f180e91aae35748d4925309e601c46ad42ff860a4a2492241f78a02319a062c0a11b4634bc080810b1aa2017c68840a3814612e42678e088147028c70540a189d202843808dc2814712dc71240a181420bfc05184e8814302840628da3085a10840f68d2f021e0cd415982ab05ea07dc2658dcf05c224f2290c75b0cda4c8219ac335099607cc0f880c5045a14840118da31a5e043c27688d08a4318fc6d18335018a028417f88b31a5e043c01f84ed225e210442288290f2214843ad8d5309ea372a31fc0c528da0bfa19ac4e9018a028411682ff0de222cc6d18d2f085a07c421081f309da0cd42448023007e0bd46e782e128ed0cd66b08e0b096a13d466942ff814203146d181f103da18fc3cf827d055e0aac41582ff1a6635046a28d39007219b42659297112245c48d28499047a472c29c834b1a5200f40b242ff9b460284062863f0f3e09f415782ab1056108421682f52322227c17f833509961ea217fcda30142031431f879f084210b415582f504fa0abc4159191021e0bfc500489f9c16373c71584f305c213b4614482b9a7a387470c8e011fee4d9c26784b91c2e381c95c87571c411e7e6d680a1018a10b421381f303de1e7c01f92491bce09da3cfcda30142031431f879f085a108417a919105fe30a45d184ed1a660a5c6a042ff85fe13b461184b50996382a3cfc2db10be20ac3cf485f807e242a415c82b099621766a082e11b9d20ae4159191066920ae24e87a91a66350417f829717b51ea608782e109da373c6e992fb10551e7e69e82e11fed18ee34f863a800713cc27680028c7f031434f80a1056613a431dc6790d710cce6cf82931b4d031606280fd018a0ccc9c38daa866b177c2ec85d30bba34ec17092aa818b03146d68da309d218ec19a92530de218fc349875b0fe2210c89746939ac20c0c6f2463f9b8a0c0c6a943359b5a368c31d810f084e10b418883348c77109c21683111b5a368c69a8d2702120c0c19a4495a492465a19aca111426142c5074333884210b406282f51b5a368c69784b5021e07b40fbca3f138203044fe40fd885a109c6fc40c59b5a07cc0f8822b014200fc01180c51a5e07cc0f8822b007e520c01140c5891236aa061c22b007e008a051c6f31c4502866d1842d084e07cc0f7918f24ee028468d8e071c6e125470e80a30626378407e83051aba140450940a3a31e028468d92771c0e01440168da31c6e34f419980a3018603147fb84bb22c503166d1918f066649dc051869f092a10b421382ad1a8609da061c05104fa0a5414f8ff71c024d7c8d992611af6364471084bb26850286061802d014249dc06284ed03ee34ea17fc3351a750316061927705fe34ec2608da3231e38dc2748333014618ec34780c48c7701448f284a505120a5414f884f1a6a34cc69c87a526be46cc0418d29035634aa17fc4ed0141030e6d18333231e49dc0518d2509d102862748da30666463c93b80a30142342c37882fe800712d40198521261a217c00187a901850bfe68c84b50066043c0f981ef1a4213cc3478d4b1056343442f885d01fa45c444f830105fe125a2a1c3f9057912566d184e90666463c93b86f10145028626680a0867b1bc470740a19b46463c71b84e9066649dc05180a11a76014401686f126120cd62798d4483ef13d4a3f40c58de23512050c1f701421084216823305ea308a050c1f71b46463c1999277014613a42ef842d084217642e985dd01420bd495580c504fa341c71391b324c2361c2c58e0d1bad03169a9863e814307dc0138da3231e38dc274833324ee028c06280a104fa0ab46ef804f010a1e743cd87a901f61ba4922854281432f64682802703ca0a2414f8ddf1bfe1a7c13b808923664d7c180837f1b1e02846bc40c5a31e07dc0138da31c6e0ccc93b80a300a20cd4424884f22e21ea43d286e9018a0214041827d05120a7c0d48cd309e6125429c813529360cf46b988b31a990cd6028918f03ee009c6d18e37066649dc05184e9066a0a7c04293530f3a1ea437489ed0a870ab43cf433580a2009c19a85430c761a4c94184f309ea1e7e37885df085a176421385d30bba07cc0f7831312991a4e028802703ca1a7c13b808923660c041bf86f1261a)) (q (ReplayFast.packedGroup 6 0x3714335868d0d65079690280ea81db03ac07681e5005a48143d780430082001c06182db094a46944318d9e894b12940f881ef0f3a21240428087020a06a46d5868b094e15748b0819f1a9a06ac6a744a583e607bc028804f0096377c9328d5a83cb030c6db8df300a21a2c0f2949103da07cc27d41e580a207b40f981e5004a03320f2c1ed03e603343458d03016a030c0f281ed008619ac6e380d105b6218c3f487f123b2210c25284a7092e1384301850f26c503b607580ed09fe37cc6fd8051240a00943458d03016a030c0f281ed008619ac6e3924701a20b6c43187e90fe2476442184a5094e13f427c936289ff177c2ec85d30bba041408884ff10ba46a4348920490bb1a2c02880b5018607940f7802d252e2244447917123b2129425384fd09f248149b180072402340227fc0c303da383c90280d1004a010c16d8dcb252e469c43140ed81d6030c0f881ed03de03b401684ff1c1e4a5c3358891112645c43d18499010a000429c8049009a06a46c7819d074637fc0db924f1af113fe0618db703da07cc028868b23ca02143ce879b0f4645c48d291d91126129c42e887309fe218c43dc2db01a521ce68486030d1602d406181e50086374c3359357268213849b0485d81864a5a27fc1ed03e6212c6e944fb804a2172076c0c3085a109c18980ed009e13fc6f98dfb10f613ec6ab485d8056371c425c2f301a51a46003916089ff03b40758db9009e030c0f681f3248a0bfc3fe82db0f46021401280d281db03ac0618db703da07cc6ef8e391b8a0bcc02180d281d703b407580a1085a109c034831309f503ae6db80eb0de6385425d80c5148d13ee0f780f881db03ac27d8e0b01da13fa31fd13113d609a450744ff9a76356c70784d301864a843d18893252d13ee0508049018a030c34884c709f6009c04287a311261a2c06191e889f71a2c26380c303ca33fc693863f0f3a1e6c8b891d9094a129c27d84ff09ea00b49b147b38cd6125a3d8c69710e51a466db8df71ac2350425d8d4b1c561bcc71746459aa64a146e9463b8a024792274c6f51b6d03ae06280a100ea030c6db807100d603ac160863b09d20cd231dc075014201c407582c1084e01ac21683110092030c6db86f50c7637946e28ddb0c8a34d231dc0a1009218ec6fd8e2b1ba63514322c4d3271118ee6ce91f501420124062863b0ffa1e8c042864506122e6434884d310b91a462698df68c771a44922826106670c246ab40eb814201ac038806f0092031403a80c31b6e0ccc162863b0dea03ac6fd8ddb1aae37dc69b84d3269903ae06180eb0f6235946b092eb1aa91ec631f879b0f4603ec449869310ea4d6c71546939bca4a5c6f440eb8186134c322802d1a8236546f28693013e1344075464589a6358231dc075014201c419982c5084e01ac216831100de0124062863b0c8a1ec46b084d91ab91ec603a80c31a9235046ca8de50d263864013809f09ae03ae0758e250f3646bc0408d7e8c8b01ac03780710092030c3228d411b2a35846f286931a391916038806b0c8a494c507475b9aba364469e8de10c7e009c04f83031a35191600a8db70d7a1a0400b86a30cca01ac03780710092030c3228d551a9e349c3468027010a1e6c3d180fb112648c43598d690cd21c446b3464580e2030c31f879b01f6486c6d0463fa54234ba31dc0a100d6030c6ab8df71a6e37d426c92a10f3a45c48974333866637dc69b80a100d6355c0388ddb0092030c269934d01da37ea199c0a1084e01ac21680710622031406180ed24a6278a076c4e91b6d030e6db827d0c76030c31f864503ee0284038827d0c76030c32281f701421d6c31f806900da10b42ec84270bba1ec41518e0b1b2a35843d980ed06660c5c715858b1c5a0c1c69147b39c16140427a8e2b0dea38623d8c63b018618fc13e864503ee0284034806d1be6355c468850109ea37ec38ec6f51be919163228df7053a371a322c2a3052a373a061c0c31a2103b635e863b04fa10ac2ee863f0d4a1d6c9ba88d105460a547058d611b2a373c02881050d0207dc0508d41002e001c013809f23e6095c1b383691afe1c7408e92af060203b43d887b30f0e212c3228d0691a318ec3ad827d11a2362c6f98df7290a0a743458dc7094a1a040fb884f0142031469b87a5000e009c041935d035635d23adc75b054a0a8c6f8475ba33a37da31dc63b04fa19e4972463b8eb6030c13e863b03ee3444050806d00de019c378893d129a24b46f982891bbd25366ab82891aa924b60508067084e01b42168311018a1404509925322f1217e8c58dda8eb71bf40618d110eb61a7c4a6475b8c7609f40fb80a1000e4c8c33c8257002e030c688842708561d6c1da885f0dfa253242fc42d084e01a413a86f1062d1d6e1158679085617741b4871d27d507de02181f68c77030c692863b0dfa376231dc29513fd0cce2168427255e4f6c93041f78d020bcc12a40c383ee368403180c304fa368c050885f066507de0618da7050e368a061c27d1a4207645ae80c324c218ec8e940c39a4207340ec827d0bb217740fb80c30cf2499c96640c396ba07dc24480c3125907de5ae91611a4209f43ad8679039a17642ee81d90b0610b4213842b03ed2d7669081cd03b209f402f806300ca1d6c2ec85dd0b0610b4213842b0cf207de37892e506360eec0fb8da116ba) (q (ReplayFast.packedGroup 6 0x112c9f0494d929a19941a19134929b09ac376915c927b18042cb81770ada187c2e2943a925b05ac30f48d18bfa17a430c48cf87c611da3c4c7890429227e20d82f690f70f1c23b4875842e267408c4873888e082242fc60502da085242ec5990c39212e3be91768f53182c3cfc7810c691e4623293968b9b13842f585cc8ed7061423383b08ed310a420e824105ed1d6e1898317014e4f223aac445276e0dd23a5c55f1e751c7628481168dcf02ec0ff469380860bcc12c4395805a19ac3458395010e1e743cd917123b212642c88d98872b1a2c016866b0b4e167c96a849887270e5420883928d231aec37346478ed21dac323464582461c5231fc04f262118ee8b891a5256d13f601c8677093112560308121038e068a215c42b092a0a8c1488f60892b3dc41448f648857393c728828b1cb10cf6727827f1c990cde7ae8f6105063942076c1f103e603b219ad1e704c10bfe33584cf10f90b761fd82bc81fb36c425b8daa81870b7406180651a521252075c093012a076415f40c38186344469480fd085a109c90280eb0142018c02f8311066a0bfc6d1433580be354217fc06328f236841818a0e85bb030c68841e5807219dc11d40fd9b6e1bf46e140eba40a0312061c0c3066e13346d640c39b6e03ac37f81e51b560bfc8b0848901fa2f64061804f00963552061c48901fa2f646d181f303e20bfc011822b066a03ac6db80c30de20b7217fc33501d636dc24480fd17b2368c06181ed03e6012403586f110960b7616e82ff03da07cc6e9887b177d0bfe0f681f310f60bfc5df8dc4866b07946d180fd1b6e03ac061842d084e0284062801709fa0cf45ec806b066a0c4437892532362284c3d48d26867b030c07e8da303ca028406284fd009236dc0758d3b004e02143cd80fb085601a46ef9245067910ae062842d084e356c3788e0f113e0c5c9814335818603f46d181e50142031427e8049002e03ac216842717b201bc0358311005a02143ce8335085634d46958d2704be34e2215c42b084e0ec40f7863b1b123554276809f119e27649c18a2c8c77191431d863f1a9d0cd605080c5018636dc15b86f1066919166ac863f89da280231dc42708560ef41c183b109da28b227ec049002e381c5ec806f00d61d6a0f2c02d01fa48140f244fb80d24802252c2ad03ed0b7608884fc83cb014406180c5010a1e6c07d80a11b4603ac6db86f1066e079424e80c5014207bc16e863f0f3e290219bcdb70dfe03aa16ec49d10be494c9c741e580d236e49228da081fb368c00380a10086010401280eb018636dc216842703ca03f434f84a5066e1a4418b827705620b74028869309f606dc04386850f36476432244fb800e028402080251b0213ec6a6868f0c751a4e7028d5909d31a3c2744685866606dc91d87f085bb35e46e58d5b1bfe19dc08282dc8c8313cc8b744a581d61bc46db40fd894a07946db80eb01861bc40038ddf097600946f480fd0d1e3554274c1050c7512960f28db701d6030c19b86ff0de2096c012800701fa12946ad8d5d116e3592252c04f04b60414042879b01f64764922897b2592383a19bc6ff0976133470343338cee4ce213dc27b134604d44dd427b827a04dc4cd41e5800e467c075c0eb09a636d2076c22b0086008a075cdb5005a03ac0768007240903b619b81e51b6e03b437a8de1009e09ec06184e922c235740828e1b10e909ee38e8db681db0cdc33580ed01d601d4061842d084e0c4c13d8ddb1bf6481402182c11a1e0ccc5d6427ba2c2494c13d804b094a17660828084894b1e6c3d180fb11264c44349427b9aaa09ec027887c866f03b424480eb00e22f6402084a51b46041419b91611a990cde946848917b2010c35580710cd6030c082827b066e1a1c448889324a246943d1854110ba021c8b0868489fb04146ae44fb9aea04146a644a581d603b42448bd90086010433581e5018636dc43984a51af64a5c37a8d80894b030c076848917b203ac02080430cd621cc03884a50f3a1e6c8b891a501f61f1424c883b257601c42448bd9008619ac42e804100ea10b40f6842709f60c5c415917d058e0fcc1d184fd1b8e08f409e8a5889fb1aac3428071252e33542ae917e89f7035c19b44a589122f6402080430cd621cc3558071010a000402581b90d0a4e0419bd29704f7177c2ec85d30bba19020f2c0ed01d6030c01681e5000e010402184a509f6368c27e93810cd621cc94b91e91ba6360434482dd1c6a38141d2827b06021d2c420884510261e943c88337000208f423681a923451d2e94b92ef107638cc3a5875490e7001c0f78891112645c48d287a309320214000804d035221746b68d1f291235f242ec4ff1a2d13f600384fb0086010424480c31b6e07b442e80d105b621cc3ce87a3234a224c431929723d235c434492ef09f921ce042804b1aa121760f7884522e21e944488085000247a4025804d03521a246a78d69075e48d227fc137047913f66e98dd71baa1af4388867f23e513ee0f78111020e48046ab44a583ca001c2528111020e461a252c0eb03ca0104003802d01da030c25280850002013c02681a91ae63624a4481b91bc5129607581e500860104006802d01da030c3d18893094a13ec0278a1089f71e8c449879d22e212240618db70d2635cc35e86a325de47a46f586890cfe37b43888664894b) (ReplayFast.packedGroup 6 0x3241024e27812234cc01e82049b9f400c7a28309203d3656907821c999b472490582fa92eb111423e8cd086830d04222847d18b225d45ea83252026368c406833f085e33341da86a904ee01a4a278f4501b62de2666d013101a0cfc03682770d3e406c14d82a51fe639c412593292325203612d82751b2a1a7c152901a8683111423e8c5912e625d47138241057a0afc6668c9d067e0ecc1d88d3906e61a6c1a080610e2219ec01e80230cca07cc4064ccd888a11f462c8e2704820afc15e8ccd153e0f44809900506060c147a390310de2017c8c58d9d8076024a666c44508fa31647138241057e0af44ba808f011a32dc6668b791b9e036c7a28f431e8e0c141c18f531e6a1bc41a091a8999b3164a288ccd259a331406f8513093e3d2481c86ff1b39389e222847d12ea2f541928dd52026368c8018c9d051a0cfc1d88e7100c2464c0bf8e26a44f01e41e68e72a423017c9088090a437017c04a9211801203ca7f8d21105320a347f852119cde0a047365009a0120a3c1468e7aa01340241528e6ea40b1f74a1651f590361f4a8c9c44500c202441259192a3db01840d151e780760bd2713c445085e389c0a991fe849b09343aa51e58016068a8e9c46308f9473e03180889edf3c4474b80ff1edd471e19c837aa26b11a489a4d658dbe35928d8c0c905e944e62c99138a35f05ac1c851a9a3fe0bda8d3c07b0b5e07126c6c5f91b19468e23282cd088a09041f5826705ee457437882bea33b114c1e4847290eb03743038874a32700f41b95191a3220f7c1e48bcaa3232a641e38a7886830d040908372a2fb10cc8be46d586d20bda369d2a903f118f636a863d0da51da63708768a31f02d48c5c24105f1461e16580b9064e10d423a87db1062178c403877922ff1b24176517d86e610bc11982c905d145e66c880dd1c4921e6a1288788b9720a4a10430ba246036c18585cb042d45de6d48da50f19382e70586e6a2df4974373516381723b9a8a5c24706e544be11983749ae74aa43734879a25e0fb443c8d73166e310405c832d22630344773487990f244ba6b9d13701861b246b98da290f32cdc19f8879142631cc6208cfb0bda1f6a43ccb37086a1b846398d7308aa21e423a512f9962114c59b8435079621e42394aed88de280421a8aec9ecb10d4373471d81ae1c72726c1d1044138e622b8d909c6f490c2c34e358fc20842719c7bb065a38aa717c231071135d66d19136901b0b44217430b83d2448c406830b0f9121e641887bb1ae9060e0c188789c5b017c04a4e2b906211d2713c445085e0dcc12591fe9c4b452c3f24e238a26127c2814e2181f23d12153c07d0d620a9a70ec45d042d386e0f88341226937ce0788df29b0f036c22e8d869c33508470bc80b0fb136e607c8db91e8d385612592069c27482c003874c9c23449c0538d9e9c1f05240ab80229c1b0f8c1e58a989c171f5423a4e09a24a11d2703c45707c6242c42f4e05950a0f8c7744e03888e4842700d125042d37fe1f083e314f137f622a845716c137ee1f18a889bf305bc0e04df784ba0f1c8414df58852107c2168de49be703bc0114df186ea0ddc6f7c04504a90e261a0802286170c2c1c482109bdb07dc1bd4deb84d203c418a4de9865e0cb45d347978f2e20da6f3c3131bba0c5a6f2d151260a10ba6f1c45708a62dc26f0c327065a2fea6efc0432431372e22a8dca9bbb01a40444ddb841611e4020874c9bb31f5423b4dd798b22f541928f4517aa316464e940f1bab097419290029ba709041604dd1a38e3b9c80b81031e89373e8e4920b228d372e2298c4a9b9304347734dc7868610ba674cb310dce33a26e2c34306f5363e2228d8e9b7336e463480dd16c136e606d80df171936c648591c09b430b3c07b4d9f8442449c03380f69b3b017c17e4d9b8032068a6cbc32f064e2eda6cace712006364e03182729b23037430382169b1f0bdc1aec35d085d36360ad820c96bb17e45ae4d8b87c640da6c4c50f27e9361e30282169b03036c0b582109aff119c2174d7d84821da41b94d1d888e34726bdc1770c0a08526bcc44504821da41bd4d778f0a233a6bac6e719dd35ce1978327065a2fcc6398c41048235c6166911c9adb0f7c23b4d69888e11e26b3c0df19ed3596222824d1ac30b3417b4d5f817a1b326aec6eb0dda19926adc32f17e5356614a938c9aaf00d49be439589720e5212fc04f04bd27b634689ec9aab07b4a334d538bfe51026a7c04f2901353601c931a9a971a2c9a04d49855a4d1a2a7c4cb0a9d0c6604683189a8b14b4a0e4d438a1a517a69ec60528e9020601480809a7710e49dc4d39888a4f5211bc035046d34de018929c9a6b00dc91f4aa58b522a920f5c05525d1047e0f5811e99ff10ec67f4d2b80724d5a694c05d271d349e03794889a4b1a0ca394d2389a2496a690c03725dd34762fc93b49a370a2c90d4d178912489a687c46311753426280868f060e4a2a430c1ef10c11a4e22082088c8b1a04349436386c61912683c44327f1340e2fd942e9a03118ca284cff8bde51c266ac5ef255251c2624c60b0b6e18ca623c5ef08e61f54a384bd98bd210e42d6861910b651925d6c20b28c6033a5aec4790416029c8c24a4182b20832509c44902aa1cbc1bb4a1184ce485a500c433065a11ba4ffc5ed28711b9e2f786e68aff1a9c2bf918092f7))))) (q (q (q (ReplayFast.packedGroup 6 0x48447a2430b950a120c7388463061625d2636cd751a05147e969851e9513298c03c8adc88b30b6422c8404950b34cc01d8011019525d65428079174d226611c80d090f30b6443c83f91ab5174e2e983f519d1172e2e5899c86832bd45fd8a89176e31b403c813513fe4e7c1a0445985b20fdc6cb438b8e7a4eb216cc89912ea17ec22381ed047250648af946302920e2c19f846728ba454421786c101521de416c87270cba194c0118745032a0ed21c5cdcb12ea457c05a941902563474a128db9047233a42238c7308b20b2c6688433133a383441888331b4a36a48bb85810f26359c38f8abf196233ec2d381c107161d8a89dc5350bc137862238157229536e66f088999132365c55f8cd107c636e24cec43308e922665cb8c7312ea50640958d1d0bf644cc55f8cfb0b4e447c658889907a205ac3e681c091332264891899d172d380e3978e02a25f1f8c80fc581038137c638f812b285937864ba844723a5369e6c0937f06e536061b9868306ed35fe19f8d7e9acf201c6d3878c99d3378480f8c5895db04aca0c468186ea1a046f8499d9b0232c2089c99d022525d659b8ce912ea31cc11c901f08922bb405c82cb1ace0cfc22c918719a1407e1938321183d33a622489750efa47143b986c9203e372c21d80b906420b2c6748e179c2e0bb280fc97508921df43ba85e30ee61b248e2823917f6318c05c8ce90fb221546c48c689d0b019c0ce4d6788760dd41bb82330256359a702c3e500f207126d3c339225e0ba26b3cd9503f125d64ba8b3695db08e40688c1f185e21e405d8e0492eb1cbc2248e85047231cc89d80b90642365c6b38cd108aa25d419f919115da369c7748f47203e20c490c8467100e01048be519199a20f8c55f4d679ace31ca4bac0b91c1a25d289dc23918e6307c61d8879086a378422a8a8508ea1f542eb501f9dd23d1c9058007243140262758d2a9d1f0f940e14e8b8c1a06641124e85887a474c742445988b232c2742cdcb18e61cbc21e8e84861722645cb8b3705960c8421d830b0fa627fc67d4e858efa11fc59b845f11320b2c190843b19d21f4c5cb830b861632c2674c43b13fe33a26fdc73d0a4e16440bb856c9bab1aa43a34dcb847231026cace1705d135e62319154913311745cb472d966e02e4620429b9d163a1414d8e8e8dab2d5405c8acc8d9f40247399005052240b22e9c5d306420c945d345d3976e0cac5fd4239888a174c2fd82390c7b1b843bc4341951231b42d381c48473174c6ba84450682090411c8d610eda174c0f691370daa334443c8e0d206d08e62e98d750471045e28780df022d08e61a082410dc2174ca00827d05b60d2c396901d1fe619c411c87ed113218f436784eb0d76405c37d901e8e5b3754396872f064e2a246368dfb0b8244ea396c5d30e5a35d61b594188e5b1b8439645d38dc20d042e98241088a35e46ba918a8ba71b842e94975886a11cc41887bb03fe17b467d45d3888a0d041208d610ba51cb6222834104820bdc21289748ba71cb41a08d9507d6372c1de872f1baa2cdc21a85d31bff1f542394d959bfe0d02396c72f0daa37541a08241088a2a7c5898cc90e5a32fc2d385ed23261f5c2c0918b1bfe0bdc90483bd07d6109400381c1193a05a40b58d9516f137fe12084451baf1da48c583731aeb01049044aaf8e7a149c3c4c6050f111cb654f8d751625190e9cf81c48baf17b42eb45d3886a2abc2f68ce88683190c6ea83410daa174c36480c325ed174e32182cd1baa0d0436a85d308ca1012321c6e10682111432185fb28320dac3bc46438daa363c6ea8341077a11146eb86430ef2178c2fb847710621eec5578b3114c6169c6ff46438daa363c1a08dd5080a0dfc80e844505b60d2c1b587270e5a0da47d18ff3006a19c411f87e90fda03ec44c86429bff170480c4643a03a3fcc33882f705a20be416d86cf0c861aec904901f001e00ec8f98e7120060a0c02782629baf37541a086d5088a2f5454f8b1300f239c46eb8779197e17dc05d8cc91dce04d4699803b24a63e8a6ebc36b0e5e3e8c6bac1351991356e62c924f1bad2abe21a8ce903fa1b9c09a8aae9533464454c8bd48baf04d40fe43418daa0d042eb8dd5247a356c89b8d751b4e344414f8dff17a9356e1a085d71baa48f436a8d5b17aa2a7c9138c9ca47b0b3491e8e2180be018c18845d78682108c23484651baa175c6add1911ab6404a2ebc6d517aa2a7c64e85d716f1375636a8d9790f23342406c18927dd0d0636a8d8f101a0d0480988791bfd0d86214836105ed203636a8d8f202620346ff8bd507ca2a7a406c6d51b1e404c406846710f231645bc80db1c4120364068879232120366c78bd518b232744068dd49b1f365c5ea832518b11b5622286d507ea11f41fa8445084610949eb809a8ba711146c782f70ba60da43bc46d58daa212a924c13528591b56924842508f61b8422286d50ee549268ac9248a363111412591b0a4b7111412591e6a4a7004c0af4a99879e0f9454c5249a492447c658524986fe492413a93dd0d3e1df43708704a32702ec0fd45d780f205ac1e68fc7232639ca059c5d7018e02ca927c0df198949265f98dd518e5491e12e9010a47b1114699923ca47f12e47544e919d223a6c1458ec2a47b521c048523b867e0ec28e4c07b0b5e070a8d4c22100ce449a818c44502ae) (ReplayFast.packedGroup 6 0xa06744907505020a6414d5075a1120a0c7514e89a0fa41d41468e889757519c5d55469a8d23bb40858e76a8d3043c0888e3e9b93405c6e48e70a85b460432ac6550a6d48ee03380692475315e1968b3893f70c8462b49f593ea27ea1c4d151071210baa13c57b0b71402e183830320152fd62d185a914852eae5a68b59064227524fdcbab13f650b45cf4bab97ea2eac1958a0c93eb509c4fa45438482150a4e7c9cf28d20c9c1978b3a939f273c4ea8323139551a65ac8325167d519ea338b4b064e2732a33c31f065a273a83ccf1105ce41e2a30c60108ae517e30d87df042d510659f8b4d06562752a1ec45d1a252dbe59f83cf16dd50be05e943e996b16a42d18cb4a85b0c7419089e8a7f3180422b943c93cf0f7c1e489e693eb4fe44fa832913c5509e1968327065e2e623b2c5ad0ec926961e589a48b4b1694521541d87a228a26cdc0111b354fe618f832313c127ee192831d13f50866302817704314fd667f87d513394fae330864f0e614fa622b8b96a7c30fc404d53df88be120a9eec5f7237a1dd29abc72326ad08362cf816d225e217a0a8c1510419207622d881ca7b70f440e14d458bf23512342c02d0d091fae04387eb04754f5e2fc820a9e03019c0cf43c19e023a12102c3c117962f041df8bd4829b03240a68204a7ab1d7487b53cf9dce39c407f8f44a79300ec9034459801211629dcc009000e03d2780c019002603ca720cf011c820a4478953b78e320d22908c45b24214ed62fb8776840310e41005389a832050c9c49454a4df08d45ea42018bda0802544c17f24dd06fe0df8a890421421e1489086948317e422580c914812cc60998b30a483183492053ad846a40029cfd001272f4e8ca04877286130c24843538f88620d5a9c6c431086630229c4d4631be54e0e8af9463175a1d34a3053819c1a36729bec519023546be09b942c903b1f8c40e91aea6eb0feca0251af86760f0c8d75371801200640b1536fa832518c0b1536d889e4bf29b3c44108fd45be8b78d908f1b006c00a878ca6c71134217536184ce0fcc3b55115a22a045a9aec3d708ed4d6e09e8faea49f02d492753578872474c930535380360054079534d8e7a16443b152278032004c07b489d8ffe22721c8c3c3072137e62cf8df8883304cc21c81e7244e0d4c2e38418a2cf459c69d5227887204cc9138d3aa68f1b843968772a56f4d1c95b8c7aa68f0f5c1e28c9ca68b099c232915c9f133e2485681051d6d4d0e7ac81051d0548be75b8fbf211a43e486b922f1fd54d0600c800b01994ce600c80cca6530f0c1a9532188be4fa298dc3271c1710d47054b31826e2cc2988c7d524c14c361ea8dff1a751416270850f0a09474e09e91d2a613058409a8fa4a60b00ec066515788c6455a981c34507694bee23192f7887e120a977c45319614bae20f84faa5d3037469e52d58bde3622969d16703f14b26138831a88ff117c1f7847ea57f04f43918356a57316449e752b7879631da957c3d708dd3a2e2338e8aa5571c44a2c8746a543118c425441990321062946d28d0f214a7618983f3251b10a4508501fa03e1f5a945c3d708e54a2602092bea4df0d14508478f87de026a09cc18524dd04be09781390f1d4a0e137831087530ea4188527785ee49ae021867d04ad499e33e82f8a4cb1a7c6ee5261887217b409e81fca4bb114c2395253807a05726bdc45b1af5493e16482faa47b1eec0fe52278fae20641a9521182ee18141c893df04290f061e08c7707a632721e0c3c1078e31ea904c46108fd474e8b38356a323002c00980908e5b0bec17b836b80864cca16cc01b001a033211cc23905b211241b5833f08ca1cb40f685fb23a53696021804106e522662bb90188e5b464444c872c9b2f32c454cc73d19f90dae8c8836b22be1cb611c872d23ca3b9a1b5cd972322369444c8a9905b208e48f29463283217ec224901318da0dac3bc86f30e021d3418a90171e8a0abc8f9c1071ce147966688d5b865a310254ccd97232208e46ad84051531474e21791c385a62eb28c8c2d9230f11844254d979b2e502c16c517d88660baa8bbce0d23ca033a8a5c43305d938d6003815e8d03112434087788dab470c36a44fb862e13ec1894e0d8022001c0674dcb803a003c0654db988921cbc2fb87789b531b5401f837295332a648094da59b4a383464e4da599a20f2455f4da3887a47f26bac45308dd359e33e867b06f1356e6f48a85183d2a262c087e2950b0cac5ea497580da0c5243cc22f045a0c4a3c6c0f528d11b561b98d8104a91b0602f920084d709ac18a45d3861a485a0cac78d1c69063e0ca818f00450e8622d8d9086830104021837886170c5c18886a501110b6611c82d90ba60c2c19f8da308920d042fd941922be31b41b5877920421b0421783a120461bf43a7901a868308e416c85d311320d0222cc00701ed0c2e16c82390ba60c2c8af83418e5a3b9a185c2d908b2112411c85d3061603442fd941928c60dac3bc874d0e023d14083901686170b641a0830b10f2116413e84490472174c73882af056a0aec01d90031fe6406c34688990bf650641b581490ef21c0480b84cb23d218ec448445984720b642e9902486831164185c77d05b20fd41fb84490472174c1de91c518da0d0418586d512ea458c54446d5877a0d0418584831ce23b9c23186d501b6)) (q (ReplayFast.packedGroup 6 0x38446e4410d875a47e2013c027021a0212499c4ef092d2336269936a91971a9c1be48af8c921d12333c69704fe07ac41c81e48a3f4024275851e8c8f110ca73430f8df61be40688f29061e034437d8e4901a2191c37a86fb257a23344998f2b01a2232c02f86671e3a3c24345805d05160cd435983011122223c07b80f922e24764004860b012627f47938627115d27f669a929f1dba071c77048af80be1a2c02e86b3066a223c18088af01f2002499f822108361dda408c1e510220cc24f6c2e3047524ce46692bd01a2191c37a86fb12664af4465493381a227b47838ed30cd624ca4f6c66713da3c0c767893380aa24ca4f6ced50cce015c784893385160c0c19a48cda57a034432386f50df61bac4658f1d1dfe1a2c06882970cda1acc44891a503ca0b8c79548cb89723c7244ac2e31df91bae031803f05560252323c6fb1e2d0c3e06886fb1e2e0c3c06886f90dea1bec37286eb00a2225446582a30d1623340828ef30c8e3b92466c68b054638ea323c66713da0cd4447832123b2309432391f891971bec37c80d11e5122562638f288dd7034437c86fb0dd63c7435192bb095600448da84d31a8221642688f2090b3189c2ba46eb861e01d406886f90dea1bec42c88cb119a27f44e085f30eee341c3b8841b083e112451a8a1f06520c7c4f58a0f05821bac37683111a8e46f49c38edb027a290a42cc1051dd64e1c764430f81a21bec9218f1d0df6034478b86fb0dea1be406895051e52131c34580510dca225408288591de6199c359888f23b2492c6cc8647065a0c84764830f222e313a42ccef3020a131c34580510dca199c359888f23b2492c6cc86471d960aa44598ec88c8f180c359888f1266308c572864709c217bc28281e710b21eec3df91930a4e4942765c32d05c60c84765938b061e22cc1f78c4e912b3cac0168894aa0b3ca41518ee6866b1a3419a43a988520ea2a81d1b724b9540609a901f0bad53fe22b8601237553f606e851528c153ee1e5925ca9f3182c2318220a9ef05ac8e083c3225d19d6016866f093108fe01a8675047d1fae17182950fd50dae1b4836aa4f3018401e9278a9eb53d475784d121c153d625b84bb1d7d53ce02f8092a52b009c144929482e300ac0b854f1809e0a2404251f98d2e47e2714c2b903ed342627780331c521b42452c8a51a1153be7fa9005050639ca988d31108dd52dea5b8d049c6b004c71a516ba2d6126aa76c4430ee553ae2d6861ca9d305ac22d8e88a9cf1dfc3ba53bd88864ef29e5c33f07da4f2aa72c43f2601538e23991b70c3953862f489c8a9bf0efc23854dd8d3a12aaa6dd45d137952b6a5693c0a9b310c494554d78bfa165c30c54d5887207f29bcc06911ed09d613a82730c924de2a69c25104a6001c324808882730fc409c4dfb8c0a37ea8c9c5ef23250e5602883948433116c10c4a8987e62a22624c5f11891519621c9464a9a310b406186c908420bea052c05d01494bc603392f08eb721e43ad493d8e7a24f266ac43b19a95136232944ca98f10d4a63424d8cf60932a67c45508a63132a66c4cb1d71532e00c815e932710ec0ff49818c022d222d0c41b076916562ca89810b1e25fa2cac5950b42264a961c22d258553262d18ac8a98f37fc0ff54c58c0217f45ca543d81b650f2a5dc60113bd217e22b885e9163115c4584e1d81b63872a5bc011000e032a83ed07d0c3551b630087d30f76448c44082170212186a9e7d3cf28da392c0858ec8a93317eca0c8371296d480e2d685a9154d3dbe7b78ed1a976395c0858ed08b4b52642d25075a0ea480c72581111e95530e8249017054639da16bc2d70d8d530625c8e9ca97f12ec85f54bda93632f665e8eb8a97704040828e44a97310ec0fe54b788921de2a5ac321184152ce193832d17f90dd6211841b06e952c65cf944b15a952be30e94ada36e11daa55c0190016033aa54c4ef1dd9510611594409c2b111417b8e1505f5529e2fd8778a94b02b421754a388520cfc6f34b178a36147458b4d8d888e3632a50c07b038515361a1854c9aff07bc6bf4c478876311a4d4c6e11b7116962d289a8a93f123433086570e8e162aa4ec43503fd526e26984bb21b1510611782f6997b12e47554c578bce179465e49cba8962b12394d44113960cbc39449cb98ae272aa4cc5ab0b4226baa4bca4b0a2e291aa4ac3410e99524e1938bf6a92316a458b548d8bf6376aa45c67b0cfa0dd2a44d1251339521e58a8cc1017628f2a42d44b1841520e5038a19063e28f2a40c5e91643179c2f28b209723165c2d18b9086c311141b0547f8b2e168c67c546988921cdc3bc4dc9a8d23722717c4471c5e0ddc1ba822b1c1d51d61159474958702ec561547d8c021e6410948c5848e011a460d47b118a0c7c460547b865a0c9c495543b8c0250ec1095203a0ea04140848e768e53273419494408a9b1ca490145498a9a1522a3bc83f1a9d51d611682bca8e7434487784c71d6151c6211841b06f52dbe5b783e107962cf2a36c105020238faa33cd0b014147ce05085e086bb16b41ae508980ca00fc04a507d8fbe085283acf4523e6405a744c6012876085255bc0bd01722b1a1b2c4571c010d762cb85a3156d0a6e1b2835c851f3034514944b16010a1653983cb14e90a06140828f1d120a1414e829a851f0a04152828f05353a26743829120e5) (ReplayFast.packedGroup 6 0x3f44cc861d0cbb163494940218f762204a75401da4d2242200bc0fd001e007400b93eb12fd007607e800f27d6238a00bc0fd133249a4481848b0a12197400788e70c2e22043dd93eb11f624d421d85d6801f261448488bf1b964dd40108017001e007422191870efa4b0c4d088c711de230c77c48c7918e491c46448ef81723be245fcdcb26ea247445f88ef01723a1e3be8ef8997b03d418a4985801e0074067915e92fb14047a548f38cba1862330c5ad0c31195e2209300891703f44cc892911e6412ca0280fd0cae198422189850dfa32f423f874704fa49a44be80a311e6030c2448021001e122c15d83fb05620fd49f585bf02ba17dc2bb922e997b32f44c2497d801e0074069897d1e3d23ce364864f0efa1c22461c8f3118534263378d08930b193c3be870a92db182c233822090db21b489c464f8c9e03f44cc4957a0e641dc1448e8691af261c48480bb11ad24661f891588c9f193c48c86f712ad24a6494898692af492c4c14919930e2464494c50d13212466829864f8c9e19762ff89908c9f19744bc864f0df61bd44c286f91dfe220444587bb0f0a3cac494845708aa114c48c895712da07bc89b492992f25004484843503fe11cc05a83e1231624a2795c987128a33fca0089089dff142430a907d13051976327843d0cb90fa621e83e88c9f1bec37a89870c9e003c00e9401276a034c4848259128a030478b8f2b05c63bfa4c2d40111fd197637d865d0cae4ecc377495f930a5192476c991121223b44af85ff2a25433619582351df5432ea948eae8eaf13b42758ef28e9f1d5c3a791090ea6432a3a7c74f0eba433a3abd0cd22161d5c883552989723b0aa93cd030aa25062a77c45508e952a6193943e8a9352a4825426584ca213a246c48b091a152c2a494eeaa4b510c67f55238b461872a90ce25042d3e760db8f9caa3f217c8928d14a497492c244903909724122a8ec5e9086a53fa481c5e90bca240a321c5d7026a190aa88c5992a22217aa8dd419235a4172a8cc431026e4fde39193f708e54fae2e080a2a36f46dc23953b5889a1dcc37093b527d5545e286861a91cf16b42d188e6aa2b17a444355138c2e216ca3255118fbe185a4c4c13303812396300816b07a247043f191230b0221fc0e08617026a2394286898891ff17a42f388fea4d31df4681864f0cc2506404d92692525527e244860d030e5174a4f513d8e4644f2a60c5fb089e52fca004773889a1b843b954bf8dc22eb23eed2610fba151a751d4c1297e3a8aa87c64f0cc21cc4a86c5f72a171df4a84c6e12821541e3708d60aa0b1df48e2530f87ea026a1f4c3e9261d540e39e8fdea9eb11241bb54c189a65302a78c48d0e5e53be2fb8558a9cf12ec73d521186760f1439e9210a9370fdc04d4553891a17dc2a953cb8912411462784b920c5261642d861c92fb23ec4be80c1126923964c2813511c93fc67f894eea71705a40d5822501ae04529bdc2b904ad4dae7698fcca53f18242c152938146260a474c5a90b5e23a28f0c46326f5440e23091e08147028c25b84cf09921224627903ca0fb12dc24484cf21d127b630585f50c6524e633889ec81474a4c05184b5208d028e9b5907d1272028c15c908125264f2c02e938b26d641f4051929f04fa440497687e901f6491437c9102a7974dac49c907d01460acc849538ba16a4dae38180a2a5db0b8c0f250ff85c6199a315c46928a1028e24480a321fe18ac29148238d1e208a95ac5cf08f14a7e37f870121ff43fc25c9293891240ea83ec4892076195c32786b909724152808c2e11e4532f632b864f0d7124e62448939197a3c7438194f49e3b1344a4d4939997a404438189390912373625b907c997b3c746e64939891232f2479c8f3017624e283ec4cf1d59404624494f49b9b12246e68eab096a3ac26e6c4cd091212ec8684dad8c02116c83e4629aa06187207ec983091218a407e8dab096a36b2314cdcd0916123431590110c4618a42f0501189124a4c6278e3a8c57122c24686250c5617826e6c489208a48fc25b8dad20b9313e2448c4f20721c0c8224c4f897637348298e830c9e195c81286b90dfe09f415d82b905661be4833903720024044835866f189d373625d86570c9e1ae437b827d0e061bf48268e77202e412c15d82b9056619bc8148ff7200e313e01c805d1b9a313a949c4c9096a40ea411c05d060a208c922524b891212d4265903ca47f122425a90449e3b13442448f1ca283134c91f4f1d899212dc7544f078a7a20526d6cf071b5a3c748294f2988d2088269ec0d71a793c76314862322813c2621e8482931717fc2fe898a9e0f18b46e186210c4e450224dc54509351fae33887ea873b0e7495a48a380c6228a781c04b020e13640424ee1809a3b8277ec0fb23b24bb41314ee1805606c414c80869dbb11049d94edb8e5e4f2a019c66f006538ee71d9055208e12fc81d4ed39da63f242b190429da715842af8fd08a7f150429f8fae9d9719c46274e3b9c76412426190389c77135425e903c9a8f110c23e4d4180721262323c5f30c8d313e1718293047527f6033920085230a44346811113f92b960ec809692670c1431f4033806624ca24ac37f0aba12523ffc051005206dc04342658ffe0992423c04d03622332251c8470945290e33584d324bd283e03580f693fb1acc94994f0875b))) (q (q (ReplayFast.packedGroup 6 0xb0c232822f06210b0e11593530586245448780dd12a10b0e7a3834f1e81024604888db28e908de46d80912526244411b845f08ce11949a9841b06de1964328822d04561fec94782c28ff708b400680150036024c10487fa86df4d4c20d836f0ca208b400680150cc6006c39894750126053c3fdc0cb07cf3b9476488c11dcd0dbe9a9800d046208ac00d83732832032c7718ee91d923b5c1a688f8846f244446d809104fa4a4c328822d001a08bc33182310456006c1bf83b30762246c0658ee31dca34bc77492a3046e154476b83330fd203ec92b84b31dd508de949800d0036244448d80cb1a5e08bc331865106fe024446d8231045a0ecc1d8842f25463ba4772822b1dc609f4777836f1dae0d340dd892b031a078c1dc8eeb24ae1fdc3fd91a5104208dc96183e692571cbc46e436f8a720dbc90e81c7007219dc71f84d128ee497a48dc1ed045e08c4227842e9223236c949800d045e0054118822b00363bd46dd90331ffa032c4958db32042244421782031f5e0d34497832d12b52446116900d08ce11949a988c11ea923e648880db128d230646083031295236e006801b252602441f583ef07e6033c8af800d003e057476b813911f2236c96188e091f34b0c4ad48db82664b0c47c4139925e236c09988f08123003400d8139123624c40658090926304e448d892b12620cbc80152c3865a3b9a09cc139124d24ae0f6892a922b036c06f8914a53318043038cf6a527250c05c80b522be241a80ec36508ed3fee9418ffb05c24072941c2e705ca3fca934d15f11f9454620d83b09257117c220915082730cac801409184fa08b4006822f002a08ac8eb9003065e0c9493489311256119c09c831301221be46e45003845a400c1158ff304fa003400a8283012a39c2934c32f064a24c449584610f190e4619d83908aab1cbc2aa524b8d3a4a62923c2671ef548fe05e80bb15dd21e618b887916b91d6e379875aa467004400380cca45f118c9de4aaf8b222aba485c90b042947fe19f93eea37b0cfc1f68376a30b17bc05d94c6a25f115418f93f49c13115c1938e091c3944a623488ba8a0f180c289849f0a0d446e28e861ca227179c28d94fea01711a4805510b812639ca884c31f23b9441e2cc86189a1f11042fa93911a1e11e286ec5fd1b9d433e09590b98e46151a842c59911a141f68f6800b267d343ea7c8e2b1a1d38ce21a80b91c66264a839c58f0a4e185c82cd2ad0a8d1e5e3cb811aa09b448c30f500b8c1622ec0078220a013115c795d12f04293c7e22487749dff37fc2eb47dd8bda04f43ee4387870e0e0c84243859fb20e147ea4e2f85124912715c0a70082003a707d1270836082a6ecc32d1bb250e26fac5f30c16113c23c939128c622ec11080a7001d350635087770d7a059a44fc2cd113e457227fc03522e2469427f8d408bb3012c2ec4df380d646626f2d0511eae041c7404dcf8bca18626e5c0ab09cd003e00791289b67003c7174daf801e51a21c4c00f0711369600793dc9abb003c707418f801e063a0c1c00f0305313e007938896bb003c6f94a71801e37924ccc00f1be9265e0078b5c8eb7003c3ad494d801e25324bdc00f12f5265600793ec9323003c6ae4197801e065a4c5c00f22351cde0078736930f003c8c24985801e47fa4c1c00f2379059e00781668ccb003c3324023801e008a4bfc4cd201125f68cb865309cd11c641a847092f325e47c784f521b925e627984f71efd25960229318928b00fc9bd463b8242071c01e863a926b018c15988a6907f1a7c15991ce804f34dc41f802682e3013c0b849298c5a16fa48ed2430581244e337803905c6523a484c03d00c2240e0e3809291ff145488948fb88ae10d42f481ff0f7651b471548f387aa547a477c13503f51f9e00782fb05ee029c3f348ed801e1194166833f226e386c0f994d11b4a008c91d928291cf10a420f837291af3f1c73981ab1f49231e4638a7507ae29c2463c3dd07c62eea076c00f01da028232ec00b2465183e1e98553865211da27cc14f27cd12361f6933089130f8407ec32f08ed028e2b5903a801f260c051800f01fa26644638489132214446279479130e123c4ca85b30c1e1232007c8c709f2003c4cc85b72525003e00788ed0cba17a427c88f311021eec887812b118e154c2d9899711da19742f4861111ce235a476c90911cf239c27c48d79212266446b885b11a1235e48488d7001d23a63c2864f886a53ea2cac467030a0fb49a844f991d2231c07e8999293e122427c8595207513e6463949f132e03f44cc88e9132a231ca4f898b0c9e17942c7852720b236cc6d7930b09f22642474c0fd118e527c2dc48e7a7fa231a472d04d12fa40e246bc43511ae07fa471d2f51101232621883d508e5231e4c188c7247e4f2a463c0fd01464fac4cc85f71252231c22794190ab61de462787012495231e07e899912524fac47488ff189e492c3808db911d9230ea0c93f11a05003e00789788d0b0a64342401d81ae007245fc07902310c267ba83092171122e230915c803b402c6e7400f803a003c3be87732936543a00ec00f01fa266493486e10efa504447f93b50bee0fa49f592fb11f6238c473891311ca259200bc7bd0c2d003e4a280fd133200742f480170916003c93488bf11021eec21d81fd0256154ca78858d0a1223b245fc48b0a12) (ReplayFast.packedGroup 6 0x134c31f80fb0ad1043602787e90fe203ec3d192451a3617648349061099a1be482840a5821a029425d8e80814b0434052869700ba09fc01c84b5096e414482d92c5206a05c43fb91a5127207ae37f906482e309840f5933706023d5c7e8805f25624cfa086c0a502e23a0424e827f021a098c81a82bb039a02620b8c0a500ba05c4828823b1dee00c40858671126e41941c6c6f120d105c601580a504fe22dc088906902e21e748d2838c847700ac052827f0cee18ec3cd87e90bb208ec7ab82db126118ee02e80fb248a148637c9068814b418431d86970a42029231dc4b920c1029683084b91dee19b434b805d04fe36f46e0863b1d0200ac2b480fb0f6218fc7ab8301014e03dc0338fd11dfa029404345698cda15a231dc66d0d2e09fc24a8569911e1aca27ec23d0e461db4836449581f64cf468d8f56871b24e4378906484c7098c7d88333263e1fa43f8905b23b2210c8fc84fd0aba14e40e785bc84c71a5c02e863b0fee2124131849523f10436821827f021a0aec962905b06eb161c7698bdc821b3f4433b827f04b636f46e09035076e21c48a283830fee04345159171234a159c2b484fd1a564bb41c6850f06e924de0b891f111b924c63a6946301a11a163b09034804f009c3428ef71c563ec2497c44f294d24ae33d86790ee1249e1f88748923f002c00381a28a430a5c290491b97862b7c5f98bf114f6519442d9084922f10d48dc491587ae08ba487c435105e20c489187bb0c3e06bc0fe49079f7606ac75045cb863e172a213c515084d15562d985548ff7116c3fd48f3886223ca477c5ed11dd24160f79134893700dc24d4847854a211a480c4cb22810ea621183a891eb013c94a43858be20e1246ec04f1c5d236e48d8df49147112476d4351855e228a11fc351047d2366212899891ab19f44a240a584fe0292460cd6512991e366cd91768b9711542e5476b8846528a1c5c3d10715198e1e88df88cbf180c711403180623562126c6790499194622f884a87cf179c5f3438987ae407216cc3d7295908be8db8618827323047cb8303212d03ce0188e1f0475007600e8650803f016492290692462417a006c00d11a9006e1df833b271d0036006844f0bf6006c5d686e12881005621a84570c02547423a81031c01003611580150122007c0798389001a006c0658973120a24fc196916281231134a83401585b203cc00f822f0122005409c865f0bfe037c4a588f5129251ec22983e68cbf25bc49d890112ce114c2f48e328273254c06f898c802b08bc00a801b027203dc764422f845e08ac48b40f3803603cc3be84430bf654245d646519e863d4c1828f4488d702ec48a44278642037ca8a43e78bd210d48dd8e330a2a24ea1c4c943120e511c4c7419588721b9a00fc01b0be6007c22793c7175904e6487876a803f03cc9e382d9001a007c04883e7084e0e240ae819508023ba47d28139017202f49344427a78e02443bd85f3002a006c20d87770ca208b4006801504561bfc04991d70582236448f84051b150f9e079877b278e0b642f980150036109c235877107ce194631a860b11b90f9e116822f002a006c37a831301ee0f9a235c2d901e6109c1c4877b278e194411680150cc6006c3988c4901ea1e341f3c907121e0f9a1c4d3c7001a08bc00a801b0892236c1c44427a78e02443bd85f30cbe08b400a801b08361ddc3ba84e7084e11a407a88ad0c6a11ac31b48ad8dea0c52235c6211ba1109e2138015003603dc23592d128a6182c62488ac81e70b640794917889a0bd2079c22f0456110c17a80f2922b23c406d8e2483a307442024911886a17bc0fe490f817202ec49b49038a4e1f7247ec3eb248d0dbe7fd8ef325060dbc77148eb85c2353246fc59f0e7a1d8a3fdc177155d196621a8efe8c5f168c6e74387863e33521c2c6090b6218ba1a6c59f0ff50b762d39500846f02e40fc42318bf6081a0cac23712b2258c1ea88de81e70654079823108c2117c2318659002a007c33187471286245c4aa834d05ba067418ec3f728090b7611682dd07ea0fdc493831d11d50d3619088d4863b09740b58fd485bb0b7418e83851fad0c761c7838721050b7685083871fb10656118845f12d503ce1188463122e08c4230845f08c608b400a822b003625744a1896b12aa065418e892705ba0fec07988d501b60c847ae8f611ed20e0c79b834d038e3cc218ec22d04560c7412e823520e10656118846112aa250c165895d086e117c4b5833b03d2118c2288015003e0674475816b11fa240c06b8d850329240e230895508be25ac475816b003e0054231819d045a3f0c1818f3491fb117c4b588eb02d6007c00a8463033a3f1247cc235063a41ea478c6011c3923063728309060e0c147b342319236003400d8015045e08c422188c1085d23864ab8e930506420a16ec22d04560b7246ec0f51ba1236e0068015003607b4460c0cb0141209607a93ce90431c7c1ab47fb8c0a05b4804434f83d2181c1a7476b91e202f447e43758bd60d3e2708824858710e49864237846e0f0c1df88e0846f23741e4895a812308b40068015046208ac46d82370e3e02441a783b10586240c1bc436f85c63b9a161c2c312b90d3e16182370e3e236c115837512b90b0e04888db045a003400a82310036024c3b580f511b608c411682370122003400a80930ed6)) (q (ReplayFast.packedGroup 6 0x19f468c404b804e40d4001900f009600c47ff867d056e408c46e92e320d1012e001900f0ad21ff43d187f722e2000c8078027206a4d7c15b8fb11a4241b41b58ef711ea408a013c003201e013c0168dbd1b820a340188fff0096009c3fb87fd22e21e8c4268d4f010e416c0d481b703623ec47e8812124c61fcc821906d23f247ec3398603092e497c27085eb0a7621b2025c02d0006403c25d84d12086416c931934f00963f42013c003201e0a34027802d004e20f442291d90f4a353c043808520b606a40d880e51fa2498c82191f90aba4bc2013c0272086020c9ac8fd08107009c8218003201e00b49a7804ba046097c7ab402780623ffc001900f051a013c0168dbf10e234a492b8fd106020dfc025884f0f4a353c0138087010a416c7d881a9008a04843f9906d0ce6497c29c816306be0db404180e59eae0414811408380ce086c1e0404b8006403c1469257070234a443880311ffe47e48fd804b20ca1bc483488dd2045012e301804f005a08a46de8dc10cde19d424b85270bd6138402588270f3a21bc6a7856c809713843018fd1045636f46e08527092217ac413886f0ada34d47d8804b008a1e1c04e80e5001e3d5a025c529023e1732018c2910007000c13e82b3055a0ac47408fff204640d4016803109761344266904320b64144931934f1fa23d5c0d882df0f3a46941c6403180963ec400182ad1ffe19dc1598e81056240d4811827d045a020c821805100623bdc0b8879d234a040a0b8c02d0bb23b8417f410380060ab47ff867720460acc7408083208601440188ef7005a0ac481a827d1d96079483282db0de224c483484e91ead020e00182b31d0200b4158903520460ab47ff827d01061e748d28ecb26aa4194079c7b120d9020e00182b31d0200b4811827d0bb205c2025c00305663a0401682b1206a408c1568fff04fa06dc04187f10f460b7c7ab823b004f12ec3ff4003a04608fc7ff804b020603cc0018e81004e3ec401b81051eae4d3c82184bb00a21fac0f5423f8096000c7408dbf2046042c0828ef71eae010c034931881070a64199404b81e6000c74080271f6200dc811823f1eae012c12d88450f4a0b7c041829509763ffc718904284b7408c08181eb00063a0411f8f57009603cc0138fb10d3e36fc337923720da126c6908d5709de12ec7ff8ef72086010c0389318847f03cc0018e81004e3ec401b8dbf00d222cc9a79069208612ec028823f20ca1fac6848fff1dee010c98c423f8dfe040e8288003047e040c81a85211d0108fe8288e810222408a081c0031d0246cc7e8804d099a03cc0138fb1006e1a7c041879d22e2348412d40f380063a040138fb1036e06ac81a91b31fa1000e0138fb1006e1a7c6df93251ffe0c3477b80031eae08fc8118f571dee414408184ed013e19dc17086e901e61eac1498841206a34dc96284c920b508fe37f906520460b9c27780370dd21eb43f89237047e41b2001c30d1dee36fc9928fff0cee018c34f80271f6222cc81190690006414437f906509de1b4444d8843246e126c836400385c2043c001829e861b00ec96c429fa33e410a12dd23720d9009e12d855d004e3a0449a92cd20b649e47694027861a41446df8075005a13340138fd1009a0a7c7ff935f12ca4dcc81a806920da06c46f2867301061e748b8849709d613b483284a51ded0a7e31d825b061a41440138fd1009a1334016855d053e3d5c459902320d2044432092a520850a7e266802d020e02143ce917112fe419437e906e804f096c2ae869f00da009c8c09042804f36fc03689651ffe46cc81a829f061a4144266822d00a2009c3478f56894724a4837425b861a096a1c6c6ff2046419414a92ec861b1c0c837425b84b64d7c7ff830d26f223dc415806320863a0425d863b09450c3612d830d06a23a02186d05104b64d7c7ff867723663f4434f8dbf009a13341c68f571bba0c34811839d052a00c40888bbf1dee0b6c05380410406034a1c6d051099a46cc7e8804d020e408c14a8bbf05c641944f784f707191a3e8288107099a27aa12dd0350ebe3a04347825b20a23794290c4cd053e27aa12dc68f1eae1d7c7409035053e096c81184bb005a17643cd91d9250a1482347c75f1d0240d46df8069116625948119069053e3ffc4319051269e1bfc82190650976014434792ed23b6129a431c8b320d200b426681110c82096a3d8c76d20dd128e7ab8e8100a200b48288de509ea128c042475f807a4b62338c2b90ad10a7e14f90228c7f1d7c836463b852a408a2b4c0a51ffd0bfe7e88e2b1ead0a46052900e84c7490c80740eb84fa0a84075421b81ee086ca524001854600a426c81110c82020400090431fa206dc9b2903484b7490c82140eb95ca40d2052c02b204500e60e38fb0805703ac7ab803900563a04052904304fe4d3c95e906120d2096c43187e9234a03ec448801f252e3f44267933520b5096e16d82e124723bda075c0a5208600ac74080650466096c02a82631dee00ec95e9069233e418407582ff20b5098e02a802b1d020294821827f0f4e1fa407d9245021b4af4834402b84c6418401580a5208605c4082810c84c719dc015804f0d1a134c489887d0522419483482618dea414211dd34f208505c69a78f56821b0c0c13f810d127241940b890610de21bfc8349051099a24da0b8c27f0d1a) (q (ReplayFast.packedGroup 6 0xa46099813716350a3657c8a91026a3202081c03b00be481c0818d9c84c7491444e86d0801b00347154261801a350212fc00d2015096e0068d0e847f0034476423b801a1f9a007c00d001d08b60068dae845700346d24229801a35720c7c00d031d060e00681828437003462741f7801a2d720f5c00d132d065e00688c082e300344ca4167801a2642097c00d032d0486006898a823f003439b410d801a261a081c00d12f503ce006898281d700340b340e5801a1992011c00d0045016602c869481a70eac3ba40a589c2197a04bc33d05120a547ad40878e7a0002042c0c11c3233fa041c7570a91015e28a91ba80ab0f8c500405188d24d8a027c2451ac1012e022855680571c2c35e870c803f047402987828007014c04f878a8003408c00f800320c200042698e810972410c03284cf00aa416a00fc00320c200042698e810972410c95e9069009e0194025903500563ffc811801f0fee1fe444b88a10eba41bc836876d20ca1b4477b8d050556403c1828690803f000c830800109a63a0425c904300563ffc81192bd099e416c028857b1fa2007c375900e80a3000c830800109a63a0425c92cf208500ae02590350002000c83084b92086013c267905b09a63a0401581cf03aa3f447d891cb0fd203ec99b82628057000400190610972410c2698e8100ca367477b90230006418400084d31d0212e482192bd20d219ac015404b8006418400084d31d0212e482192bd20d20194267905b0cd607646ce90231dee4e9c7ff802ba67600ac17087ed201e204c355894f06fa3d5a019d4ab26dd00c695a8220800300c4740800320c219ac0259171148614e402890430002013c041906d010a41940198ef7010e1acc44987a300ae40d43b0884720b641bc7e8862d284d015e0289043009e000c830808520ca015c7ff89132045015e0289043009e000c830866b00623a04041906d009645c4042906500663bdc04386b311261e8c5218539005a0da4a2c8056810f000c830827d054a0a7481a836b1ffd021607980838002000c83080311d02012c8b88a430a72348c3ae8d2120b640d48378fb10c5a075c2e0405786fa408c2ec8f56809f000c027906080030004837404f8d1a098a000c0311d02000c830802d009645c43d9905109da3bdc8e89065009e01448218a430cd6015c83486870d66223c44980fb0f463c0c7ab806b014e020c7ff822b0c8a010c17980d3204635744998fb10002403a041d1a50006418433584fc809f000c830827d009d015e0188e81005a012c8b8800320c241448e886f320c90146811800320c21a2c0188e81009645c4521853905460e5482d91e90d160144447889323b21e8c6cc88cd0aba06a42de404f853a07dc7ff404ba0462244424879d00623a04016800320c219ac15192970bb241a47ab938720860e54028868b1a96416c25388cd20a215740d484a28063000c830866b0062403c031804b20861a2c041804f010a24844538fb1006e021c42488911a964a5c82890691a0a1a94459906f1dee022413b8f570c5a015c04f84a70aba16e42df8539284607640e7849915ae4cc4422812f1779021e0278031201e018c04288a71f62020c00190610cd6225c8b891a51a4241b4043903503b2121453b84ff1ffd021e031800320c219ac6df91cb1ffe41bc01f868304aa4c5c16d86a520d21db49439064810b00c4807804b2086408c00190610d160aac7ff891320ca0abc81a875d01e5013e00190610062403c82d804f055e1a12027d02320b6013c041800320c2012c1ba93270d09020e001906101063ffc14b9022810709f40258031201e018c0019061007e408c15080eb206a416c242932706a23b4c2ab853f0b0e336a02ac29701d600fc7ff404f8006418401d803d007e3bdc7d88fff0a8223aa025c03104c500e61a294168063000c83080310516408a018c00320c219ac0189065204600e48218d6320d2098400190610d1a19ac6a5888f0a9e125477b4039a046012c01c8f568097000c830866b00aa21f4086403980ca02947ff9023007e000c830866b270e41a443e929700b222447e89171266a416c69a8039012500c60528fff007e08ac00190610d1a19ac3598891111e45c407d80331dee00c48219089056a408c81a8d1b24da3d5c7e88e2b267e3ec441d905a8063000c830868d0cd61acc448917100663bdc44784952045009e0e7907c8007000c80785690062012c0138e810cfa00fc9489043009e416c0428fb10106076424280970d7241b402f86991a423d5c92690688107009c740804f20b612c47e880310096000c041900e810b009c740804f20b612c47e880310096000c807935f010740d41db838301062f1a027c04f1f624d7c042404f809e1a6483480271d02012c9489043007e00c404390511c5a3d5c81186ff250a22948324087809e1a6483480271d024a4482180310006403c27991fb109245c497c84eb09da41947148ef6810b40d402593730c7d013e025934a8063012c0138e810062416c25b92912085012e0138e81000619c4807403180623ffc33e804b2692410a025c003201e012c81a80271d0200c47ff803f096a414437c8e2d20d23d5c280804f01070a1c811404f8006009c740900f206a12c47e88383076e2f22025c027258a3a02013c003201e009c81a804b0976410c811802b1ffe) (ReplayFast.packedGroup 6 0x46a44c241f78c1a11a48938221032207da07bc0f7043d225e28a851b1975224e2d18b768fe717942f38b8485bf112c10487f316f62e2c5c9851b0bce0b7c440888b102e1e14a0c942502562db41eb843127ed1fce3069451284a1fca447c88f0bfe23fc31788918bce33aa447cce519e6146ca9147f3884a112c10487f2908b29042b647f3889607bc37085fb22be24bc88882f7018e1a0c27393ba89f3112c27c446b910e02cc22186e10ee61fcc235914f24120dac048446b94a2223c3f98355166a33b45ca8c7117e20c9423547f3911e02cca8585f7110e1b841aa88450886294423f92f7084a0bdc1208b351122146c3f948919946322439b8ce68fe71fcc16f488f81664bec443c77d01651fce44087bb032a325a1aac0b30efa461c3f9835490fb4f7c201487984e20c521cec39d1f26059c18948718026001c0b1411391e2036c089412382464d8a436c35d19f91fce2fd80b322da4b8423181ed08861df4a8594c10542383424080a925be10bc1cc8f788fd70d7482340b3816629449e387eb0fe603443bd8ef88fd702cc9e38a51199e1fac3bd93c713da1a54a0c82a110c7072c96846d387aa04cc369484f87ae27fc9ab87bb082250aa424c7230ecd211e06e901c8fbf11a446d4125824a0c42059c0b319f91eb6681892f0de60cf23cdd31906291d5e88a8f6486ab1eb4528414d8b4630e2059c355199e29443cd87570f3629440a680b319da33d44248b948167113c104821b19ea30fca3f87df0fe202cc423414d829a113c10487a519ea30fca3f87df108f17fc21991b88f3729444238ced0bce33d43cd94fd11162e543c294250062325c3d294d88fbf17942f38ce68f170344375c7f31df10d565288ccf06aa2af46768c3f0a361e721aacccf14a211343708355109e1bac8a780b510c51bae52886eb0f161f7a427c6e1089a07bc4278091059a453c2348043085e481c066821d0752366a427c84f14a10d5637586e1089a07b44978abd19da33d438f85e711fe068c1f194fd11021e2c5ca881701220b343d184690466325c217843106a9218e59a88fb1729213e6768b350c8231c2426c0c90045211e4228ced166a3d943dd88810f351f7e3ef8845108e54747058b86908f2bcc4238aca9093179ca7e484781b65182002c17b245a0012342c5a70d0921162f485e71645210e3918137271d21061fd9116816702cc61f46cd88ca501a0a6c6cd02991cde19d83c526ad1c1e39b8c7082fb148c383414d97f20c9c60e40b3865a333a018c469059a112c0a680310a9207dc0c180b3224d00c60be814300611e2e3c58cce907b450c9c7483b887207fa235c51b08d520ae9199200904f106c70842038d6e080ca37414d8896053240ed23b1b41204e16686fb0e02379c17b864904ad1ffe38b85e08f5b03e43d647f98b52317a3f9c7f3017a02ec57547f3985a02e459147998c021e6447847ed87a23f7a3f5c7eb187e0cb43f6899c8fe3114c65747ed905e2e548918d9119e91fae22b8b9484bf17d412f47e78f061fa23efc45708aa2d7a3eec44b05e51ef621e93b28f670b2c19082ec8f6301ec9be47ad972a3d6406d80dd18cd1eae22382f28f4b115463847a3859a112c23481ef1aca371c8d881671c3621e22e5c0bd0b951e7619681a28f3723fc67a478b864e31c23b6c51503451d5e3ab8b348ec32a64000475f8bfe2aca3abccf5288e30fa39bc32517e11bae28a8cf48dd317fc67a46d1879236c200ac8fb002a040408794608d9b0cb44fd46bd86ba16ec80c46b38d662fe41958bb48d670c841928ba48d33503c139806d25bd1a5630584fd0ef6230a179c5f5272211e4020846705e6029c45d469182e20e32347c45f07de4e12346c5fb2a151a2e636809a8d0f20748e04685826e42e233dc5bb20b90b86170900083470f8c1e04125824a068a33ac3e3045d068e03681a28ce7059c18b4671879608ba337c457063e52248df404b84a24e8c025466b82ce13ea332c7811db9197e474888a8c8b110c980464188aa4c6a31fc13307ba44fa101c08f1512023401141eb840605642b6800d03d601ac24c463ba286006a301c43129f5176633d8679125d1736104841b28a115b6306852d0bf207b410f8e0f253604ba2acc52d0bf21cbc0ad85588ad318348f0846322be506400682208aaf14d40c8814925b5153e2ff85028a9311a40fb821c8a83043493a453f84ba0e4a29dc5f30efe18ca294c77b23891486037919689ff232c2c1425f8896446406384790192097a27ec5f30ef618ca276c065012513a62fa844b2232003423c44b18e461f72253c40b0715021e3a48086894b0c9c8ee44a38f024bda24dc60b0bea18d224cc60d27a1125e1f181c127321d8a24ac2450d6e0b1a248c1f7044912162d68a9c878316b4a5743ab8c3a1ef436643959b721cbc6f64391867e4f941bd83eb26fd0e36166841d068a0bdc8a7804300450e0e26984bb21d10e0619f94f486eb037410987df27810db642d819486d334ec8fa839086a310c40998dff03f10cf622785fb27050c361e583d1078a2a3a17fc0412672057a179c60b031e088216fc61d0c3618042d18b92855b0c9c8dd42a1889e523214fc5ef110d0a762b1855f1fb50a4e011815d02c6031c9eb420b8896082a132c05d04ca47ea148cfdb1fbe157c7ee428d851a0a4452c813d1545)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53844228a35143a26fc51b84390a2217fc30d887f1102448c3dd81ff24c202d451c844d01aa275407b892c908b061ca4b800f030e5384422860108ae186c445878529b25384300861b11161e14a3080d708ae083c50f89bb144216a44a2843501d208bc4948a0907c20b343c889e4908b061c4ef894b001e061c422861101aa003c5fa861d1102222c3dd878524c2517449b494b801e061c4228a1f13a216a430e888b0f0a193ca2e8a1a908b53844dd89b31382270c21883d70b5217fc117845329b5061e0078187108a145428e8cb316fe251c58c4845801e21144a58601089a2c542f4861b10fe220489187bb11e2253421c81ff016a03dc62d494d908a31f24a5c845030e2dea422c00f1296115c4a3894d0c3a354c445884515f525364a384570b522c6457c8d91224a53624a5c00f030e113456785e9086a252c30e888111161eec3c281ff016a03dc5b6928b08aa2d8a4a5c5a9170125262d48b7e928f17a400a473f8bd2179458745a58972411224cc0db18a5061e09785a5001e184406ac1ef0dc217dc22687790e7e16cc0c380d5093124ee2128d9e8b4b04bc00785a5196a187444087bb199631f49308b148b4b003c4a385a501ab1134234809101ee24ec06a4931865e0c9c5dc45a5801e24c42d249478c221cfe291873e89ff061c30684ff24511cfea2e873e80a30b340284945a9b2193c4dd493fa15a3dd40838e9a9277010c903427b8c22170413d45a5a902169449f893b0c3a186428d85c909622c9a4a1ccc118fa065458a493b91161e1444087bb0b4a24fc930893b15ed24c62d48930927f2bfc6468641188924ee22a94d8926f28e44e2864f145d24d649a84b929cd24d681e84d31ce924ce0f8913a926332e46308cd70c822c7a2d2cceb1666332c3208c6e84f705842d28fa904f627144d78133144524b650691bf146d24a65148a1b13a6248622b94d8922726944d348f587c65072476c44b08f122ae300945e8303062c0c088ec8e7f0c3420090288db71b6c9b4892e8a571b0c20ac0af09cd0c36295830d082914ae186852a8337066c0c980228e1f100481b468984824472295c3e307ae2a3220aca9707ba31d2096c3d11789003e0078a3d11ea292c225889d025a16b410489b0825b156451383d70862179c09694bb13be115c117412d8ab2289c38f852d0a7217ec0f6855d0c1a08242f089b109be29341eb84310bce17fca8b822f1102220c2088415082e114c40b879306ae1efc3b18767025a1c3c295868911561cfa47ac00f17ea23d247dc3e1064611da47ac89d0e3e003c5278a4b0bce28f40f68a4d0bfe545c43f88831116448c3c9878511ea277c22b91bf29b228645139137146624b41e589b10ece13e447bc9f30d62291a47ac00f149a17fc52585e72a2e222c3c28a3d0c1a23d44d8942528a2289c22894d891eb29342ff8a4b0bce545c44587851102205c51e83e311ea546451348f5949629342868a3d03460f8c27085ff0bce17ec0f686e10f46286422a8323045e27cc207840d0482462c985911d018e149416893a091db0f048af48eba63a26aa474c5ff149923762e8932e919b168c51c48cb8b46276a461c33f07752306197832518b522de66380df18b522ce48094348193031c064449188d21242353c3c907aa31e224cc60d0a5a490424c87250bc21a9c3a380f31d16139450748a791fe331a1c1c383219504be28e85150a36334a064c0c9025d229600c8535274113e61fc876909f122462d18cea911f2fac44783e111161e1407e487b865e21ea156c4310559213644588458f0a53621e0c0c710990b7e2d18cc281ef1b848a7400f83da003c30080f705be211468e835907824fe430c80db1106222c2c0878511220f8c23b810515da0712448ca8b226e2a6c1e580fd029629ea422c457108a179c55885ad1aa63392422c4570c0253f4422861911161e14a6c8c90908b53f4314c5ad15690f062d185ad15750b7e225820906b2509416f43598bca224216fc44b0412003c07b84570c0253f46798c910b46048e218891481ef003c30081ed1982146c2f3861b10fe448c42b88f118b60b3416f8aa1238216b464f913708ca31f409183dd01ee101c9a287910dca035c2828cc685bf112c1048ccb19820a4e2478cb882eb0d149b1412383da5064091936e801f0b7c0078b7b14de2e2c1f185ad0a360f0430e8327065e222c5b18b490f0a05d40a58b6c82eb0b341f1844b03da10c4464925d08a22dcc37093451f26013c0b3414b8482024207bc44b0bf211e481585511139003e16f860d06b2003c07b903103ee50648af812b016a031c097821f01ae052c1f1888f1106222c2c08785234e11dc1938c6082972ac455d8a8b0a36168ca5440f785be003c1ac945d02965174200800f0c1a0f8c2d6902b0dc250648af9463125e21c4063817503ee03da0a5cab115762a6c54a851b0b460efc2188628801f5174306844b03da14b42fc8d1d029629044228d5508f20a4c007806b0bc2162c273865b0ca61d1a450c51b15512276370892e86b3517416f86111542330464f851b07a20d646658d1d0802226e291902886b32a842d68cc10a36187444187930b02220440b945d0c1a0d6463e85572062226c370949922390d665508c9f07a20d2c19d81370e46100470281c50ece0d645eb80750d5e08cc163489b884a) (ReplayFast.packedGroup 6 0xe5ca1b861b10fe448c8df8cc690c30e5c5bd481390261d562f38ab085a31b8419f868904820fac21282d10eaa0ed43a1811e90272a841cb8a6f28c203a455a401588ba00521c3c45514ca2ac41c38a869023179c2f28aaa8feb187444087bb19821b7e67f8c208db310d4352c5ad07c6538a348c3231ad919ae44587850cd618e622a86388cd7281c19384e48c730c7c4ce451d817a0c8408b4397a8ba0e5a27dc433221113960d18a86872f01241cb9497147a520c4b184e50bfe13ec2f38a4a89f746ec30d8433111635dc4cf44e5834626b21cbc12f00920e5c245d4b308fb52d462d4397872e11ee2aa88b7184250bc6604397872e179c1cdc1a315610e5ea6783970bfe23fc8dd888b08661e14543910d18290e5e0d18ab485af139416b436b845208c217dc259008a010c1184113859a044a13dc0c30a3a53420cbca1913be03a45264049801e5434007836b032e526c024800f032e0dac21f89a10d1a293c51389c90e6e28ca0cbc36b001e10fc97b809b084a09ec98786e1032e0bea13dc00f00921a3413d436b8efa003a151c2a305124252184ceb71fd606ac7df413982720c220cbc6e10ee60dac88e40498092065a1a4c97f0b0d0cc63a3927d1b890aa635b80e485373e2449f81110212397212bcf711d3203fc789411384de11ec076842e8093044c12b800f1232012212bc00f022619e4024940b1a021184166843f282a0a6c9dc91e312ce13ec40883490c9a095c37982f6853710fca0a940b059a118431c910306161a948e78007102641d2024c00f02261184166843f0cf201248ac945d223e0fbc14d93b912ce0e6c1ce84fb00021b7c37d86f70e5a04bc4c1429ba2060e5c408419184e2261a024c00f022619e423082cd087e45640c8812f00920a6c6e38d650cd646aa024d15908c20b34180843f08da0b6c201827d08fa478c2178691276e000436c82a909161bcc37d823b202e3f2c803804906620e3c3fa46d9859a46ac6b086f309f511f6166843f0c72440c37982a905ed0646089800f0cf21184166843f23c207dc0c891210f4638546e3925b1aca1bcc36c86fd0e02039424586ab126a04bca618be0832318342308221032247844309159059a10fc236840304761bcc245812f08f9204623082cd26c51a46033918c8cf3030c062851d8d92342a23ec30105b609f41548d610e02405c4088ff688f70d1c1388690875b37542c5428b81be2d0a143c67924cd044e3088523001e044c07c84630c1a11ec23e83ac82271844291811284ff19348ad4113801e11ec4c780991a0201d421f93011ba2364c05a827f0a2a14744c88b7f18ba0c94089427f9ba2405c7a5900706062ee4143827f051640a47fb904907ee49aa4c8c5150a3a2f6a4c5cf772136041474f447da436340404c447b801e11ec21f847d08c603e4308812f0a46262a4c7c611131b148c83a498b92e63d2a4c3c743076d25fe299874692f716b45374193a4864e941db4039832600e223dc6110a46003c23d83fb12f6003c1fd82db20ea0abc15a897e9307413c824497f9ba241d401d809300ca04bc80b8f4b200e3fdc333903892f7116407c860d235238440498dc892e725cc45fc0db117d25ce5c780df16c525be93b82fa92d706c47304967859a10fc9ec9168834b06947308e73037639e24adc2cd1c42025401f91e692b348cc6ce402b8e1600ac37748c19516036c06f8a6a917f03746354897918222fa2d2c49d0a0515562d68aa081ab1694831401581d222aa007c0d51352005451e8015001e225c65a85548f37079c660467191822f5a2aac61d10fe22043dd8ccb162a33040f38cc6893317dc2aa447588ea12645ba447581ba037c5ac424b859a111499582f71c2a1c14919824b0f35005623a801501aa003c22280f70122090412586e113520b349198d0b240e44dc185845112b511d6007801529c203544ac858d0dc211d44ac858d001e00543384475a97611d430c8967111627cc3c283e108ee273c1918d15086a26e24b3c44504820fac6eb4475a976538423a4671a8ba533c338447588ea18624b1c45308aa282a4aec5a9148d256e5fa867092b303544d486110a4600545fa9497208d19c6a7089c9149a28cc21a85ff0ce111d6445878508e9255e2228d7c88eb27243278a32802b03544d48014832f1844291812f20a5061e2d68ab0802b11d406a8445032e061c2f48015012203dc3708241016a342c89b895516de531a4aac45316e5223e2e4862e88eb065c0c385e9002a10d423a893716c511d62f4801510621eec7b28b8a832f061c2f480d5088a065c47f88810f76527405a80f7030e10d42f4819711fe222c3c2893711021eec7b28c64832f07bc06a8445001e11d416684691aca371c0b383171c2a1b640cb888e88eb061c21a895308ea20c43dd8f6519c9254e22a8c6a88eb11d41938c6a903b33ac09a8ab0830f061c007948129fa2b3c00780d5088a07bc40e82cd08d225466b28dc702ce0c5c4a7c6e11c2920760c3800f290223fc445878501aa207423b832715ed207622283bd129e35fc233881d1d15253e1e58b0a929b1794594494b8b462ca2281c5ff09c2143428149458b4627120f3c5e903ce17fc37384e12326103c7834937864e53ba496c515192124a62d1822e908b168c59945058dca14120c3c00f165903560078611030e)) (q (ReplayFast.packedGroup 6 0x2b7c3be930e8043008467f88ef2a0a30f22b2c51b0c22159459a8aef0b320eac48d84430efa11fc58587490e7a3cb22b2c5e7004227ea2acc46b0b32003c308877d2a1a19ea2abc5e7001e2724528908511021eec67f8a07001e29444e49085110221943be950d0ee6293c38f92488a7b166430885258efa546c68144f1810e2dca272d4632426506226fc16f02da2dca248c5651029103e8c38b14881b17f4374439d88a6329a1cdc5e5045d0cc622b8b8a801f0124198800f149630c44b1832d07350dae219843118050cc64cc800f1981089621a85e90c02115c4878619045e238c7444187a41219e4230887f1102448c40391c1194e0fa49b3839d191a2f9c1648437065608d4175405594fe26aca228a5a801f003c02a8187044a07dc19889b1288e518c532433180aa2ad2112c049150d01564b184df00aa1e7426f8995009230541e4845309e2113c2fd8055001e061c27285ad0d4a0cbc30e840f081a10c45d4887f1106302c2c08559187a215c2d6860d03de179c61b85ff09c2205429285e1044a05a429e81c0844b155c3068469044a12442b480ef06d6091c0ab86a9066115a630682250b16035c2d2405589be01244ca8a07146610cc02a4555886610c44fb44f189be01244ca862889bf258c3fa89950092003c0c384690bce15a46108c9f147a15541e880bd0c3a0eac44088851106205c42987b90b021e4c26f8ccb09e2469c65c44f1993e0f442aa861d11061e4c3908581110a1ee44408853017a0eac4bb860d08d24e2ca508cc71a8615143b387630e761b2a26fc0bd07a217ec2b4860d03de14e429685590bc231f426f8437067613c4364892f0e3e0d5c3b3876327161ceca5092508de71bcc11647f58092061c8c387f486d714ac1b584e6932b51740074629932a10cc314499595de305421a80548feb2c542d687f48c5316b4352861d08a6282202ac4530d49003e007805514dd0d4e19684332225003e0c389990c0201545508629001e115c43f888b22461e1430f82171a2a53ec0b480d7077a0f8454d928d14f50b461fa920884d71bb4135421382c23b5a02ac2d1009201544cc89df0a362d5c3ce8b7a80ab01242f3899900aa146c1a94055933221fc8918601238201540f680490bce061c2fd844f22be2eb40548353042625ec64f879d182925ee23291f68427222c3c285e7141e31f42aa8c2107ba084c66343538c0228f4503845712fd084e21b80bd0c0222143dc888110a6205c43f91230bce354c06e8d89082250fc109811505c606ac1a94391936603044e6405580aa0b4633086012976146c1c84055809222043dd89c511161e1444087bb10fe448c024897b08ae187c16889c900aa2bba4bdc99911021eec02486de92bf179c4ca895e872325ec30e436b85aa0c4a114c267254e1e4208fc1ed089e119419f842f05a647ac2fd827104de08b408f836b04521b741c84a0f88ae2324300897f1815243e21a8a0f121e34543e981b52099283e8878435121e06ec68a4a0d8bee18f236fc6df1629282e46383d9243d282644087bb13b526668c381868c53179c30c89990c5119862f3866093f734ec67f8c0a93df34ec63c49958a1a2e3a42dc85b1329260e2ff8c368f6305ac1e88f2a8ab733fc0608e16802f16ac00b87b0845717a459341878ab63194115855b030e4a844c141878efa17a40c38359164e549c82e49838ab633945c5845d130527960748ce4938702f456149bb8bfe216c4cc495f8cd6186a2e0c9bb09cd156e901822b0b82145c3be86110ab64a843be85e7163e2a9c5c094e90c0232845ec83e919091706115877d0b8218442ad45c192be08ac30e88810f7621fc891877d0bce1844950905d0b8254344e291bf1385257e115877d0c22257c2adc5fb1a064b842ad905c92bf08ac3be85e72542257a4edcb0b19fe30524e8cb2d237e2b3a4e7c3dd131127165ab8cff159d257e4af8a8a93872ad45c785ad0c0253a430c8cab1102117c1f487bb22f6324469d8b2c9383270405d80bd15c1270669f89b8935b48fc4e480c1140d257e4d68af707d2257c62249bb8d8a10ba4d7c5ff133126b662694e916c5269e8918a8b156a46fc53748e3835a238a0cbc973032d210e1f1884286a30f541a84103820648e214fc32d053d0e562248394921f17a448749998bce545a19bc5fd1331025e04b83368c7f10e431f46978b1e4372132c69704c9255622b895481ef113407b446b809211aa4d2c05f1a652676166879091fb119447e49998bca41ca485c4571215237e1e888de8f8700d43e1423f888a08fa4cbc6052a2126562f486168c7b113431e498f88aa115c5b1498788aa2862007c433001e2a1a115c98719ca261c115851119ad261e11585170a1a33624c1cc65030e03a4689497f886619d24b3c4350ceb16b433a4963825e525a49fc45518c9239e2f48435045d204e224811f0ee90e5e5328cff150d08ae409839708ae08ac54586a50866003c5fe48618bd2179c578439784560e5c5b148138456316a335c5ff171d0b4621a910f035a3452115c8130456115416885e70bd20d6459386a50ab210c4646449791ce1c7c095849685a308ac409839705a217fc30d80490cd50b4622a8b8f034616b43528323063e53a4744843117d630dc655816905a23242115c8610bce3302079c22b01e61bcc497486190c2) (ReplayFast.packedGroup 6 0x154e93083d3255114960608d9519fd14163bf93c2894f11343bc8db90e590d861b0872c892f4064267901a881343bc2688eb2809f1134371804e873b18248c043939be60e2a0bac2cd08ca05d21c5c6a324860c521bdc3e114f50dd646383db243d0bae17580bd0176295a175c99b0182267a112c25b14dd061e1c98d3a80ef14541ba4017802e089403b8359030e0b24660800f19da347464682eb106e20b44b193c0830f005c112807706b2003c67685990b8a18445c5816d066a061c653433588b61cf43c4418799da05f464688f30a4a330203bc00f002e33b4112838b10fe222c891881b0f0a061c660885f17160bac64683e3066a11dc6538a4b00ee0cb41938be71862468c63242eb87aa232423b893f073a0704618832d1495061e11285fb0efa504436e86c9089e005c3468c31001e33b41c585990bfa0b245258b8b287a061c63242c98efa4db2112c0170456005c593800f002e102421a822519da0e2c440888b0f76201c3c2910f1a7646740958b8b191a207465384491b7226a4397833f1afe1b24618838106f60b241f5823305d60ca45f34409802e08ac204447b8d921eca205ca2d0172303a204c0170812102c660800f0c22166423d447d85a6008a23dc77d0ac9102e1c588810f762c9c69d8c8c8813003c00b8cec8793449427d439587aa26221c9c133203d0e2e2fe9106866b114c25394fa862301e4747418f88121b9a0bec33f02b6363470183eb0729022e0b7816d13a500562868014802f003c00b846d02fa146c059885d10fe222c40d8785031e022c1f18477065a305422984a724b9022e0c7808b066a0c4422381ed0bf62eb41bbc2d312f50c4600b83e3002e05f4007846d0166146c42e888b0f0a063c176833500ee220440b808b08ee11cc19684111752302c421831118790cd60c7801702fa146ca5981a2831f005c007846d02fa02cc28d808b0bf6155c31e417d802e003c0be818e85db10cc2188c0a831f179c19a846d016628cc2fe859907921864117887f0816206c1c5417d8116005c2f3800f02fa0bb4223837714a217f42cc861910fe222c891878510be277c5038d7f05a6063c4f983df0aa50dde0be85e706ee17f42cc861911161e14503863914310dde2f38c3f0f4a1ba44bf42ed801e005c045817d0bce29442fe85990c32220444588170f0a0bb450c8a27140e183c46489f30822210c5278311854203ce133844f0f220c5413582d501e50bb622a86391192302a149cb570c722d8a0bec5e7089629442fe85990c3221fc440888b224621943c2885f02fa277c68e8a4f052627cc34887a314310a4e19f83eb04820dcc6f88d3882fb29442f385fd0b32186443f912310be05f44ef81c18dc215620beca510bce17f42cc861911161e1451389871191022e00b846d0bce003c0e0851b01662174440888b0f761e147b2807715be0a4c0be808b0622052c57b4293935a03449618aee82fb11b4059851b10ba22043dd8f6511161e1403b8adf0bce265c43f88570b3217f41498af705da05f2149c99d268a2cb406b85048383272400b800f03820a4c2f385fd0b32186444087bb19fe281a149cb35187e1ba467f87bb110219820e0c5e703820a4c2fe89c912ce0cd62298a32862317f42cc861910fe206c22a8311081610d41c58b0a8623115433a42938bce022c59a87f1195e0f2432c89a919f1022e353808b0bfa166430c88810f760a4c22989ef16150a4e30c888b0f0a2324117843515fd022e3f8808a8383179c0e0833f052617f42cc861910fe220489187bb10be0bb41888acf120a2bda188c33f086a07fc2eb80b5062224144d48c6e86232d8ca68913685db1864445878511061e4c2c0833f088a11543488967159e2b7c2338d7f04820fac24b8d3885270cfc59a8225172a0a4c4828c7085270a4c2868cf48527115436c41c18bce07042fe85990c3222043dd8a2728ca27220e0c5e7192e2cd469d87bb110226bc67a417d8bce115404585fd0b32186444587851192259c57f408b992e0b0c59a407787be03f2010c429083e0dda00bc5e7001e0084059859928b628f428d861711061e4c2c088850f7222043dd887f10d6206c0458c210dbe357c5eb801702fa0c040e08c9f02de1cf41e888df2392070c1c987650cd201dc19a41c1867e0fac47e8a111c061ccc0b49139199505f60108a3d0a36022c23e847a802f00840458c2118fa10dc51e851b0bce003c059859928b6185c44087bb0dbe220c3c9886510a618441ee801707ba28f405e8cc71b121b24497871f235e1d9c66586af0e561c940b3817c802f146c2f385990c2e22143dc8c211abe02f444087bb0dbe220c3c9880712ee316c23e82cb002e0bb4364892f0e3e1d8c3b387390e6a1b2a045c00f004202cc51e808b135202961498cca81171b842f3859928b6146c30b88830f26160444287b9110221943dd887f10ae448c4a18c7d125e1c7c1ee88df235e1d8c3b38c9f0e721cd41888cc7116e225c0528503011649440e043118896453c06382cd05ee11942ac811316f634f41884565a38a19ea0c7c33f07d637840c78a108ab30b34233844b03da453c17b80c7022610bc18880f10719155e2cc800f0c2250648d68523208d14f62df905c80430084007853d06a90eae39e8bcc8043003c2ab855901a226b428d856500422cd457785990756))) (q (q (ReplayFast.packedGroup 6 0x18042d1862f27f2239c744888100a60f2c3dd80b682631fe462240038bd2115c300887f1102448c3dd861f042e443ca4e813b0262000a3fcc6bd063a1af442987f9093220a2429c05716c61af4429942510c1214e62d84570c021af430c888b0f0a509442e88690dc23134243885290d3180430c88810f762bdc5fe8cff18c9214e57b8853177121763278af6816f10ec4c980b7000b07f401780048ff3165c3fc485387c2239a424c177066920a62d18c6e873710cc1cd481f82ee36b212ec0f9032e3d1202bc05704ba207c6228d7918b5207e35e825da542097240ec74900021cf463c481b9bbe372212ec25d00ae31f2409d4471921201622c94f28feb01a4a274427a6463fc212ec25d00ae35e421347db8e7a28ca3cdc5fd0b2e512c3b24427947a109c3ed846b0bd2535c44087bb10fe331c4d4879b1995109e21387da8fe330342d1944a884f30842138cc68fb735e4a128b148f67005c53246998e7a32aa12ec057002e2a8423191210c2229ec88f8a9b0d3209740078abd0e92165c39e85bf21211e963a48001189a1cf4638479d99fe2a0a3b4c5970b462cba3b2cc3f0e7a30522ffc5ff16591d7e2fe875e8347145c58c405780ae311402b8a1900ae068c23586bd284a1b8457b85970bd22344440888b0f761e14a4e8489016a462c5dc4337a8863d920d1c1a3284a2ff419b8af683472ff4545832d0346145463546bd802e2a2a19bc5e90f39015e02b8a2700ae1af457f844f0ed211ac3b294190412227409583368ed3015c35e8aff089e0c9c2368769283208248af812b0ee202cc2cb83371a0624bc38087a52032075483a43378e3e324464a8515066d1dc615094528ed3015c3b2c327152a24b40d146bd886a1dc449b846b106e165c41688d080af015c35e876508da0124059942529c21b84a6b888111161eec3c288fb139227cc8c7949c8ecb1af4a12845508da1d9447494830b951d9623685970b4602cc24c8a4e8d7b005c4d845cba9c21d8c8dc8433136d0dce2cb80b280af015c23585cb284a0c9c22a86bd0bfa165c3b189a9295a0ef41f08b3306e62b7a35ec3270bfa11542cb8763162d172e02b8327009218444d486bc86e71da41b940578b96509402b832708aa11b44518499016617f42cb8763162e52b49e083cb110a2c145818ae30f72147202bd481064e115402b87650ec646e42198aee8ecb17fc3b24057864e11542d18b33086a1f6c4c1805718651db62d485a319b9172e2e5832708aa1eca2e5c46d001e02cc2fe8017064e11543b68db90b2e1b243b18a570b96296a3b6c3270eda1fc444587850c7224dc23b843507c6295a3b6c5e90bca297c3b68b288fe323fc3b247b3802e3474408800f08da02cc2cb85fd002e46e42198a868f4b11643a6479f8ad6411229ec611154a14f23cece33288e254a3c4c82d0d2d1dc62f484350fb624dc41b882d11fe30123b2cb2d0fb630da1b9c241088a0dcc69c812b0e3e0cda3b1c5e9122d16ae2d5911a8ec350249ca87048eaf05fc98146cb8e721b2a39dc41d25cd1ce626484cf08111cd67d48f9903663982261ceb328e6130c75446cba99a3ac2140c2810d951cae3be92f68d5306a43544725800e0572371c6e30e5624ba390c42508520fcc1d846e98bee1c9431e44a78bee129a334c5b30a5a19a236cc5f70ee21c24395872502cd1b461c59196868b10748a84147868a051c43446cb9d462f7a353c5a710911a1e8e0868729ee1f843a886a685bb05ac1e882dc8d53167c43646a7902e18fa352c4530da11a8e1eb8c988d2b1d243b08cb08d2309c492c4005826200122b2c3d70ac90d361f1834c8cf70b2c31c882922f908a623282288ceb203c1dd42fb889e17eca0182fa890f0fb4344824112ae0c6618c82cf0c1d08666fd8487043119a627f94528cc31c7c31e4659902e20c427d43c9879246fa314c6dd0e61154e21a85528a7f1cf41e781771bf6207c29f461788724afa100c43904021c8c8e941df8b72077a307c14502a6008a2d2c3f3251915a61e58c468acb0f845e042258be61e7a042cabf278e02141128abe8aaf03442ab42258a0a089455845578f023be2112c565044a155a2b2c20f0aae4e4c55a8197016a15945438a8b1362143c3038451064254822b2c78122f5155e6838a87151626c453286c908760b2c190855a878f155c1e391a08aaf29cc1e98a8c853f1ac403e8e46810b2afc9e38abf010a0a7c5584525883e470a14fc29f154114069dc94f2853f2a1c21985690ef617cc4d880bd065a155c0688a650b4a14945378565053e3c3c06b830f04d62ad46f58f15232e14047864557865a10cc3bd87df280229bc36b84570aae0dec307846e8aaf115c3bd860f14020f2c1eb8a9b152a23f43a185568c1f20bc8918e39156915a654385690165166639381208ad326c405e832d0b3244c2292ccff0fb2202c2198a7b06f63354209914b0a4a1b2411a85688b4b29944d8845722de2ad22ccc32d017a1f7c53784570c0a1594a9080dd156915962878ab487270e4c255455982421dda1c3c69f0629021655f8ab115162a842b285590aca1dec2f98a65070e02141eb86c90ad345cc54a45658aca182c2fa81ed0ef627b434a94c122be0a840558577043d159654389b10ef602f4a0086c92842269c402455985d6267c5408a57064e1d5a2abc5f31025) (ReplayFast.packedGroup 6 0x4a400a8499284a07fc29e8830809b532444985ad1bb2232a014c01501120fdc09480b30b2e0054a1283f7016617f41f683bd01fa00a4026808706be0a3a043c5fd08ae239c04382a5137a407473881072959021e6bd87e310de24f2026c5fd028a52c44f4402982aa14e41fb80b307da06a41a5872920323e8c73881d100523f1408e804d02821f043e2808702f103f62fe818b04aa03f439f861910fe448c6bd8c9b0c9e28a207ec5fd08ae03f4152847711ce20dc3c48b0684ab1ca40ff861911161e1423b8b4d139627520c5c5fd04aa062a1afc45b02ee21242e28e8881fb115c2fe8d7b02ee448c744890b105e179421980fd14050a96197832913f109560a28bc50ff62f4a0a2c5fd07ce115c744822f02ee05120c5cb3f168a2ce459e84530735054e28a80dd1155053e2d18c9a828b10cc5ce40898252005412a81e103c605140a9814f08920cf4152818b08fa0224324869f1bde3fe20a7c01504aa078c0948449067a461c00a81e3029e0f9c89686f306e20d7c1bc89f30a2a252c4a380e686e326041b8861886f326042d189f31752511456d437190fe448c2a4435f8b462d1219ec33f101a0ddc30742a5834e0de403684268533019c4ba42558b1a04a400a8da30702509414c816904aa4714741903701a252045b78ef91d1250ec22d80ff1465095600a8299039605a42c68da30702509437985b303160a9400a81291b46509412a8d670dee1ae434f8ff1062a4ee499142559ff21b3c3cc80890c92095402193b9279e538451a89d712aa3a2214cc015025216346d18381284a076c095815502a60cf4741903729022dbc30086191102222c3dd87850532102c3f5817c867b00540ed815302aa368c1c094250de60a94224833d0dee4c8c7f8869f0ed6522c35c433d9ff21b3c1b88def06be49ec340864d0ba2173c1d642a58c260cf214cc2a50532418c9919000870304a400a833f101a11241bb860f07024c1c6c0872702ce11940768a7104e232f21bbc1f306ed15265a48bcd13e60e845f543799ff21b3c03681a70112002c996417d95a60f2c56a4129802a5094234801502fa0cfc0c2859507da203490b827128a22234a2a85d501de183c0ed81290a9200fc92c83788f331b3c93d893482fb05f4234801528a21bce02a80b28dbf1b7c660464f8fe22c02205cb9f173a193c568437b8b46306a19ec76d0c3a22043dd8ba913e6515c56f417d88d2455400a40cb8176102a02ac74900021cf4585879b146500561a580e3002a015413d913680ab0054235801701950056901801506f605f419e401580aa0dec68e801486f7003c02a94c5002e20441a580e306ba1bcc550861910fe222c891878514de2af4543845727f23a246bd843301ae05a454d8d1507d60dea379c00f06ba0d2c071833d072f1df476e433d801e0154a628017067a186444087bb072e2ac236ac46504de230a29ec7bb159e277ca1c8b5689232c043f58c0c802b005c19e800f298a186400b887f1102448c3dd8491002a2ac46bd89da802b003c00a879d14c112465348a5519fe299a0fdc5e9289207ea242d1e31e0111f621386ce867b17a42f38a5a85d748f444042a3a97a3c746e6422d89824362092ce910546421c85b411f835a25aa02ac4850aba015429e40cb8aba1d24906800080ab12140f7834b01c6032c89b811f0542005c3f985fd0c22034402a82eb0a463bb208fc34b01c607bc0659137002e12142fe8469224e047c2e781250fe6034402a82eb1dd9049637d88790459047e22381ef08d20cfc8f587a30bf6047c18a86ed0de5032e242855d0696038c06587a31a3a005c23487f30f321bec19e40cb8696038c00b87f3090a17f42ae87490002032c06b812500aa179c30d887f08fa2ad2092c2cd129d032e224834b01c6005c3f9877d090a17f42ae8469224e08742e78125123e366c48280cb00aa0bac7768701045a36e413586d488fb215c2fe80d100aa0bac27085031a5a34c4248430b88fa0c2a3f9c8eb0fe62282116c7010df608b416ac2d5062d1fce28a88ea8fd710ec2f481fc87d70fac94646d5880a1b523ccc6110b761faa36ac91f0daa049621481248c2718444c892cb13d50d261a4858285a310f41684485801e12122adc43b0ab5138e46084e2866b35ec0bb912310fe4f04a6b85c50c260cd23aacf9d1cd501ce68b807281c704c4002801700ae29bc2cb8755287a26c2002c005063a038a3c5c78b14a1038e0718485802e2af216fd44919fd038e002831d001d001600280b2802b005c556400581c60b7c098800f090a001423584990bce0054430813b225e168c619448581c604c4002800f09325204448845d13ca344a16fc00f093204c40718c57196a214a149c51b0f31038e02b813101c6003c24c80050fe60a4c16f86e108aa121216fc4550b5a168c18f8b8527ea2b22149c00f093200143f984550cd61864445878505261b8416f486b8b46280a434c5a318792186300861911161e1431c93f910bb03a461b485388ba20a668980e9198d16b62d18b50890b19ac16fcacf172618bc21a85a3111608bc3c283e107960a4c5a4848716e507fe2f485e5159104ee4a584990b5a2972073c48509320b7a071c05716f50016a12800e800710d42f484570c02168c317800327f208bc744888101ce038c1e587bb000a07fa05bc4570bd2)) (q (ReplayFast.packedGroup 6 0x154679817918de037c61e83210a2a457c05a8597287d05f60a78a4e82f30154001815588d207bca0c85fb0436113c0a18bad05a610bc38a87ac829f01543b8805506aa5064095814f00ae163c2fe85e512c6053430a414f8a4e163c2fe85e512c61854440886508d250642fd946322be113c0958143175a151c169871f1a061d6c4974141987a0504656414da55a44f20a0c2cb063e10c41df865909f6006c418871f100e45fc497413ba4c21eec44085a3111e12c2043c723010d015609d8055028230f4a238cf282830154527413b9666015602a8141000604ec3dd88810d2e05342f281550166221c9f0814e82ab34044538a3c829f000c09d87bb11021a5c39b8cae829b31f46808c968283015421a85e5000604ec0a087bb1102053447f8c37065a213a0a6c8e917ea373a0a0c003144e204c605413ba4c2289c4ff8c0a80ab04ec58a8d010c8a015459a413b828204ec22a8af6828b0fcca0f41418bca18ac3b4840f15de000c57f862b081a1864445878513920cb49ae413b80ae10c42ff85e502530f5c49440fd80062bfa05fc0c106760f1410040b79996340467c409f8e7a2c2a043c3c52699014e2f3822a805f23643634005802e29ba001c34b0006015c0178015013e228c002855d09e100be1a58003000a014c2cb802e80a70d2c00a809f10e602dc6dc86c911461cbc22480030ff211740f48155000a15742e385e900a6021c1658639063e10cc33d882f0f9208cc8e34087866a2b8a017c34b002a027c43980b71146000c3fc845d0a7200142fe855d0352344c30c8e8901c221fc440888b02ee448c3dd8785010e18e45808491132602fc0174087802a027c43988a3010e2b8a05bc015013e0fdc50984231a8d027e001809f002a5094590834b000a1fe42ae87690bfa015c30c887f2246274204fc34b000600142ae8057013e2e4446888810f7607441a5800300ae2d5a04fc34b000600142cb834b002a027c2f48003000a234444087bb297204ac308855d0ff211747448169016e222c3c28639105102de1fb81de813f0d2c00180050aba027c3fc845d0bd2217468940878696000c00287f908ba17a474481771a2603a4608405396020cd4588402f842e0854029811d02821f043c1896102ee25c2014c5a9184d000e00180871b1a0054397815500520fe40178a130042108c1a194950ce5021e00a80030932228ca8286f2805f0fe4124942880070054a128129010e2d5c043802f000603f204fc5970299000e043802f0b2e0c0400a81a9028a251c61e8941000500be0438aef010e112405b84350c0217a430c888b0f0a34541de88810f76443ca4e802f27f2027c43f91230c3e0474095816900a600540d4865f027615740be8c14827705ec3e389410f0d02de04381791841021e043813b0252021c0ff80b704aa04a405b8b910322053a12ac129029e0644a628619110208be3dd81d199fe2e2a0c8c01508920fb419e91bd0e4e0cfc6c09307101a11940c6819101da29c20a7c95516e615a45c5413b82522b3a05bc01528162dea043c087108a021c59980870276115c21986010bca373c91193f9045e3a24440832901ae05a43dd83bd15be2c9c1e5928d13b5021e043876d0bd2180430c88810f7633fc6754087810e168c22b843b0bd2180422480150352186491193f9045e3a24440832901ae0ef40b487bb297233fc09583cb029e02dc2ae8ca702fb0cfc23291bd091a1a441d8414f924a0fac4b44145810e04ee00a940b1629021e04380152816332a043c5a30bd2180430c88810f760054a0586de805300540148449028a021c24c91c50bee221c8998054810f021c00a942517ea021c09489df29c227243008619140e22043dd8cff1495021e00a9425002a11241528015010e07440148449028a168c0a7845b02761cfc0a98cc2827700540148449028a021c0e885a3029e05f41b98601128e0cb41e5901d01ba04ea0a7c14f128e2c1a0bec37b128e03f62d18ae8810f0054a1280152816074430082552896005407e8029089205140be8087051e116c6a98b0c84ab07445778601128e52120e8c015005211240a28129054a07fc5b78b5716f6376456740fd802a00a4224814502520744300825528960a9405980fd02fb05f41f083cf051d09560e88015005211240a2812904aa0a961fb91fc84ab02cc07e825511a21a5c57442558c0221fc44591230f0a35ec20583e1051d051619f83ed0289074609481ff03a205e405985fd2896095456083e1158907460948b531672535c4458785091205e45a6418b905a258c30d4179a81600520a2c33d1b51039e197832d17450226197832d15a101364e18ab7169d00a600a808907ee00a424c814502f22334026801501120fdc1f68029093205140bc814f08b6509439f815301cd05e600a808907ee051451e801501120fdca128145009a1804a428b14828b0134300801500521264a12808907da0fdc1de8457010e16340a2886b086611cc485883102d21eec0ee812b221e25120a2c04d002a00a424c9425128e2c8404483bd002a0fdc1f68029284a0134043894729fa04ea043c4570c02239c04389b70b960ca44da40878c02115c47380150932354c4a688e70c3208bc44584330f0a102c43d8ae2809b00540148499284a02241fb83bd02521ca40ff804d04aa021c23b9436810f) (q (ReplayFast.packedGroup 6 0xa4c51340b7803e02dc35e80290d2611ac0a0813118ca316c2f381a2816f04bc4789123105e02dc00f80e100521a4c4d48c8d12423302097c01f01c200a4349846b1352292c51e8a270bce0a5a00fc0e1003e00a4235813f029a04c409781df18dd0536014846b29020db209fc02908d6007c09f8131142a077c4dc413fa902117401486e1089a11ac52789c90d2e163c0ef888b1d12289c3c281771466121c4f988fb260228f200fc01f01c3005c5588a8b016e26c200fc5fb00521a3431e871f001e0d54300835928fe18644458785003e50f40a6401f8c020d64007947f0c32222c3c2835502823a240b98d1303ea005c5278a4b147a234c50c836b04a60384249801f0f8204fa0a6c13104a6316c34992e1029a31ba1b8c6930bf64b84527814d825605321b6c5972879077e2c781de86d71a5c293858f20b106268c48028829b17940a6862e80930fcc3ab83c1031250c2007c00f009200a2025c1e90bfa03740a9804b09c2140c20b85670f7d0d86201809a86bf00544d1435390b6498205fd2f72756109405f43438a461b620a8c5f902a10cc622d8307887245ba175c4311ae90b8620e85a08437086c5ab42df8a4e165c25842d98e7a327a10ed199262601ac10e40a5802e2ac42cb8a65014a2a1a0d1c43103450a5e2188296854f2204a0c8865219d0a969308cea852f11540d14293887217a40d142558faa22c2129c98f29b108fe1f6823e84931b84253414f846a053a117c3ed067908ae1ee86a6842b115c237420188520d820e8c43103a106462c687388283115c0a0417583e205d2028c1ef00a1062e0988c4281c70d2c07140178352005a0bfc435109d02fe226934680ef07c4452404b8bfa01da014c029017e012c349817f0bd2179c573417f8096309c014818b088602fc2fb804b0006461c425877d02fe11443bb93ab204a145c455819120a61bd437f906b20c60c1c14b8b988317012c124412f964e02dc57b404b8096062c1008601148e04bca22404b80964dd4014404b831602fc001804b040200a42f486010b52186444087bb13261df41709024831700a49ba818a8323110c3be939e831700a405f869300aa000c221877d230e4e5c10a83430315012e912939b04a2094c3f7804b0322001c3248588843708d45a44201805202fc34980550006110c3be85f7230e026c9d587751a4a086c2d4820116c9086e0c58b6311f22d2205fc0bf043630f2113c51b2885086e05f8c31091e309a0efc4390bca04f40ef4217842e41e41728894842f41fc80890b0817f1db405f4201a75a2d020efc60105d6186205fc02900aa000c22191870efa4c0404d93ab272e077c0c580bf0402029410acaf711f22b7a100d3ad15b204ec5f140bf817e2e2a0c5cc8d03162db205fcacf172602fc5b941dfa832075c82e418b95fe029630085e705bd00a601493fd03be062c05241df9982062e01481df08ae18040c593fd042a179c100843110d22452100c18b03be00a49fe8201042b000c1b58c031856179409142018006301c2478c0083bf09240c5c2010c02077c2f38003042a24840c58836842b0d4c513420180524ff40ef80551726123c5c0412388ae048a0efc02927fa08040018433191a22441ac81de840301545c541ff8c7607420d1c5fd0345077e22b821483a3114ca6f41a38b2e24520a7c32b07b60a9a01bc037044e1f9c19940fd88364baa014c02901f9050622e8c5a816f179c1494029828200a40a780b682ff30a45fb822b1845053e30080d708ae085c891882f0fc217a4a308003029e5364601850d1809053e22b87bb000633fca6c8c870a2231fa05bc1410492015400180b701822e2a0a3c17f028d050601481d101ae180422b8217224620bc00194d915fd04a628d81de824718040944029805203f636f8cc11376331a014c02900aa263c07e85e902821804091814f109a186c4d7851718ba44bc612414f8bd2335c672822b18c9048e00182d9026103f600185ff054a2b3a05bc255159e52743dd8831110202dc4af833129b102de5b389af16d100a611780fd0246053c01480b6829f115c0d185a9029e335a0d1c4350bd2115c30086192446239c744888106520efc0b487bb19fe086a091c0031816048c2d48c84824717a4300861911021eec0ff40fd845e03f42f38b2681fb03f430081232922080430d89af034508be02a825503a219ac117861b0c322524286851116f908be440822f16ad02de22b80b6868716a457c42d9992219bc60540b78c0202da152caef15ee2bfc596831f01d20e220a0c66b16ae2d8c5c085a902810a3e2f494d684ab17a42f38ac6849301545ab422b88ba03a428888aa84372f9c2d28ca6842b180448a420188ae21320ffccff1919048e22b86010245074602a8ace8323011c9ca893480ab064402a81d103fe1a4c68080d1110e1baa0ffc191016619a402a41d180aa064452885b30a5a340451e8003144e0f5c0e884ff1d1507464748d010b9a272451e8a3308a62574473419180aa4ff44b185fd032207442f48003140e30c460581df86da186a0e8caef032317f40c894450bd254945254191a542000c57f89c9162a05f619682d882f326b4525414188aa05020a7c3d7188d050618f8762816f0f5c473405580aa457c05a9419025605e402b814f18de05f41aa80b728ba05020bec17d029e) (ReplayFast.packedGroup 6 0x4ee0018c988263000c11c412fa5a20884094c41b1bb501262fa860b1172209c23c4029800632c200bc0170092000c6398029002e01261a585f50c1607b49fe915f28c61dec9e38d0327fe5002014c1290052000c00b93fd08da10c41a5855d009204bc01992b7094a20cc3c98003257233ea097c2a128a90126001941902564ff42fd832708620d2c2ae863d0e3e51640ff92591962000c2fd863d0e3e518c8af80c7030650640a183c1025610c41a584670fea01241dd8565067220f42524029802e00a4a0c844f0bf6376c02984630efa4b7c0e484808253005c070860b0bea113ca0c93c709fa376c43141238642305a05fc00301ba036c63440338006365a00bc017017e00cc9e380f908da25cc2458f44802f005c071c00318e502fe50c8017817e00cc3bd93c727fa457ca0c9401016a04ac3648017064e097200bca4b140e293ca1085eb002d02fe01980e100062e5c1938455086202fa070c00314a502fe6c39123105e4aba05bc6051c1102960018bb7142e2fec625832b05dd027e85981d72141015e06d821880ab000c67b40338066015422080f9069615748af941928c6050c3be93750d1a26841288e0d034e065c7af8f3f00ae05dc10d4057982a08d45e6405581f2457c9fe80b500a61deca0086c9147a2dec6658cc1032e149c2f5850f1ad60d3a029c00319a100ce0148cc7088215748af877d054252ac70689a1034e065c5c78cab02ee3cfa014c68d00064f1c66840179012219c89e401580063312002c77d0009003e2fd863d03820d8c0284005863a02fa001c00f002e00540028003059a11a40f7844512a1005601485e9002e005401985fd000a502c0298b8b13be2dec28d833680a7005c001827b005217a400b8003002a0014a058033059a11141a58057226e251c0714029802e00540198003001e0014567823f066a2c2a00bc017230e001200bc0290bd2005c5138c7d192223fc44087bb1eca3232014c00f15fe005e0148016809f06741a440298052165c019404b8b763ea2014c029002f005c00780b68053012c00280290bd200cc46888810f7620ec05a80f68097003c02587b3001e272401480531116013c3c28b0b0c06543458a4053801e2c5c30e404f80a600a400789c911161e14007800509122b7c02793450dd2059a029c0050052003c48c8b148097003ca408017000a02dc01480330bfa029430c888b0f0a012c02a8603013e03dc04880430912481c4ce8052813f003c58582df1959014e0078adf05be2fba025c00f002e02dc0198029089a4c0404f400f802e048c0708ab10bce014c007875f0a36186c445878506aa012c5378015152a00143018a9b038205f4543412381c200148c38aa080970384029800f06aa2ac42f386010a36186c43f888110ae179c0258ab481c30384002802900622e2c0708005005200c401985e70bfa014c28d861b11061e4c0918b7b11161e1422581ed0bf6024431e80f70d06031c244811316922dcc0a5860316d9048e014803128161a4c32b8b6d1726021c5b940e180a603842f38029089600cc002835902a21b8c0638123066a329a091c029089607b408940e181c253f40198335000a07b4014844b01ee031c04885fb0c7a1a0c6558113859a11947c981670225038e6608c9f0a36207a070c0e301c1044e16684651f264574138811302e20bda071c1e90066054c28a80dd11fe105c22d947d10fe038c2708cc10cae329a071c8570bfa20542b3854e81c300148c38cc680a7014c1af844f03da00140148033059a00c402bc005144e277c4bd83351465014e02988e913620dc4019405380a606244d84053800a26c45278a3d0052179421880310246277a00fc3dd234d001600b80050066007c545403388d600a2002c033003e2bdc0028057143217a463588ff11021eec0ca8c648067007c0198189151500ce00f800500ae31bc2f286970a4e163c153401f802e007c002805700a602dc014846b052e00ca052ca4f05be2722019c00500ae007c05b80a5006502de029800f14ca2ac44d8875f025102960028057005211ac2fe80b7014a543401440b78052543451e40a5962a521c66085e9044e20ea019c00f003e001402b80331576299455889b10ebe0d7428d83528067001402b802908d600cc02a843f26020014014846b00ae027e2fe9481001e51fc3a486190002220404f87bb08721b9c15240558bfa2c546659487027a163c0fd4033800a015c527813b1391007e002801f0312015c00783550bfa2ac44d885e70a3600cc1648aa080671154156401f800a015c007835906aa0a5c1ac800f06aa17f44b1861b1102219400f800500ae0d2c8af868d00aa00ca00fc00f06aa0d645508ccb0bf65064014858f0a4e04ac3308546800b001400f8b62800b007c00280a501c62b3c4ef8a6f16da51943dd88810b562e02052c02908d6001400f89df159e2e2c2f485fd0a36190430d8b7b10fe2204a8687bb1726079c5c74005803e0014052801f005211ac2fe8b8b0bce146c30d888b0f0a00a400f868d16f612241298b4909f22db2052c9df003f007c05b80e1014a11ac0978130814b04c4a868029014904c650c8af7128e316a097c77d001e1e2a070c12f00520382097c0b7003e11aca8689a908ba180409788f1224621fc0988e09128e10c457f4131851e2c52097c9c9147a))))) (q (q (q (ReplayFast.packedGroup 6 0x740524517888217ec3ba93af27220104a55936f10ee005c319860906a9145619d8133265103a612983e701d2062a1ebc05304060f5c09d4203826203820c2c46504ce06149b0928d0e420d1c07794070406059a040c0810f422432288d0550ac240f2286c1a903ea4c22281c4351c0d000e0018b30810b000c04244ff80061a52102c003040913e600193e889e3000c97744e18006363a258c0031bc512960018a6c8933000c51844978006285a24ac00316c1124e0018a3a8923000c671448d80062922240c003189511f60018b0888d7000c63b442780063292211c0031939105e0018ab8881f000c664440d800633ea205c003159910260018b8887d7000c5b843e780062daa1edc00316f10f2e0018a9e878b000c65f43bf800632da1d6c00318110e6e0018c8a8713000c54943818006324a1bdc00318f50de60018abe86e7000c53143718006304a1b6c00316a90dae0018c3486c7000c617435f8006307a1aec00318750d660018a7886a7000c5e0434f80062e9a1a4c003168d0cde0018bca866b000c5ea431f80062c4a18ec00316390c660018b2485df000c57e42ed8006271a16fc00317d90afe0018adc855b000c5f242a7800627c2152c00316550a5e0018cf08527000c654428f80062fa2140c00318c509e60018af484df000c634425d8006316212dc0031719094e0018c8e84a3000c6774237887608da122c5930c8509069198d04847317d4899809e83ff059c46c831683d3279c1e68a288393072456880bd15b1072605c80bb1741071e1208445228e0c64983419d88364c520c8d20b20e905f607c8dd082e717d46b440a39da6028c000414380062cda094c01706aa514c094945081d7181c423409f813e005c1aa86090b6a13f204fc143013e005c1aa941922be4ff40ea81c70472176437e81ff125d027e0a18087002e0d542fd844f2832457c2ec93fd013e340ca00945926d21ae407586ff0de20a847069453233e05cc0eb81c90b0d05ce001817d28664adc0ce409f8286027c37e892e813f000c00b835527fa050c2ec87310e2205cc381871f2832021c17d915f054238348cf8587031a072404f417382864ff4a2c87030bb21ae438f9419010e005c1aa81d703960a84a29800322be0bec22785fb03da0a845d680ab0aea05cca26809fa56e027c0c180e082e706040b94143a832050c0eb808700a6062407081e7092d050e8af9463010e06440a18e0d0129050e00194190322071c0ea814328c6021c17d915f089e005c1aa81ed011a008c05481e9256e064c12241e9810e07a480942458b0e09e415f41918006021c17d801706aa09140f0818d256e0b1c12885230321091600b8355010e0912128c0031ff22f7a122d15f089e17ec0f68bad015615d449a81888473340c22785fb010e005c1aa8d4528b24da407585871c1a465a113c0031bd1086e36584d3099a102210cc00318f61c8c66441ffa8b21cc438884af0b0d07ee0018c1f24de31ea0f4c00323ca03820f3c0031ab506060c0800319d1077e0018b4717d24a6442341918d96064426990c6834f000c9c641a38006307c5428a3a833b000c8628ea721460444529417d9c26067414d817c833b000c862829b1d4e133452241898006338204fd09b1ed2027c27a909882e7000c02980f902e6062435180568313000c6fe855513ba285c0be89228307262c08481111ca506060018a3b140a0c7c50b41738006027c0b9817d03060f5c0c58b6b0302322a0c1c00318b22de465f818181b614647b6417d800628941eb8a3a82e7000c65b83d71905027e001940d20ee426c74984cd0a3d021e346803080af052c94c8477029620bc891808680634f1c02b805301c200c40018b9700063264001809f1241015e8af80c70896082436d801706aa038402984e702e6015c0a5417380062274a0c814322be0f042258209030217ec0f6945d0c1a514c95b92ab239a01ac034805f0b0e1cc40eb85d90d0612541404057a532021c891882f00ad021e0018e391c3a31a202bc0031242326200bd425002e015c043855d0ef605cc40e417788ca09bc407880c82e711942fa81ed089e4ff468194010cfe1cc47c98153859a1492043c087002e199402b408782a605cc0bb8057002e05f49fe87df278e2d5c5b9832d010d05f63ef89de82ef05cc1eb84310aba015c0a9874927fa4f1c8af877b1c1a340ca2c91810ef61814000879f121505ce0a982d90aba05420a9c01700ae11940a941558e321bb43a241538bea07b422793fd278e1dec29280d31a0618a4a0041518e920002043cb93010e22d40e840578276000c2ae80570d2905360018bf28297000c5cb40578cae015a09fc003188102de133929c80af005c02b803102a9015e00180e100ae33445cb8c4107ae4fa4500809f905e448c71c8cf680af000c00b81ed08960b345cb889d0dc2024407b92110e5a091406381131961005e00b813f2836311409f941b002e027c513869304b6506c32b8b6d192a015c63c409f8296005c09f80b7029a0c9c2ae813f278a005c3a4941b28324ff464a8c790b221cf41e5809e829b506c513414b827e005c0a640b7827e005c0a5814d02a204fca0d801716da0bb405b4151827e005c88c80b528362db419384550c0a036ca908c8d0a3232120a6d41b18f9052e09f941b002e289a09fc017284a) (ReplayFast.packedGroup 6 0x3282102c1510842337a05bc465016d07de13581fe83a75394002414f8d363dea043c5f5117211e46ce805f044500762f682c2801f38e41524005801e0de4070801b003a0014070801b0262007404386e1089a08140d3814f054e03dc04882cd016a48cc9a08043094e1cb4903830b0c7a11442f18323298e0cbc15f41a782ca0dec21a82ee82cb10c421c831e829f006c0708131003a021c0a7820506a60cdc15682bf066a0bac373414f803603840988205003a021c370816505f203dc0a7827507fe4274277828082cb0814370844d24664d040b2809105ee09cc167930507fe23820b2c2050dc2010c1789333094e05941ff8fb5213e1514206414f87fe3c2a00ec131029e007404f82050346069c0e980d102f207dc86687ef272a534c72041f786be0dc41b18aef08a635ca00ec13103ee0d8c1d6801d15de0dc4221877d25fa0db422d830706d507de098801d029e0cac0ca414f82620d3c156814f003a0afc221877d066e0d4c97e834908b60c1c147401d8efa3b7400e809a83a70e6c0a783ac834f069c18f843906f5062e22a8142817f0c9c0714029817e00a424a401b83a6006a014c0df04b5006e070818b02624dd40fb802901ee0654104801b042612c4196836d06c60dac1838aee84270f6c1e2801506620c7a0fbc0e126ea07dc014c131027600a402941f781c20344370844d2466062c90081f71ac20ad44c641f7a6ea07dc919920107ae3d1c8098109113507de0fb80f701f2148c6e841f7a6ea07ae1eb81d083a74dd424b41d181a205e4774418b81c2074c0c5834b013e014c1eb84f104a246140a1402989e20f5c128802903a20c9c8c2827883a307440f3c8310f76124a0e9c18b07ae04c4235839b06f6027c229918505dd062e2219156801f003c07040cb826204ea007c00f0196014c098813b02620f540d49148801f032c137800f0066014c19783270316074c1f5848103ce0cda0c5c13107ce062c1a981e783d602420e9c4530dc211340f3823303a6102c15f827903d7090c0fb84fe83cf114c370809105f209e405a835083a70cec1e184390832493c0e9400f801e00ce0f3805280370dec19683ac801f17ec31e871f003600cc0f5800f283107ae098818a80670d2c2fd863d035250648af84ff0066003c913936f0aa207aa00dc3db07d612c4a0c813102560f9c00d9143119102c6058842e80670f5ca0c81a90802084c05980330e9246b42cf90c88427518c306856d09ca087a104c423065a0dc20d1c227034506560688ee702f348fc0bc836281971df4101826f01961a343b9950b0e3e178c0ca92fb08160f9c0fad1670c7d0656065868d088606a404d83bd2a1a05843b9871f230e1b84070842708d611f42408195026610e43eb881906b608cc17c923305260bf406f8f328197032c137820901c2461c16540cb83ea034407081a90426109c2358371019606542f7813308721f643eb87b910aa20641498d890a3a1b2424094ed01360d0c38f83bd02c20d6c1718ed8842707d40708213075a0d8c0ca923f0bde1f643eb8855103218fc38f94ed0d9236241b54213827610ec0fa817901a2110c0d4833b078604cc0fc87d710320d5c38f87750bee084a165c36d08160f9c1f58409092a0b2c19080bd086e5004681941906760f0c364871f02564fea137c471230e0384137816b005109be014845b07a208441d080db04dd0f461e887e30b0247240c4447188e2080c1eb81a90e1d11c6107877d08e2108c24c84b1026211ac464882f224638e4149447180a60384098813b08624a643524429815e152a1dfc0bb22d50e2e21485d2863b110c9904319871612ba176c4df241908b626184bd045a135475542e9a32a465a14fc64d115d08d62328674829f0f5c04f814f06f60bb4177414f813e0f5c14f82ed057e08d41968437017a0c640a782e91006104c2384319901220041eb829f05da053e04f82bf029e0c72176c5ef1bb10a7e16d809f01a202f419a82ed0fde4e5414f83be85db027c05e82db03f6068c0688efa82f305e424680c105d905e605e80b90631030e16d80c302f113a62d38cdc847b19dc11e44db9e3213bc86d44d78bea13a45d642a98d6a0aa20c5c18b064e0dea1c0c1350701125ea12809e88ab10d4071813b081a0c9c22a93108927050c7b2825086470dec18f84230e6e103a153c4e10926125c19182a685030f141408df7084d0bae3ea82ea89ab12f425f8eb8897b130c11684d5097a3ab2116c4d909ae08b2261c4c328e6136c26290d2825b0f8c096452d878e4884547429d853a4302293c55f0ac23fba28fc9010a3d149669380a4837315d4a1641ab8e6a14940d581b91f99149673c81af1ccd147e45984cd096a3ab228dc4350da5145e30485b50a7514562f98f1e885b0b6466744218e7a32821b0cf0906c10cf62778f2685f70cf49f242098592050a0e9c13325a614520ddcfa51ce6464492941b7938202e457840ff9cfa3bcc07f8f5081db235c73381b71f3103a60748755037a06ec72f40e99cd23f740dc8f9a818726b405c8b26814b35bc68881ab1b0502863c093b2812f0284076842d0842030c36482f70f5d0076220877d003a145c349887c803b00743288402803b11042fd877d0eee1b5c3ba86c905f60b2410483f122be506415080b51c1a516409581d304e61bbc0a6809701d2)) (q (ReplayFast.packedGroup 6 0x3f2c0848f34864340e40848f4882ab0b0c151903881df009c0e781d90b6a03e414780b7816e05140aa8a10804f03bc19093c507a20f642da802729f20f3a1efc323066a43f21c8c391064e0cbc5d943d187b20f4419093c50c1603bc2da8e4d08c60f3a1ecc3210c1613f21e8c321222e0f449e280ef079d0f462da9164879f1d243d28001064e10b21e6ce7902163bba1e2c7a500020c941d5432181de0c84071832703a6014a190c0ef027e0c8407140efa30e0f14077846928a24f141e3c0b30e920004216832f07550f16077846928a24f14420828fa78e1d241478000871b014c078c32f029903be31580ef030a13fa077c62b09fe515407880ef230e068c370838d00a10a768d980ec85230a4414e90bd0ad6432214ec56105390eb603e807b06b10e862fa8017279a0d521cac19d23050e2631986fb0c6107360c7800f039a07643c0863707424b3c68386ff0701063e0078389031e0e549e394b70e5201347734381870240f4191905487070a8c81d438186d60cd481d418f87024b3c0c781cd03b20eb414f92e5016623dc1c143ad839a076405180b28703003c0ec8380831f003c0ec8381031d0e869e6839d8ba223749d2929e8703182427e418f8166083c0e681d9259e4534051818f1e9a3d242b08f34831f1ccc06e8beb069e0b541c041158176037428781150f6a1edc89187bb031e36421cdd0a7064642ba1cac239001d0e260e6800f25a20e24716439198aa28e41928bd287130734007860b044211a422c92d0870714447e743739c720152007c14d000a0fb41f8809f06e60384a2e8523001e0c7c1ed83c5002a02ec1b480dd1dda4f247a5400f891220bc41891230f76003c7b284091c7212421b9c00507e202cc07081d906e6014a1c0d05524e200021b9c34f029a0cbc80c400f801e102a08bc4dd022d0dc6268811686db134c08b436b899e045a03ec07d022d0da628c811686c7142c08b435f899a045a1abc4cb022d0d462ce8116869f166c08b434d898e045a1a4c4c5022d0d0e2608116867712fc08b43378976045a19ac4b9022d0c8e25b8116862312d408b430b8942045a17ec4d9022d0b563588116859f0b5416740c3935a030a0e3c3f9038d0bee0d48a0a85e70fb417d4201883a0802178c52904050bbe28a820285d70f1c2968a7485c7004c39241f58992045a0c3c13308b605ac0c385c30d0d061e1ee81f5030e1d441b442dd910e504405942d58a4e3fb42b590fc8147028c9b542cf9fc643642b190e6859717042f0428b85960a2c59d42cb81b603745d8407b80f6045a161c513022d0ab62838116836f06dc91f8bf680e31aac038839c8307060c80940c3818630c2152c32d2925078e0ee8ba1065a2f3a0eec32b065e305a0dac06123da22f40cf40ed83c6069404240e981d206d407641ab83ba06aa0e1ce3b022d06ce22f8402835f167c1f181c281d303a448381af0366398a10dc21b022d06d60d681b50362399206ac0d5022d0a8e24f811682f305e40688e86803f032c09982a329aa1f5c2c0801f022d0a8e2f1950a85271f6c528428f885a0cb43b242858dda1ad4356412d825a0f941f083cf152d04b60968284851b23d448942818706045a03fc07f022d08b6116811684f31aa41bc42738df209be49a8116830b0fcc0c2425b8a3e045a102c2a3022d0626247811682d316bc08bc11702d232e20bfc4f5208105a60c48169245e2e020b4c1890efe096c0bf8b1f278e02140b49505184e10ec66e82dd07d232820b4cc8502d206243bf834b04de096c0bf8161031208147d9426fa7520622132c0bb25a9096e0b48517031105fe0bf82c9170211040c487810906117c6508451275e04ac2fa816919b24f349d48607010a13a43d842099e8a135c7e2417f9972045e523846d0312045c58f8239010a0f8c0bf818918c2335c12d8c27086602f427d883510161dec23d9400822f291c66b8189278e3d943ec87b9017605fc63094b3022e33620bfccd702fe115c13282090a12291c66c832d017a45e2104c1890ef617cc9f9816882ff06240b48b8108d251445538265148e0cb42f987df163e1dec1f1817f190a11243bb86c919ae3354209855a82ff02e4196816908660624099851b02fe07e41048cdd0fb23a2c1c287b90e390996613825ba78e0622128c2f307fa39ca102c12b275e0a320b4ccdf04b62a9c1288b1f040a32e4132826f04e6321413281890a062e042cf87d70b020e54331816912da3282139c265031217cc21a844904e647143ba8cdd0e3e17b490285d684e71dec0c4426f9222335a132c189026604d4642852919b908161288b1f19be096c553859f03120814642813308720f741328b8102da08344e784110f9e205c410864684cb48bc0c44205a23e081212dc25b040a504c0c4425b84a22c7c0c48cb9086a08149e28b8108ae291c66c916f19ad094610282511972195c0c485f525c20b241bf868f148e337c553859f170205b40958be101320f9403c8311041a399c3e6845d242a01bc03691231cea39bc974826484a3062466f844f05e62e041288017154d0946576834c809b01341c889d8835706ac042411f91ae047c07641e983d227a2121c3cd18e9089e11383df07b20dea113c33507aa0d4a001c00306e60e2409e84168007000c1c082ee8063506c018421389ce1b0c16a420988a6) (q (ReplayFast.packedGroup 6 0x2ea4073d3c701b5009e013808481b7009c06d8359065e0f2a06dc2030346006c29c80d9004e017411380db03820afc203850c81b7080c197807906f607040b2831f28ba0914059401b81b2009c02e801b065e036c0d1820307960704113837b00f20c7c09984070375036e00d832b065e01742338027278e306c53e82f100f2236c5ff82fb080e2bbc09981ba80372f5c1968ba9278e03640d1801b05bd036649886708113022406c85630ad63dfa06cc74b1e7102267c18f910ac23cf202ec05d080a0222062d34f016f1be418a408980ba021403d80b7011239ca05bc05d025902561758095178a0f0c5dd4095a442090a044c05d013101f637b831480bb01f402e80b7004e45346e8407d816e372402ec07d004e0084047808d016e022406d86f90dfe1c0c07380950202031406c80f924ca03347558e8d1d7a3aec02e84ef04c607740ce915c819b0c8c75740c5a4f64d3c18a8e5b1c9e0c14066409581ce025493d934f062a031471e40e786e2042c768934f01cd036e077837106da036a077c3cd0ef60dac76140e7866e3c6206dcf2102163ae203ec027229a0084047808d0472036c4fa807d0632039a06dd3c7011d01f64fa8729062a01f40e4830e81b3036408280da81cf20fc1c040db9ede03641a4810b1d9d03667b7809502020c8c72a4089811e023411c80270111025672183231c89022617893c70e5201f404a80d9065a25540738089060e2e8206ccbd115aa2f141988bce80fb0cbc19581dd00fa306408a8aee816f023c0468239004e20ac047808d0472090405b40d381a63dfc19a8f8a81a70c8c1b58f80819b0e440c48c51065e2eba05bc0b7011e023411c8021004e48cc06286d1020a39e41918e74818b0a2c1978474816f023c04682390042392c919837106da0cdc7c5919f1efd027604e8f2106463c6a04ec36b066a3c62046c08f1082023c28b808f016e02741e2808c816f023c28b8748813b1414047c0050ca200560138021002a060427080bf07b6097406d8005089a1b8489583f307ae33347a34015800a00541eb8203013e00840a3809d22560fcc04781d0813b00540d1801b859a092200ac3d7004e080c04e801b07b6103c1bd935724c210443e991231b22005200dc0f100360cb4010912b151204fc047c2cd011e267204ec203013e008418f832d065e2bbc15f82cd000a1e448958175011f1134370823a8043008432880050042445c2da802107f60fc404689270a0a0f12046c88701364ef41fd84610e0d005e00b835480b74bdc21f842512dd0086010805b0b6a0a3a01bc2b1056e227a01ac36d2091008602d85b5006e00d41f98021058a4a94137402180b600d401b8021004e0234047862d01f24d0a047c0f920e9023635b83f304ce0af404693c704b10236021808c80431ad41f985b50472009c047809d016e23f413381cb24b20af401086cd0f221be440d40a78b320bba04ec0d101f24f3a047c543047e071c243826d0dfe064202dc037006a0f5c02d83f30009016e73981051e8e0cdc1b69027269e40b201bc035006e016c2da808f014e39fc04e8e73018a27d43a9875d000239ec12692e4818b0f1c22482f2813b16d404e40a7811e016c2da809d011e016c2da8239006e00d401380a70c5a372483a8341243211141e382f301f1029e082810b004e3d6477c89fd014e076c30780f923fe0f1a04ec3ed078d023e02d82390b6a16dc01b80350b1a023c04e807d1cfd02765e1808f016602745e9890315a9023e0478095013a1c8c5e9409da78e0cb45d4409597760cb49e38b9a811f0cbc195808f0e464f1c5ff408f86560cbc9e38c1a80b700dc0d18a0d07ae080c04f8037006a016c73f903300fa075c16f835326b60afa02dc219065e0b7c3918352806f0e342da82390b6e00d401393c713ea0f1c232805b006d02369dc93ce80b70cfc1f6880d08920ddc1178da7104900dea2c92370ef612ac01b876f0e0a1c3401cc0c3061d00de3bd85f30eee19e4068812104b64f3c38980d3068e188405682ca806b00dc01a8039278e27d201cc0370be608e42da85b7006a07640e78027007252dc062914d078e05dc6e88465012a1884004800b0426178438b85370e360ed201cc44d12b611941e34037806a068c153844d12b611940024035806e00d41eb809c806b0f5c2ae827d03b2073c0ea81a91f8e3e9400d811d06fe00e404687430af21d04813805b024205ec81787c70f9646943fe9257200a0aac7fa803512710236047808d028a0edc0c082ab089a1b844c282f6813b07640ea8fa5039e3f1c08e8037035202cc04e85b90a7209f41dc9027066a40b415c8ff50f864b5c819409d800215ac967803703b20f5c8134037811e02340ec81cf03aa16dc2da8239016603bc19086270c5a188433c8037079e3be4066934101564114a1685e0806f19e419a83d1020200dc7788fcf019a4d042b580ab0ffe000201bc10104fa4b6415c80371dbe3f0c7e080d105b6199a01bc30b0dfe00dc817900521fe3fd201bc101200200dc7d690ff1f4100de08e80370666027406c87e9260a03ec6948ee487a30cd413e8f351e5e3d1c7a792d905723d0c7a092ff10720cca1e7c1011eb10c860e780ef079e37442da80b30472023c046827d03b207548cc80cd013a0c84185831120523e9c08e8335006e412415c8ff6879f) (ReplayFast.packedGroup 6 0x22fc0448091013200e49d88315083e0abc904409180f20224068805b0096035c9e740898a46016c044804b8a46012c9ce80908097007c042805b00f6116c0b582110fc61604025409180f2007c042805b00f62c2c6538115195501e6291801f010a016c03d8781041e11049c993af0cca445c241812b01f20ef4228845f117e392c0df80991b3a05ac0b683f510e24ea4657405b80b6024429185570122148c00f80850f0217d422093af00f22eb488b848302564dc41de84512752083452840bf8e920a4c000405b80b602469e3852280b7148c05a93930185015602d89e0803f148c02a87810742007c061405b818226d200fc055016a148c88b8841039a0fc41fb8781041e128c21f93d300b6109407c82f504ea007c21589f3011a095c1b68e50803f148c420911707e21e049e983f700aa02d421f84a3084a0bd413a819d0dea083c07c805b039a022400f813913c501562919117108207341fb878100aa024402d801f13e5016e37f805a8123148c3c0911710820e8406881cd1c92148c88b88410f020e8406883f7061e1d84773805505163b8a02ac523222e0fc43c083a1011a015489880898f02083c9e9897280ab148c88b83f1011a21040e687810742083c02a93d301f208ec7288ecd06da48cc8cf8f7080ab148c88b83f1011a1e041d080d11e2d012e0b5816927b500ce9218204803f0a049218124803b007416480e101e20074164814301c200cc00f80848067007407082c902f1007600e81a908ce5174059805502d208742df8382803b021402980e1003a00cc04783d703ce11da019cd1d013d007600184671095000e101813b00a600741bc840d000a00741018003026e00cc0b0945d0166164c025403380060014070808901220704019409181c202fc044c3d508ee20cc2c08003081a04dc0028467012218341ea847710661e4c2c08831102e04dc0f785fb089e148c42185a704560ce40e286af011201d412d856f0435024600e80e104f2042a00ec00500a6080c070809f003a0f5c0c5401d8406038404f8143011e000c0c2801d027610340a692610aa60f4c3eb84111032185a00ec003030a080c04f814306f6103c93087d71032050c207820306f604f40d383d704320d6c119809103f5000e10180cd034e050c07083d70006023c02984f908de20bc41891230f76007471c825324c20a5a00ecb9324c20f9a001c1a70286000c02984f901b62e4c252801d07cd036e12a823703fa07e42e185ed016a0d7407b80290265033602980e1013e50641eb9371016203ac09d84f9086211cc4188865029638242e185c9010a1a1420640b1889e17eca5f4095819a08bc75f408981620b2a03cc0e10f021a2a036c197011100c60708099075a39ca00dc2c9003601b401885f5025101b600d82c901b6038200dc06d0406006a036c01b02e605243d5844727220214164826300f2025412f83c1018e01b496880d7281e06f48098e71036208220dec05d03d239cc802828913e501b612f82630592003403681bd00ba07a47a390050606278c1448e7283d3279c0f441bd859204b4809409580f2098c00d817302ae1eac22393910bea021416481ed04a204bc067878d202639c405581bd113101e600d87ab04b9006e042809500f201ec13182c9003639c203cc005010a0b24113809522be099414a8e7300f2053214ac9a5289e34ca132c2c9080d025604a80850592101c132901284a327d43a69128812b0a5404282c901c2098c152844b0fba09444f38094854b038416487df13e90a56042828f80fe27ca145c29513e5099616482fa825f17d4305812e84c7098c03092791a6622e2131c60b25a2088402f841b1c4d097616484048197032c0a14123854a048a126c2b3062505160a290fb066a436a124c4ef05ce30c2122d0a9064642d2121d07f21b63e34333908e847f05a4271423b9ca20cdc7b54239839e197499f40cd86e20332117c33721c108061008371066e4342100cea906463ac208ec11d2149078e1af8e7c83bb13dc2798f48806b068c01a83571cf5076e739835f2051075e753835f218900d61af803483ab4efc963931322a5074e188835f1d5d0746879835f1d81072e1ab836d1d69072674181c7866e41120ddc1bb1d760dac76041bb86da0dc487d40b1816217820d1c0351ced06560ca90f106be3afa0cac1f506e23ada0c8ce7b06d639e20bdd05d06e23a0a0bbd053062241120bad06306ae414a09fc13f06ae0c4481e4165869e0b543b3413386ca22c2065c1330195051e8618335217505161b5832321c503ae0709401028a1df401994010efa014c0a580e107ae03ac02a4145925e113c0f6800522be031c071811381221a0c089413fa0720cd482441359d6e0cdc86b411d866e3a5a082c39b066a0dac85240fb883649ca078c08f03a60652077c3f301cf0f5c80940db8262027a06cc05700a5014623282cd1c41009e013832d065e2ea2013cbd70656308200dc05d08ce006c06d802700a20cac07388db15de04d42d38e050f9e1eec8c981e280a3036c00d80d900ba03bc078825f15aa07bc2f98051089a44dc5dd92610fb2215407d82010ef103c6077802701b6006c5cf80f115aa04d44ff87d90fae21542c085f30ef6169c08282fb021701ec0e2410588921ddc07dcbcf0d9209945e840f181b61f7c06c40ef865a)))) (q (q (ReplayFast.packedGroup 6 0x23b40678230836b07cc0f681f1036a38d401141eb9b6a0cd41b68dab259e34420f1c2b30a020c520efce9d0ad63a920e8cfb906223eda0e5c17919ca0da452641bb85da3f4a0d1c36f140d062604185bc8187542c0684083819606240658099019a020c00092711a2e09ba041c0830162020c06680cb013203040618e7114a2542c8c386b28187033406580990106068ca02840308be120c395844101a2030c71f41a3887a0fa405f83ab014239c419287a4810703340658099034606ec68e80828377101c1ba8e728347035c0dd4083819602640418e7b06ae027c0d14083819602640418e77013f022c74140838196026406680c10a12027c0518f7d0d3a1bf491986b90cfa020a0ddce77013e0d5ca6e8e7a8313021403f807b13e5051e202812d03ad04ee0a381df02760d0c7614147a1ee435c1a68eb682770cec0ef40ff81fe051a04fc311013d03fe1888357217d027e1af8e748103020404f8e7d0686412a040c081207d027e73e8081013e40fc1a49056813f022c8334081810206ec04f808b1d8a0db40459104813f02040e581d0810302040f1904a81031c0c04094dd01b61a741be919f1b6e03fc0738189013e04ec2b781e98312001c00885e109ce1b143e892330c9623b435c868910e1062602b923281030204a6e80e70d3a0df492186f9149603140c4813914290206a6e80e701b615749ac919f24861a7405480a31a2e03c402b90651c6a3b141af908b1fd23ef41c7808104fa0a0c35c867d1fed079e8cc84ab002619520f2c3df21bd078602a82dc83bf43a417e8eae838340541919018829343ac1919100824f073c2b98127029106fe7a483351e9d064606b80890012001c27391f2830b06441b68184837b3f2c1888fc8836b149404241a98a6216f20c9c19306ae0c4487241a7846210a42a0407780ee00244444193a1ea0cd486a418f83de038c110806b1be611a49598574831b19748ea4185830a06420c5c65d035506161b890548303085c17c8c3082f30b0c1b18a4a82e702c4054416b840207d4100816b06223aaa0b5c35f040105a61fd81cc81cb3d341b58f4e805f03940b3802e82cb3e2c9488f7e81070be4041836f186104be05d80a8800704bc001415da2ea000a0a6c3890005052e1ce800280e301c40014149836a000a0a1d3e30005021e0438002827b4fcc00140a18142000a09dd3cd000504d60b98002809301240014133844a000a098c49b0005040e0818002825313f40014125870a000a090d129000504764f68002822b0c3c0014113a75e000a085d4f9000503de42c800281e71ea400140f1947e000a077d393000503ae45d800281cf4ea400140e3a5a2000a070c2230005036e304800281b3188c00140d78c42000a066c5b10005032e2db8002818f16d400140c18be2000a05dc77b000502e6305800281631dfc00140a98c6e000a051c6350005027e3198002811718b400140898c4e000a02fc6250005015e2fa800280ab17cc00140318d3a490c1be83148053009c5258a0700aa0ca406089be803b0cd47f040158fb6022c7ef400fa78e000e00180e0800b047419183711d29000e00186510009000e001800f0262007402b80310112100404f805f01e6015c04f805f00ca00c404482bb002a00a47a78f490676148c7a5409f801e015c001801d01260024003803b0a8102261eb85232052015c007801507ae14047a38109202500c61eb800f0262101c0184057801e04c41bc83d700f639cc200801d002a015c0444025858e0b04200826704da483a00ec00f002a04c41bc80cb003a10042038025013e02a405193cf2512267403d80291c95028e0078131004a0de400a80cb0146027a054c00f06f2032c0988025013e0b8c93f409f80f63984a798fa31e5e04044ac8ed6804b000c29c800f06f2050c098801d080e027c012800704fa032c03d8e61056a0aec6ce8f9f1f563e8c76b866d077e1e9a04fc02504fa010401e804500f638fc73680bb017219dc8b581e4803b003c1bc80cb07ae3e9400e803d00a701ec739401d801e04c41eb837901963e94171807b2215005600e8004801f04c4002800f002a03ba007c01507ae014c0078005003a077a007c0530162027c0d3801507ae000c054846f0bee18f441980050e3e1e4c0078165016502c60298015013e02c41ff801d034e0f5c054846f105e448c1b9814a8163027c0f540a989f2007427840a3a3c60572047c4410efa120c22f80050efa5004220809b18da17ec3ba94190742023c2a893710161023e3be83a105921104241845f0d1a457c29d860906aa068470687492332028a044c44f000a457c2fd81ed05422eb4054808f06020224075408f81c20f5c0c080d881131b742328f930242059c9644057a2be17ec22781ed07ae0384063863d0226038c029832700ad01e63e8857680730e9471b400f801e1dec01c400f81c2023c03c85b3019a0f5c809800f011103363be803880f300e43be8002801f0fcc0074039807201e41f883f3031e000c2d9817a811340641b88e7080f300e403c80888123074c09a40898c8a000a03cc039031a16cc03c92430b0e4f443a087430b9e038404785590886039a03cc5b3031a0edc1a287410e8601e49e885cf0ab101e60c685b303260782025cfe50ac643b201cc5f32799007e2918781003e016c03c804b01ae) (ReplayFast.packedGroup 6 0x11e2ee85db0aea0e4a01fc4650d9a0ba4139403b8bba176c044808b010606e40e44037807200ac045801d0016009c90380d10da209bc37c86ff006e03f201cc02b0112035c00e800b004e001404281ed11da033c1038153026a004400c80ab0e9a178401c811f080e1e4420040398ae6067a015c027001600ac01c8005053200ec07a91e31d0a02b42328313074603b201dc02b004e002c01c8299062a1b4414e820480731be43768521040900ae00581aa803b002c00e81ab000a00749dc80070016009c04281a51a3e1b4401c401da772001c0048027000a035c044802b003a48d42b984650426025c2f0401d8056035c00e93b90016009c0028085023e00ec2328005010a029400386d1045208d42c5840704e24ddc299813501a207fc127804680774ee4003800b004e00142028401026a091c46286d101a209bc37f8d70805700749dc800b004e001404285bd0cba020c08f826b0452100468e82470a9a231406881711ae100769dc80090016009c0028085003a035c044802b0b7a197414f87490106029423281f70426477a015c08901ae001404285710afa047c05285e109ce46d432d86530d8a1d1c23283a5063500769dc800b004e0014042801d005603a491a83af096600e605b820480574ee4003800b004e001401583a7246900ae06385db0afe14cc10286f90dfe032c18a803904fd007600580050315002e00e800b0116009c00285010632035200ec0050132009c37c81e28017009c002850101320c6404280d3020a002c05983510056024c1348061115a0074028928d27020ad404e8101014d00763a4812f059e0bb400e402b800a021400580b306a2009c04c850106320414069803b007e197404e8101014e1bd44569433055e1d2414682908017009c00280990a020c6408280d304d6013c0498d9d00160274015810104ce267450388ad05ca0512027c00501320c641348061062a03ec0a585870df60982013c04f004e01740078baa809f02c40378005010a016c03d80f9009e026472e404f809e02c407781130082026c02d806f000a021403d80f9000a397415d84ed1f2a0cd47c2406f92e6016a013c04f011e01745bd808d00ba0014042805b00f6013c284806f022a037c013823f08ee015c41a88330f72160408d81c5016a02f409592f3169501be02d8005010a01ec284806e811b01745c7406f82321ee441a88ce80bb0014042805b00f6142400f814112e6003c24588750232331c6358c370f7210cc41a893680b7277c002808500b628f40078a07149a28641f183c8809f065c07c8005010a0174027807b1aa2392c27692cf00ca4a4400480e512fa03da027c05d01f200140378ec9246625648cf804f06da3d3a037ca4b09de3d443808f5880bb017407c80051d923d244ac83371c95017607c808d00ba01bc0df408d949613bc0df86ff1ea101be002809912b203e437f870305720be40378ed5009a48fc0db801f024501be17c8ecd1ee609247f9405d800a021403d80f91c95013e68691972332467c3298e591b960dac07b8e568057036c027402787c611d2010c071230201bc1dd40179cd6041c79d4005804203c4015813f0dfe0784015813f29ba070402e8149000a040c078813f0dfe00ac00b802702aa09040e680ff050e0be40ce86b9029e235202ec149000a040c02e8142800b00ac09f94dd0c8a04e404680048293040c1a7802b01e204fca6e86ff0e06005c52580950292090419e410381e2040c1a7802b027e5374381809501e204fc37f802b002e0ae4053800f01a1029e17c80a6820709f41a7802b01e204fca6e86f90dfe005c0aa82b90566040c0688181247e136c7888f231e4a059c7824103827e055415982b904fa0d3c01580f129ba1be437f87030d5e0b6c17c8103048a090c0b290e12102199c84941659f1e05947b181678d760a8c4114155805603c409f94dd0e0602520a1c02b01e204fca6e8703048903f668580d1059a092c07e896e827f00ac1c092cf030904e60b49404825f0f7c0f2836b21cd04a605c8128822b2e0c06f8b5a81ff1a7c14386b881e3008409740cb82ce0e1c01740c781b6160c9608584814f085c503402b818e036c0944029801e24ac0538259251d008601080cb018e00a4078919929ba079c0aa8653002207ac06b8089274100a6010815d01160724010c02b018e00a4967808b01fe022c77c906709de40940108a4a81ff1bfc06a40c38e921a843a287190761018e02681148057031c01480cb0112035c04581d9002e03449a09305015609ec2f085370e2e1c4c01586f90e9d00ae01581d90052035c04480c7002e0904068827b260a02ac2f0934101961c5c0e7810301161c1415983b7062a04e43d2402b8052035c04480c7002e034413d9305015617849a080cb0a6e1c4c38b808b03b21bfc3a74029818e0764a0280b3039e005c05d800f259e072c01580a701a240e40de813f1dda15ac34d86b5005242aa015c0bb00aa032c06392cf03b250140e780c30056018c386870b01fe1dbc1304063a4e24b5c1598345028500ae05d8055076e0b8403187770eea1b74a2c8731068e0ed4232802b056609da061c0c701661d24061800081ff03fc9ea819282bb02ec0484155818e537401a40c3817e055434c40a7814e0572050c0550186110c050817c827b015c058813c819f)) (q (ReplayFast.packedGroup 6 0x467c01a40238006057200fc00f003a00142028407033601cc36a401d803a000c002801f0162118c054836128ba003a00fc01d0176001404c8003032a00640078199028d007607c800900060014042809902f241d41478e768037000c0b940198006001404280191fa602a40bb817500ca4b149409037035a3eca00cc00300320db41ab8eb68033006c75b8ec300321a740e9401980363adc00e8eaf06fa006c761801f0de23b1c75b80191cb9007e00d8eb7003a3abc04084eb0e124e1c14d8a4a803b12740e9401b86be43dc002808502f6024468b90f929ba0494921908d233e00b40028fd300fe06c4184805903ae21c43fb935f0696469411e8ff6803313dc004401385460022007c0050311003602590e080174b3c0e140098176002c0068cf3001232441f48cab001e33d404d8f090f7a0fd42318c6b17d614fc5c7400f81b6002c0018132801300241a5800b0176001400781b30135003e425800a80130014042800d0016002405d80030b7a04f4596800f1a2e12b4921810b171e061c655873b08fd003e00680050696002c00180090b7a04f40b08b2d19e6021409b83dd03a20fbc655818725422e3a006c00b000602ec09280c101e600240418b8f19ea003464892110f1e32aa006c0050016000c05d8125010a03040798b8f19ea05b4004808307d20b443a48699034203e40cb8f3c801700340058a4c801b2cb46638005010a0f8c67285ef001e30dc6ec8a4c801702ec007800302620014042807b198e33940e58c37171e0f8c05e8433065a1e5c10a4009817602a4001c0090026022c0e380028013004c044800b017212b40c74003801602e4002800900ae006c1648019000604740a68703003a003400f80b908ce51741108015a6260812006c2c90036015c024813502a61b34200400380460014005800900320b2400d80570116000c02488ed040e04d40a9874d0086009437c86cd0055000e002800b00120064164800302ae05642de945d08020052001c023000a002c00480190592015c05c81ef001a063c79482210006489c212846704160f0403480270802058c18680cd1cd202cc3a481de804f002c00d800500321a2437f8dd2801b015c033800d034e22a2011c0050016002400c82c900ae02e409080e31c1e03ac02484670082008c04580270b7a056c015c401061a3a9a013c05703de032403c4023801603ac23381210092001400c82c900360474381801d003f10041b3891d0409007601982c48033021c01e890929e6038a004c009002704a40054009801602e40f78005011200242f080190026087c09384ad23de020c13786f90dfe0072009c089001607bc004808b0026001400f8023100a009c2ba8280804f004c004801f00460014402808b1be60a02011c00b0116022405c81ef0bc2011c06a401f800a022400580b903de178400c803b010a1be437f801f003a020c2de91ef28ba3ca4202845902be047a00ec005003202e435a86b7003a0aa436382d7127500662998018803b02e40f780050039007e05c81ef000a026440286b50d6e0076794802f0aee006629785bc8013022c0058005001202bc20a852b0d7e192c32986c50e0a1ae404f880508d2093200ac30d1ce5002600580e10012022c04486ff0eed002600580b9043e12b404580150e0a1afc1378009267d005600580b9043e12b42ed808903de0014a359255236a0644008809304dd004e950800b804e002c230801f072e02c4002808527a64ecc068804d00c6277c20f807b062e1404724400b8026002c00a82050e06002c0098095002b004c0058027030a490c06240138032035c009802b002a152c8b0801c802b00ac00280150112035c00c800b004e16f417f893302be4ee4022803704de1be437f8022806f00142de808b1b8603da015c005002a004c00c800b004e177c8cd801d05fe00ac137897d0012532a015c6f90dfe0c544b28022803b0014009808b0032002c01380e7010600e4059921504de1be4a19874900390056009808901ae022c00c800b004e001404281ed02a600ac073808302b604342a580b3242a02bc3c8874908020c3402980148057004c00285bd0056022c00594010dfe09ba015c1ed0112035c002919701ee194c4be8dcb00ed004e044808b0032002c01380050026001c015924300d622b401c85bd10e2057c44481b501ee15bc2549255006d00e60738392806f07b400380130112035c045800502b622240f487048057022c00581c8803b06ec00040198016009c00280850056022c06b8089003200e405285e1003a00448da81c9248601ac18a401d8056035c00c8089001600140428039014a178408f8027233600749218d172576465c8a9826b0809007601580d7003202240058005010a00e405285e12336047c01b801d004e09bc37c86ff062a4c640114039803200e4015808901ae00740058027095a09bc37c86ff0532519c2f0919b062a352496e8023a79e0e540d14019800a00ac0058027009e16f429991ef004e176c01585dd000a002c02785bd01ee15c4299826f0dfe00fc01d801d010a047c20284070daa0064011403f850a00fa027c5db0112020c297804704de1bfc35a803f8d6e00ba01dc53503510066015800b004e006416985db0112001401d803f0802011c13786f90dfe1ad415882b70d6e00bc189871328e1) (q (ReplayFast.packedGroup 4 0x3403a865d090a002c133826b058a1bdc0144013801e021406d80b302da000405c81a10e92004c00ac3e31f8d004e64f82d90fd9003e00080db016602e45bd808513be0f8c006800f08ca036c05c8003000e002c1338011018612140c681828023001c133846501b602e4a0f83b3090a0ea2007c0850172036c0d0874916e605bca81400d817203e40cb8f468017001c06d80b928661b34242838a8003000c000800d01b648ac005400d8002036c05c80d904720062000c0110002036400c40018022000402f80188003003c0068011045a01c406d80b3017237cc042835100023d340cb81d505da1f6c00b8fe6801f003406d8003277e08b2006c00301b60034925816a801b036c0068009277e02a437b800e801b004406d80b30172005420282b10d6a004c255800d00fa01b200ac0db0166004406d80b9000e1ad411484ab00d9004606d80b903420e7c1cc83a70022005400e801f00be05aa00fc00301b602e400881a1073e0e641d380150152007606c80d70121005606d869d0041004606d801501b2035c256813a800f00748c38006801f23940ee817f1ea5001e00380050132000c10d8007000602a40028099003a1bdc018816a800f001404c8023000a003c2bd8d172486026400e8003004a0044003806b003e08d409681da804b) (ReplayFast.packedGroup 3 0x400180550176028a000c00901ae002c000800501b602e4003831d0342054405f82ed1f963f140848111021e3cd473386c11dbd002e00080db017229441aa80a08013006c000c0050002036c05c80070026002407c84850016119400882670185002606d80b3010a00240068a3d0b3e003c97487e510a2005c06e800302da000400a80191e761d647c384b312f1006606c8f58802f1abc03d82c30546045a00ac00d0012021400780db016628f497487e50f2a037437282ac801b004c003800f010a036c059816d000202e42e7885f0fc616041f181af002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32650 : (runProg 6 (evenMask 217) (s32650,get4 s32650 0) p32650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h34 h60 h63 h64 h72 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z696,(R (R Z4805 u72 72) u103 103),Z696,Z696⟩,⟨(R Z1462 u124 124),(R Z5433 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2386 45),Z6502,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z162,Z3759,(R Z7551 u64 64),Z162⟩,⟨Z991,(R Z4958 u103 103),Z991,Z991⟩,⟨(R Z1655 u80 80),(R Z5610 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z356,(R Z4158 u103 103),(R Z7826 u64 64),Z356⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨Z1996,Z5883,Z1996,Z1996⟩,⟨(R u120 Z2880 120),(R Z6959 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z542,(R Z4568 u100 100),Z542,Z542⟩,⟨Z1362,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1362,Z1362⟩,⟨Z2235,Z6218,Z2235,Z2235⟩,⟨(R u120 Z3310 120),Z7139,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨(R Z773 u80 80),(R (R Z4830 u72 72) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2466,Z6622,Z2466,Z2466⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R Z7641 u88 88),(R u1 Z200 1)⟩,⟨Z1007,(R (R Z5011 u63 63) u127 127),Z1007,Z1007⟩,⟨Z1774,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1774,Z1774⟩,⟨(R u113 Z2612 113),Z6832,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4273 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1204,(R Z5158 u102 102),Z1204,Z1204⟩,⟨(R Z2053 u56 56),Z6014,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u60 Z2949 60),Z7016,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z561,(R Z4737 u72 72),Z561,Z561⟩,⟨Z1393,(R Z5318 u102 102),Z1393,Z1393⟩,⟨Z2253,(R (R Z6298 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3355,(R (R Z7189 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R (R Z7457 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z920,(R (R (R Z4860 u72 72) u100 100) u103 103),Z920,Z920⟩,⟨(R u93 Z1529 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2494 49),(R Z6719 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z267,(R Z3990 u72 72),Z7703,Z267⟩,⟨(R Z1038 u88 88),Z5057,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1825,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z6869,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,(R (R Z4365 u63 63) u127 127),Z483,Z483⟩,⟨(R u93 Z1286 93),(R Z5198 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u34 Z2151 34),Z6078,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3041,(R (R Z7068 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4758 u72 72) u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1415,Z5347,Z1415,Z1415⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6343 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3412,(R (R Z7293 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R (R Z7477 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z959,Z4915,Z959,Z959⟩,⟨(R u93 Z1581 93),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z314,Z4078,(R Z7781 u64 64),Z314⟩,⟨Z1107,Z5088,Z1107,Z1107⟩,⟨(R u45 Z1873 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z6931 u64 64),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z508,Z4469,Z508,Z508⟩,⟨Z1342,Z5230,Z1342,Z1342⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨(R u60 Z3072 60),(R Z7095 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4784 u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1431 60),(R (R (R Z5381 u63 63) u100 100) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6418,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3462,Z7363,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R (R Z7417 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),(R Z4813 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),Z6574,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z166,Z3763,Z7582,Z166⟩,⟨Z995,Z4974,Z995,Z995⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5619 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6800,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z363,(R (R Z4188 u63 63) u127 127),(R Z7842 u64 64),Z363⟩,⟨Z1167,Z5133,Z1167,Z1167⟩,⟨Z2030,Z5939,Z2030,Z2030⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6970 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z546,(R Z4624 u103 103),Z546,Z546⟩,⟨Z1374,(R Z5280 u102 102),Z1374,Z1374⟩,⟨Z2240,Z6242,Z2240,Z2240⟩,⟨Z3320,(R Z7151 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R (R Z7436 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4838 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5473 u102 102) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2473,Z6654,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R (R Z7659 u64 64) u88 88),(R u65 Z226 65)⟩,⟨Z1017,(R (R Z5021 u102 102) u103 103),Z1017,Z1017⟩,⟨Z1811,(R Z5682 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6848,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,(R (R Z4312 u63 63) u127 127),Z455,Z455⟩,⟨Z1212,(R Z5165 u103 103),Z1212,Z1212⟩,⟨(R u45 Z2090 45),Z6034,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2982,(R Z7026 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z565,(R (R Z4741 u72 72) u100 100),Z565,Z565⟩,⟨Z1400,(R (R Z5326 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u60 Z2259 60),(R (R Z6307 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3373,(R (R Z7195 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7462 u16 16) u80 80),Z88⟩,⟨Z924,(R (R Z4871 u72 72) u102 102),Z924,Z924⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5526,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2506 113),(R Z6730 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,(R Z4004 u72 72),Z7716,Z290⟩,⟨Z1042,Z5066,Z1042,Z1042⟩,⟨(R u34 Z1829 34),Z5733,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2734,(R (R Z6886 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z491,Z4374,Z491,Z491⟩,⟨Z1304,(R (R Z5207 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2165,Z6094,Z2165,Z2165⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7073 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z594,(R (R (R Z4767 u63 63) u72 72) u127 127),Z594,Z594⟩,⟨Z1419,(R Z5355 u103 103),Z1419,Z1419⟩,⟨(R u45 Z2302 45),Z6358,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3427,(R (R Z7298 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R (R Z7484 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z968,(R Z4928 u102 102),Z968,Z968⟩,⟨(R u93 Z1593 93),(R Z5561 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6768,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z320,Z4104,(R Z7786 u64 64),Z320⟩,⟨Z1116,Z5095,Z1116,Z1116⟩,⟨(R u34 Z1931 34),(R Z5797 u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2810 u56 56),(R (R Z6935 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z512,(R (R Z4509 u63 63) u127 127),Z512,Z512⟩,⟨Z1348,(R Z5239 u103 103),Z1348,Z1348⟩,⟨Z2207,Z6162,Z2207,Z2207⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7107 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4788 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R Z5392 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2333 45),Z6434,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3488,Z7372,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R Z745 u16 16),(R (R Z4817 u72 72) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5446 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z6590,Z2435,Z2435⟩⟩,⟨⟨(R Z188 u72 72),Z3794,Z7616,(R Z188 u72 72)⟩,⟨Z999,(R Z4981 u100 100),Z999,Z999⟩,⟨(R u34 Z1729 34),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u49 Z2588 49),(R Z6817 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z372,Z4202,Z372,Z372⟩,⟨(R Z1195 u88 88),Z5142,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2035,(R (R Z5970 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R Z6975 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z551,(R (R (R Z4648 u63 63) u103 103) u127 127),Z551,Z551⟩,⟨Z1383,Z5292,Z1383,Z1383⟩,⟨(R u60 Z2245 60),Z6262,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3328,Z7156,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7440 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4844 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2483 u80 80),Z6674,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R Z7668 u88 88),(R u65 Z239 65)⟩,⟨Z1024,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1024,Z1024⟩,⟨(R Z1815 u100 100),(R (R Z5701 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u60 Z2648 60),Z6856,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z466,Z4326,Z466,Z466⟩,⟨(R Z1223 u56 56),Z5173,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z2116 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),(R Z7041 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z573,(R (R (R Z4750 u63 63) u72 72) u127 127),Z573,Z573⟩,⟨Z1407,(R Z5332 u103 103),Z1407,Z1407⟩,⟨Z2269,(R (R Z6322 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3384,(R (R Z7200 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R (R Z7466 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z930,(R (R (R Z4893 u63 63) u72 72) u127 127),Z930,Z930⟩,⟨Z1553,(R Z5533 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6736 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4016 u72 72) u102 102),Z7769,(R (R Z297 u72 72) u102 102)⟩,⟨(R u93 Z1077 93),Z5073,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u34 Z1833 34),(R (R Z5746 u63 63) u127 127),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R Z2757 u56 56),Z6894,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z498,(R Z4390 u103 103),Z498,Z498⟩,⟨Z1327,Z5215,Z1327,Z1327⟩,⟨Z2178,(R (R Z6110 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u60 Z3055 60),(R (R Z7077 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z601,(R Z4771 u72 72),Z601,Z601⟩,⟨(R u60 Z1423 60),(R Z5365 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),Z6382,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3434,(R (R Z7305 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7489 u88 88),(R u65 Z130 65)⟩,⟨Z980,Z4939,Z980,Z980⟩,⟨(R Z1628 u64 64),(R (R Z5576 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z343,Z4130,(R Z7802 u64 64),Z343⟩,⟨Z1127,(R Z5106 u102 102),Z1127,Z1127⟩,⟨Z1948,(R Z5818 u103 103),Z1948,Z1948⟩,⟨(R u120 Z2867 120),(R (R Z6940 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z524,Z4529,Z524,Z524⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨Z2218,Z6178,Z2218,Z2218⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7112 u88 88),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4794 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1445,(R (R Z5407 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2356 109),(R Z6450 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R (R Z7398 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z28 65)⟩,⟨Z750,(R (R (R Z4825 u63 63) u72 72) u127 127),Z750,Z750⟩,⟨(R u29 Z1483 29),(R Z5456 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6606,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3813,(R Z7634 u88 88),(R (R Z192 u72 72) u100 100)⟩,⟨Z1003,Z4997,Z1003,Z1003⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z5646 u63 63) u127 127),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2602 113),(R Z6823 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4252 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1199 u88 88),(R (R Z5149 u100 100) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,Z5994,Z2043,Z2043⟩,⟨(R u113 Z2934 113),Z7002,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z557,(R (R Z4708 u63 63) u127 127),Z557,Z557⟩,⟨Z1389,Z5313,Z1389,Z1389⟩,⟨Z2249,Z6282,Z2249,Z2249⟩,⟨Z3339,(R (R Z7173 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3619,(R (R Z7453 u16 16) u80 80),(R u34 (R u1 Z45 1) 34)⟩,⟨Z905,(R Z4852 u72 72),Z905,Z905⟩,⟨(R u29 Z1506 29),Z5488,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2487 u80 80),(R Z6706 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z261,Z3868,(R (R Z7684 u64 64) u88 88),Z261⟩,⟨Z1031,Z5037,Z1031,Z1031⟩,⟨(R u34 Z1821 34),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6863,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z476,(R Z4336 u102 102),Z476,Z476⟩,⟨Z1254,Z5193,Z1254,Z1254⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨(R u60 Z3007 60),Z7059,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z580,(R Z4754 u72 72),Z580,Z580⟩,⟨Z1411,(R (R Z5339 u63 63) u127 127),Z1411,Z1411⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6334 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3395,Z7240,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,(R (R Z7470 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z934,(R Z4911 u100 100),Z934,Z934⟩,⟨(R u29 Z1564 29),Z5537,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6742,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z303,Z4058,Z7776,Z303⟩,⟨Z1091,(R Z5079 u102 102),Z1091,Z1091⟩,⟨Z1837,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1837,Z1837⟩,⟨(R u120 Z2764 120),(R Z6905 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z503,Z4422,Z503,Z503⟩,⟨Z1331,Z5224,Z1331,Z1331⟩,⟨(R Z2187 u98 98),Z6126,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z3062 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z611,(R (R Z4775 u72 72) u102 102),Z611,Z611⟩,⟨Z1427,(R (R Z5373 u100 100) u102 102),Z1427,Z1427⟩,⟨(R u109 Z2321 109),(R Z6398 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,(R Z7341 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3739,(R Z7505 u88 88),Z158⟩,⟨Z986,Z4947,Z986,Z986⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5597 u63 63) u127 127),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4146,(R Z7817 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1144 u88 88),(R Z5117 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1989,(R (R Z5842 u63 63) u127 127),Z1989,Z1989⟩,⟨(R u120 Z2872 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z533,(R (R Z4552 u63 63) u127 127),Z533,Z533⟩,⟨Z1357,Z5263,Z1357,Z1357⟩,⟨Z2223,Z6198,Z2223,Z2223⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7121,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4801 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1453,Z5425,Z1453,Z1453⟩,⟨(R u109 Z2362 109),(R Z6474 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,(R (R Z7405 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z8 1)⟩,⟨Z714,(R Z4806 u72 72),Z714,Z714⟩,⟨(R Z1463 u124 124),(R Z5434 u102 102),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2393 45),Z6510,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z163,Z3760,(R Z7567 u88 88),Z163⟩,⟨Z992,Z4960,Z992,Z992⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5612 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z4164,(R Z7829 u64 64),Z357⟩,⟨Z1154,(R Z5129 u102 102),Z1154,Z1154⟩,⟨Z1999,(R Z5907 u88 88),Z1999,Z1999⟩,⟨(R u120 Z2883 120),Z6962,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z543,(R (R (R Z4588 u63 63) u100 100) u127 127),Z543,Z543⟩,⟨Z1368,(R (R Z5277 u102 102) u103 103),Z1368,Z1368⟩,⟨Z2237,(R (R Z6234 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3317,Z7143,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),(R Z4831 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5464 u100 100) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,(R Z6626 u64 64),Z2467,Z2467⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R (R Z7642 u64 64) u88 88),(R u1 Z201 1)⟩,⟨Z1008,(R Z5014 u100 100),Z1008,Z1008⟩,⟨(R Z1787 u33 33),(R Z5674 u102 102),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2613 113),Z6833,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1206,(R Z5159 u102 102),Z1206,Z1206⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),Z6018,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R u60 Z2962 60),Z7017,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z562,(R Z4738 u72 72),Z562,Z562⟩,⟨Z1394,(R Z5319 u103 103),Z1394,Z1394⟩,⟨(R u60 Z2254 60),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3357,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7459 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z921,(R (R Z4861 u72 72) u100 100),Z921,Z921⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5516,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u49 Z2495 49),Z6722,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z270,(R Z3992 u72 72),Z7706,Z270⟩,⟨Z1039,Z5058,Z1039,Z1039⟩,⟨Z1826,(R Z5725 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2719 113),(R Z6873 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z486,(R (R Z4366 u63 63) u127 127),Z486,Z486⟩,⟨(R u93 Z1287 93),(R Z5200 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u34 Z2154 34),Z6082,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3045,(R (R Z7069 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4760 u72 72) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,(R (R Z5351 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,(R (R Z7294 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z960,Z4916,Z960,Z960⟩,⟨(R u93 Z1582 93),(R Z5554 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z6753,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z315,(R Z4084 u100 100),Z7782,Z315⟩,⟨Z1108,Z5090,Z1108,Z1108⟩,⟨(R u45 Z1886 45),(R (R Z5791 u102 102) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u126 Z2778 126),(R (R Z6932 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z509,Z4470,Z509,Z509⟩,⟨Z1343,(R (R Z5234 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2199,Z6150,Z2199,Z2199⟩,⟨(R (R u60 Z3075 60) u64 64),Z7100,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4785 u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1432 60),(R Z5383 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨Z3463,Z7364,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R (R Z7419 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),(R Z4814 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),Z6578,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z167,Z3764,Z7607,Z167⟩,⟨Z996,(R (R Z4978 u63 63) u127 127),Z996,Z996⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5620 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6807,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z365,Z4194,(R Z7852 u64 64),Z365⟩,⟨Z1169,(R (R Z5137 u63 63) u127 127),Z1169,Z1169⟩,⟨Z2031,Z5954,Z2031,Z2031⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6971 u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z547,(R Z4628 u103 103),Z547,Z547⟩,⟨Z1376,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1376,Z1376⟩,⟨Z2241,(R Z6246 u88 88),Z2241,Z2241⟩,⟨Z3321,Z7152,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R (R Z7437 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4839 u72 72) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1494 93),(R Z5474 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2475,Z6658,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z227 65),Z3852,(R Z7665 u88 88),(R u65 Z227 65)⟩,⟨Z1018,(R Z5022 u102 102),Z1018,Z1018⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5686 u63 63) u103 103) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),Z6849,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨Z1213,(R Z5167 u103 103),Z1213,Z1213⟩,⟨(R Z2107 u33 33),Z6038,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u126 Z2989 126),(R Z7030 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z567,(R (R Z4742 u72 72) u102 102),Z567,Z567⟩,⟨Z1401,Z5329,Z1401,Z1401⟩,⟨Z2260,(R (R Z6314 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3375,(R (R Z7196 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R (R Z7463 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z926,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),Z926,Z926⟩,⟨(R u93 Z1534 93),Z5527,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4010 u72 72) u100 100),(R Z7722 u64 64),(R Z294 u72 72)⟩,⟨(R u29 Z1044 29),Z5067,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 Z1830 34),(R (R Z5737 u63 63) u127 127),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2744,Z6887,Z2744,Z2744⟩⟩,⟨⟨Z492,Z4378,Z492,Z492⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨Z2166,(R Z6098 u64 64),Z2166,Z2166⟩,⟨(R Z3049 u124 124),(R (R Z7074 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z595,(R Z4768 u72 72),Z595,Z595⟩,⟨(R u60 Z1420 60),Z5358,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2304 45),Z6366,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3428,(R (R Z7299 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z969,(R Z4929 u103 103),Z969,Z969⟩,⟨(R Z1604 u127 127),(R (R (R Z5565 u63 63) u103 103) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6772,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z321,(R (R Z4118 u63 63) u127 127),(R Z7790 u64 64),Z321⟩,⟨Z1117,Z5096,Z1117,Z1117⟩,⟨(R u34 Z1936 34),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u120 Z2817 120),(R (R Z6937 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z518,(R (R Z4510 u63 63) u127 127),Z518,Z518⟩,⟨Z1349,Z5242,Z1349,Z1349⟩,⟨Z2209,(R Z6167 u64 64),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7109 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4789 u72 72) u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1441,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1441,Z1441⟩,⟨(R u45 Z2334 45),Z6438,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3489,(R Z7376 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),(R (R Z4818 u72 72) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),Z5449,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2446,Z6594,Z2446,Z2446⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3799,(R Z7617 u64 64),(R (R Z189 u72 72) u100 100)⟩,⟨Z1000,Z4986,Z1000,Z1000⟩,⟨(R u34 Z1730 34),Z5633,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u49 Z2589 49),(R Z6818 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4216 u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1196 u88 88),Z5143,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2037,Z5974,Z2037,Z2037⟩,⟨(R u113 Z2927 113),(R Z6976 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z554,Z4652,Z554,Z554⟩,⟨Z1384,(R (R Z5297 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2246,Z6266,Z2246,Z2246⟩,⟨Z3333,Z7161,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3616,(R (R Z7441 u16 16) u80 80),(R u34 (R u1 Z42 1) 34)⟩,⟨Z883,(R (R (R Z4848 u63 63) u72 72) u127 127),Z883,Z883⟩,⟨(R u29 Z1502 29),(R Z5481 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2484 u80 80),Z6690,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z244,Z3861,(R Z7671 u88 88),Z244⟩,⟨Z1025,(R Z5030 u103 103),Z1025,Z1025⟩,⟨(R Z1817 u103 103),(R (R Z5709 u100 100) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u56 56),Z6857,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z471,(R Z4329 u100 100),Z471,Z471⟩,⟨(R Z1224 u56 56),(R (R Z5177 u63 63) u127 127),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R Z7052 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z574,(R Z4751 u72 72),Z574,Z574⟩,⟨Z1408,Z5333,Z1408,Z1408⟩,⟨Z2272,(R (R Z6323 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3385,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z931,(R (R (R Z4897 u63 63) u72 72) u127 127),Z931,Z931⟩,⟨(R u29 Z1554 29),(R Z5534 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z6737,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4045 u63 63) u72 72) u127 127),Z7770,(R Z298 u102 102)⟩,⟨(R u93 Z1082 93),Z5076,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u34 Z1834 34),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R (R Z2758 u56 56) u62 62),Z6896,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z499,Z4402,Z499,Z499⟩,⟨Z1328,Z5216,Z1328,Z1328⟩,⟨(R Z2184 u98 98),Z6114,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u60 Z3056 60),(R (R Z7078 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z605,(R Z4772 u72 72),Z605,Z605⟩,⟨Z1424,Z5366,Z1424,Z1424⟩,⟨(R u109 Z2317 109),Z6386,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7490,Z139⟩,⟨Z983,Z4940,Z983,Z983⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5580 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R (R Z6782 u16 16) u80 80),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4132,Z7803,(R Z347 u72 72)⟩,⟨Z1140,Z5109,Z1140,Z1140⟩,⟨Z1983,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1983,Z1983⟩,⟨(R u120 Z2868 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z525,Z4534,Z525,Z525⟩,⟨Z1354,(R (R Z5257 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2219,Z6182,Z2219,Z2219⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7113 u88 88),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4798 u63 63) u72 72) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1447,(R (R Z5411 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6458 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3496,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z29 65)⟩,⟨Z767,(R Z4826 u72 72),Z767,Z767⟩,⟨(R u93 Z1484 93),Z5457,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6610,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3816,(R Z7635 u88 88),(R (R Z193 u72 72) u100 100)⟩,⟨Z1004,(R (R Z5001 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5656,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2603 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4254,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1200,(R Z5150 u100 100),Z1200,Z1200⟩,⟨Z2045,Z5998,Z2045,Z2045⟩,⟨(R u113 Z2939 113),Z7003,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,(R Z4733 u72 72),Z558,Z558⟩,⟨Z1390,Z5314,Z1390,Z1390⟩,⟨(R u60 Z2250 60),Z6286,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3351,Z7177,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R (R Z7454 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z906,(R Z4854 u72 72),Z906,Z906⟩,⟨(R u29 Z1508 29),Z5489,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),(R Z6710 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z262,Z3875,Z7697,Z262⟩,⟨Z1035,(R (R Z5041 u63 63) u127 127),Z1035,Z1035⟩,⟨(R u34 Z1822 34),(R (R Z5717 u102 102) u103 103),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2682 49),Z6864,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z477,(R Z4338 u103 103),Z477,Z477⟩,⟨(R u29 Z1255 29),Z5194,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u34 Z2144 34),Z6066,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u60 Z3008 60),Z7061,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z581,(R Z4755 u72 72),Z581,Z581⟩,⟨Z1412,Z5341,Z1412,Z1412⟩,⟨(R Z2291 u124 124),(R (R Z6338 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3397,Z7241,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,(R (R Z7472 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z936,(R Z4912 u102 102),Z936,Z936⟩,⟨(R u29 Z1565 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6744,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z308,Z4062,Z7777,Z308⟩,⟨Z1095,Z5081,Z1095,Z1095⟩,⟨Z1838,(R Z5768 u100 100),Z1838,Z1838⟩,⟨(R u126 Z2769 126),Z6908,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z504,Z4426,Z504,Z504⟩,⟨Z1333,(R Z5226 u102 102),Z1333,Z1333⟩,⟨(R Z2188 u98 98),Z6134,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u60 Z3066 60),Z7082,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4777 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1428 60),(R (R Z5374 u100 100) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2322 109),(R Z6402 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7344,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3741,(R (R Z7511 u64 64) u88 88),Z159⟩,⟨Z988,(R (R Z4951 u63 63) u127 127),Z988,Z988⟩,⟨Z1639,Z5603,Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4152 u100 100),Z7818,(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1145 u88 88),(R Z5119 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1990,(R (R Z5846 u63 63) u127 127),Z1990,Z1990⟩,⟨(R u120 Z2874 120),(R Z6947 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z536,(R (R Z4553 u100 100) u102 102),Z536,Z536⟩,⟨Z1358,(R (R Z5267 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7122,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4802 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1456,Z5426,Z1456,Z1456⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6478 u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3503,(R (R Z7406 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3527,(R (R Z7412 u16 16) u80 80),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z718 u80 80),(R Z4808 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1464 u124 124),(R Z5435 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2395 45),Z6518,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z164,Z3761,(R Z7576 u88 88),Z164⟩,⟨Z993,Z4961,Z993,Z993⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5616 u63 63) u100 100) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,Z6793,Z2575,Z2575⟩⟩,⟨⟨Z359,Z4170,(R Z7836 u64 64),Z359⟩,⟨Z1155,(R Z5130 u103 103),Z1155,Z1155⟩,⟨Z2001,Z5919,Z2001,Z2001⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6964,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z544,(R Z4596 u102 102),Z544,Z544⟩,⟨Z1369,(R Z5278 u102 102),Z1369,Z1369⟩,⟨Z2238,(R (R Z6235 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3318,(R Z7144 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z35⟩,⟨Z776,(R Z4833 u72 72),Z776,Z776⟩,⟨(R u93 Z1490 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2469,Z6630,Z2469,Z2469⟩⟩,⟨⟨Z218,Z3824,(R Z7653 u88 88),Z218⟩,⟨Z1009,(R Z5015 u100 100),Z1009,Z1009⟩,⟨(R Z1788 u33 33),(R Z5675 u102 102),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2614 113),Z6837,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4309 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1207,(R Z5160 u102 102),Z1207,Z1207⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R u126 Z2978 126),Z7018,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z563,(R Z4739 u72 72),Z563,Z563⟩,⟨Z1395,Z5321,Z1395,Z1395⟩,⟨Z2255,(R (R Z6305 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3359,(R (R Z7191 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z922,(R (R Z4863 u72 72) u100 100),Z922,Z922⟩,⟨(R u93 Z1531 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),Z6724,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z273,(R Z3994 u72 72),(R Z7711 u64 64),Z273⟩,⟨(R Z1040 u88 88),Z5062,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1827,(R Z5727 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2726 113),(R Z6877 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,(R (R Z4368 u63 63) u127 127),Z488,Z488⟩,⟨(R u93 Z1292 93),Z5201,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u34 Z2156 34),Z6086,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4761 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1417 60),Z5352,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),Z6350,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3422,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R (R Z7481 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z962,(R (R Z4920 u63 63) u127 127),Z962,Z962⟩,⟨(R u93 Z1590 93),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6757,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z316,(R Z4088 u102 102),Z7784,Z316⟩,⟨Z1111,(R Z5092 u100 100),Z1111,Z1111⟩,⟨(R u109 Z1917 109),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R (R Z6933 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z510,(R Z4476 u100 100),Z510,Z510⟩,⟨Z1344,(R Z5237 u100 100),Z1344,Z1344⟩,⟨Z2203,Z6154,Z2203,Z2203⟩,⟨(R (R u60 Z3077 60) u64 64),Z7101,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z618,(R Z4786 u72 72),Z618,Z618⟩,⟨(R u60 Z1433 60),(R Z5385 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2330 45),Z6426,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,(R Z7369 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R (R Z7420 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z722,(R Z4815 u72 72),Z722,Z722⟩,⟨(R u29 Z1471 29),Z5443,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),Z6582,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z175,Z3765,(R Z7611 u64 64),Z175⟩,⟨Z997,Z4979,Z997,Z997⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6811,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z366,Z4196,Z366,Z366⟩,⟨Z1186,(R Z5140 u103 103),Z1186,Z1186⟩,⟨Z2032,Z5958,Z2032,Z2032⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6973 u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z548,(R Z4630 u103 103),Z548,Z548⟩,⟨Z1377,(R Z5287 u103 103),Z1377,Z1377⟩,⟨Z2242,Z6250,Z2242,Z2242⟩,⟨Z3323,Z7153,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3613,(R (R Z7438 u16 16) u80 80),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4840 u72 72) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5475 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2478,Z6666,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R (R Z7666 u64 64) u88 88),(R u65 Z232 65)⟩,⟨Z1019,(R Z5023 u102 102),Z1019,Z1019⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5692 u63 63) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2626,Z6850,Z2626,Z2626⟩⟩,⟨⟨Z462,Z4316,Z462,Z462⟩,⟨Z1215,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1215,Z1215⟩,⟨(R u109 Z2110 109),(R (R Z6041 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2990 126),(R Z7036 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z568,(R (R Z4743 u72 72) u103 103),Z568,Z568⟩,⟨Z1404,(R Z5330 u100 100),Z1404,Z1404⟩,⟨(R u60 Z2261 60),(R (R Z6318 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3378,(R (R Z7197 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R (R Z7464 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z927,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z927,Z927⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5531 u63 63) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2508 113),Z6734,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4012 u72 72) u100 100),(R Z7731 u64 64),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1070 93),Z5068,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 Z1831 34),Z5738,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2753,(R Z6889 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z496,(R Z4384 u100 100),Z496,Z496⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨Z2174,Z6102,Z2174,Z2174⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7075 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z599,(R Z4769 u72 72),Z599,Z599⟩,⟨Z1421,(R (R Z5362 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z6374,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3432,(R (R Z7300 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7486 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z970,Z4932,Z970,Z970⟩,⟨Z1606,Z5567,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z323,(R (R Z4120 u63 63) u127 127),(R Z7796 u64 64),Z323⟩,⟨Z1119,Z5097,Z1119,Z1119⟩,⟨(R u34 Z1937 34),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u120 Z2820 120),(R (R Z6938 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z519,(R (R Z4512 u63 63) u127 127),Z519,Z519⟩,⟨Z1350,(R (R Z5246 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2212,Z6170,Z2212,Z2212⟩,⟨(R u126 Z3195 126),(R Z7110 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4790 u72 72) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z5398,Z1442,Z1442⟩,⟨(R u45 Z2336 45),Z6442,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,Z7377,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R Z4819 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2456 u64 64),(R Z6598 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3800,(R Z7622 u64 64),(R (R Z190 u72 72) u100 100)⟩,⟨Z1001,(R (R Z4990 u63 63) u127 127),Z1001,Z1001⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5637 u63 63) u127 127),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2590 49),(R Z6820 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4222 u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1197 u88 88),(R (R Z5147 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2039,Z5978,Z2039,Z2039⟩,⟨(R u113 Z2928 113),(R Z6978 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z555,(R (R Z4672 u63 63) u127 127),Z555,Z555⟩,⟨Z1385,(R (R Z5302 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2247,Z6270,Z2247,Z2247⟩,⟨Z3335,(R Z7162 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R (R Z7442 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z894,(R (R Z4849 u72 72) u100 100),Z894,Z894⟩,⟨(R u29 Z1503 29),(R Z5483 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2485 u80 80),Z6694,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z247,Z3864,(R (R Z7672 u64 64) u88 88),Z247⟩,⟨Z1029,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1029,Z1029⟩,⟨(R u34 Z1819 34),(R Z5710 u100 100),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u120 Z2661 120),Z6858,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z472,(R Z4332 u100 100),Z472,Z472⟩,⟨(R Z1225 u56 56),(R (R Z5182 u63 63) u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z2122 109),Z6050,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3002 60),(R (R Z7053 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z575,(R Z4752 u72 72),Z575,Z575⟩,⟨Z1409,Z5334,Z1409,Z1409⟩,⟨Z2275,(R (R Z6326 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3392,(R Z7227 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R (R Z7468 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z932,Z4904,Z932,Z932⟩,⟨(R u29 Z1555 29),Z5535,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z6739,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R (R Z4046 u63 63) u72 72) u127 127),Z7773,(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 Z1083 93),Z5077,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R Z5754 u100 100) u102 102),Z1835,Z1835⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6900 u64 64),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z501,(R (R Z4418 u63 63) u127 127),Z501,Z501⟩,⟨Z1329,Z5217,Z1329,Z1329⟩,⟨Z2185,Z6118,Z2185,Z2185⟩,⟨(R u60 Z3060 60),(R (R Z7079 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z606,(R Z4773 u72 72),Z606,Z606⟩,⟨Z1425,Z5368,Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z6390,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,(R Z7320 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7495,Z141⟩,⟨Z984,Z4941,Z984,Z984⟩,⟨(R (R Z1630 u16 16) u64 64),Z5587,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4134,Z7805,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1142 u88 88),Z5110,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1984,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1984,Z1984⟩,⟨(R u120 Z2869 120),(R (R Z6943 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z528,Z4536,Z528,Z528⟩,⟨Z1355,(R Z5260 u103 103),Z1355,Z1355⟩,⟨Z2220,(R Z6186 u88 88),Z2220,Z2220⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7117 u64 64) u88 88),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z671,(R Z4799 u72 72),Z671,Z671⟩,⟨Z1450,Z5420,Z1450,Z1450⟩,⟨(R u109 Z2359 109),(R Z6462 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R (R Z7400 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),(R Z4827 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),Z5458,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6614,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3817,(R Z7638 u88 88),Z194⟩,⟨Z1005,(R Z5004 u103 103),Z1005,Z1005⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6830,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4256,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1202,(R Z5152 u100 100),Z1202,Z1202⟩,⟨Z2048,Z6006,Z2048,Z2048⟩,⟨(R Z2942 u125 125),(R Z7008 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z559,(R Z4734 u72 72),Z559,Z559⟩,⟨Z1391,Z5315,Z1391,Z1391⟩,⟨Z2251,(R Z6290 u64 64),Z2251,Z2251⟩,⟨Z3352,Z7181,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R (R Z7455 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z907,(R (R (R Z4858 u63 63) u72 72) u127 127),Z907,Z907⟩,⟨(R u93 Z1527 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z6713,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z263,Z3881,Z7698,Z263⟩,⟨(R Z1036 u88 88),(R (R Z5046 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1823,(R Z5718 u102 102),Z1823,Z1823⟩,⟨(R u113 Z2708 113),Z6865,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,(R Z4340 u103 103),Z478,Z478⟩,⟨Z1278,Z5196,Z1278,Z1278⟩,⟨(R u34 Z2145 34),Z6070,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u60 Z3009 60),Z7066,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z585,(R Z4756 u72 72),Z585,Z585⟩,⟨Z1413,(R Z5342 u100 100),Z1413,Z1413⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z6341 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3399,Z7267,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z941,(R Z4913 u103 103),Z941,Z941⟩,⟨(R u29 Z1567 29),(R (R Z5543 u100 100) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R Z6747 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z309,Z4070,Z7778,Z309⟩,⟨Z1096,Z5083,Z1096,Z1096⟩,⟨Z1843,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1843,Z1843⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6916 u64 64),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z506,(R (R Z4466 u63 63) u127 127),Z506,Z506⟩,⟨Z1335,(R Z5227 u103 103),Z1335,Z1335⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R Z7083 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4779 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5376 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2324 109),Z6406,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,Z7346,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z3756,Z7516,Z160⟩,⟨Z989,Z4955,Z989,Z989⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5607 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4154 u102 102),Z7821,(R Z352 u103 103)⟩,⟨Z1146,Z5122,Z1146,Z1146⟩,⟨Z1994,(R (R Z5856 u63 63) u127 127),Z1994,Z1994⟩,⟨(R u120 Z2877 120),Z6952,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z539,(R (R Z4556 u100 100) u102 102),Z539,Z539⟩,⟨Z1359,(R (R Z5268 u100 100) u102 102),Z1359,Z1359⟩,⟨Z2225,Z6206,Z2225,Z2225⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7126,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4803 u72 72) u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1460,(R (R Z5430 u63 63) u127 127),Z1460,Z1460⟩,⟨(R u45 Z2383 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,(R (R Z7408 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R (R Z7415 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1465 u124 124),Z5436,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2397 45),Z6570,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z165,Z3762,(R (R Z7577 u64 64) u88 88),Z165⟩,⟨Z994,(R (R Z4965 u63 63) u127 127),Z994,Z994⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5617 u102 102) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z6795,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,(R (R Z4186 u63 63) u127 127),(R Z7841 u64 64),Z360⟩,⟨Z1158,Z5131,Z1158,Z1158⟩,⟨Z2002,Z5935,Z2002,Z2002⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6966,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z545,(R (R (R Z4620 u63 63) u102 102) u127 127),Z545,Z545⟩,⟨Z1370,(R Z5279 u102 102),Z1370,Z1370⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z3319,Z7145,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z7435 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2472,Z6638,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R Z7654 u88 88),(R u65 Z221 65)⟩,⟨Z1015,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1015,Z1015⟩,⟨(R Z1789 u33 33),(R (R (R Z5679 u63 63) u102 102) u127 127),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2615 113),(R Z6838 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4310 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1209,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1209,Z1209⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2979 126),(R Z7021 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z564,(R Z4740 u72 72),Z564,Z564⟩,⟨Z1396,Z5322,Z1396,Z1396⟩,⟨(R u60 Z2258 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3366,(R (R Z7194 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3642,(R (R Z7461 u16 16) u80 80),(R Z87 u98 98)⟩,⟨Z923,(R (R (R (R Z4867 u63 63) u72 72) u100 100) u127 127),Z923,Z923⟩,⟨(R u93 Z1532 93),(R Z5524 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6725,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z281,(R Z3996 u72 72),Z7712,Z281⟩,⟨(R Z1041 u88 88),(R Z5064 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1828,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1828,Z1828⟩,⟨(R Z2731 u125 125),(R Z6880 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z489,Z4370,Z489,Z489⟩,⟨(R u93 Z1293 93),Z5203,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,Z6090,Z2159,Z2159⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7071 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z593,(R Z4763 u72 72),Z593,Z593⟩,⟨Z1418,(R Z5353 u100 100),Z1418,Z1418⟩,⟨(R u45 Z2300 45),(R Z6354 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3424,(R (R Z7296 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z967,Z4922,Z967,Z967⟩,⟨(R u93 Z1591 93),(R Z5560 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z318,Z4096,Z7785,Z318⟩,⟨Z1114,(R Z5093 u102 102),Z1114,Z1114⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5796 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z511,(R Z4482 u103 103),Z511,Z511⟩,⟨Z1347,(R Z5238 u102 102),Z1347,Z1347⟩,⟨Z2204,Z6158,Z2204,Z2204⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4787 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1434,(R (R (R Z5389 u63 63) u102 102) u127 127),Z1434,Z1434⟩,⟨(R u45 Z2331 45),Z6430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3467,Z7370,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R (R Z7421 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z724,(R (R Z4816 u72 72) u100 100),Z724,Z724⟩,⟨(R u29 Z1472 29),(R Z5445 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6586,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z181,Z3793,Z7613,Z181⟩,⟨Z998,Z4980,Z998,Z998⟩,⟨(R u34 Z1723 34),(R Z5627 u103 103),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 Z2587 49),Z6812,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z369,Z4198,Z369,Z369⟩,⟨Z1193,Z5141,Z1193,Z1193⟩,⟨Z2034,Z5962,Z2034,Z2034⟩,⟨(R u49 Z2907 49),(R Z6974 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z550,(R (R (R Z4646 u63 63) u103 103) u127 127),Z550,Z550⟩,⟨Z1380,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1380,Z1380⟩,⟨Z2243,Z6258,Z2243,Z2243⟩,⟨Z3327,Z7154,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7439 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4842 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5476 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2482,(R Z6670 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z233 65),Z3856,(R Z7667 u88 88),(R u65 Z233 65)⟩,⟨Z1023,(R Z5024 u102 102),Z1023,Z1023⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5697 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2628,(R Z6855 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z465,Z4318,Z465,Z465⟩,⟨Z1218,Z5172,Z1218,Z1218⟩,⟨(R u109 Z2115 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2991 126),(R (R Z7038 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z569,(R Z4744 u72 72),Z569,Z569⟩,⟨Z1406,(R Z5331 u102 102),Z1406,Z1406⟩,⟨(R u60 Z2262 60),(R (R Z6321 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3382,(R (R Z7199 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R (R Z7465 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z929,(R (R (R Z4888 u63 63) u72 72) u127 127),Z929,Z929⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5532 u100 100),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2509 113),Z6735,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4013 u72 72) u102 102),(R Z7732 u64 64),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1076 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 Z1832 34),(R (R Z5742 u63 63) u127 127),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6892,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z497,(R Z4388 u102 102),Z497,Z497⟩,⟨Z1322,(R Z5213 u102 102),Z1322,Z1322⟩,⟨Z2175,Z6106,Z2175,Z2175⟩,⟨(R u60 Z3054 60),(R (R Z7076 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z600,(R Z4770 u72 72),Z600,Z600⟩,⟨(R u60 Z1422 60),(R Z5364 u102 102),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2313 109),Z6378,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3433,(R (R Z7301 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z979,(R (R Z4936 u63 63) u127 127),Z979,Z979⟩,⟨(R Z1627 u16 16),(R (R Z5571 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R (R Z6780 u16 16) u80 80),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z340,Z4128,Z7797,Z340⟩,⟨Z1121,(R (R Z5101 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u34 Z1943 34),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6939 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z522,(R Z4522 u103 103),Z522,Z522⟩,⟨Z1352,Z5247,Z1352,Z1352⟩,⟨Z2217,(R (R Z6174 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u126 Z3202 126),(R Z7111 u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4791 u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1444,(R (R Z5402 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u45 Z2338 45),(R Z6446 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3493,Z7386,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),(R Z4821 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5455 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2457 u16 16),Z6602,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z191 u100 100),Z3811,(R Z7629 u64 64),(R Z191 u100 100)⟩,⟨Z1002,Z4991,Z1002,Z1002⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5642 u63 63) u127 127),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2591 49),(R Z6822 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4250 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1198 u88 88),(R (R Z5148 u100 100) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,(R Z5982 u88 88),Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,(R (R Z4692 u63 63) u127 127),Z556,Z556⟩,⟨Z1388,(R (R Z5306 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u60 Z2248 60),Z6278,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3337,(R Z7169 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3618,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u34 (R u1 Z44 1) 34)⟩,⟨Z904,(R (R Z4851 u72 72) u103 103),Z904,Z904⟩,⟨(R u29 Z1505 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2486 u80 80),(R Z6698 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z255,Z3866,(R (R Z7677 u64 64) u88 88),Z255⟩,⟨Z1030,Z5036,Z1030,Z1030⟩,⟨(R u34 Z1820 34),(R Z5712 u100 100),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u120 Z2667 120),(R Z6862 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z475,(R Z4334 u102 102),Z475,Z475⟩,⟨(R Z1226 u56 56),(R (R Z5186 u63 63) u127 127),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2133,(R Z6054 u88 88),Z2133,Z2133⟩,⟨(R u60 Z3003 60),(R Z7056 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z579,(R Z4753 u72 72),Z579,Z579⟩,⟨Z1410,Z5335,Z1410,Z1410⟩,⟨Z2281,(R (R Z6330 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3393,Z7239,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R (R Z7469 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z933,Z4906,Z933,Z933⟩,⟨(R u29 Z1556 29),Z5536,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z6741,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z7775 u64 64),Z300⟩,⟨(R u93 Z1088 93),(R Z5078 u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z6902 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z502,(R (R Z4420 u63 63) u127 127),Z502,Z502⟩,⟨Z1330,(R (R Z5221 u63 63) u127 127),Z1330,Z1330⟩,⟨(R Z2186 u98 98),(R Z6122 u88 88),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u60 Z3061 60),(R (R Z7080 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z607,(R (R Z4774 u72 72) u100 100),Z607,Z607⟩,⟨(R u60 Z1426 60),(R (R Z5372 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),Z6394,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,(R Z7332 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z146,Z3738,(R Z7501 u88 88),Z146⟩,⟨Z985,(R Z4942 u100 100),Z985,Z985⟩,⟨(R (R Z1631 u16 16) u64 64),Z5593,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R (R Z6785 u16 16) u80 80),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4136,(R Z7807 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1143 u88 88),(R (R Z5114 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1987,Z1987⟩,⟨(R u120 Z2871 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z531,(R (R Z4549 u63 63) u127 127),Z531,Z531⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨Z2222,Z6190,Z2222,Z2222⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7120,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z688,(R Z4800 u72 72),Z688,Z688⟩,⟨Z1451,(R Z5422 u102 102),Z1451,Z1451⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6470 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3500,(R (R Z7403 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),(R (R Z4828 u72 72) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),Z5459,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6618,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R Z7640 u88 88),(R u1 Z195 1)⟩,⟨Z1006,Z5007,Z1006,Z1006⟩,⟨Z1770,(R (R Z5662 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u113 Z2605 113),Z6831,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,Z4270,Z429,Z429⟩,⟨Z1203,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1203,Z1203⟩,⟨(R Z2051 u56 56),Z6010,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2946,(R Z7015 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4736 u72 72),Z560,Z560⟩,⟨Z1392,Z5316,Z1392,Z1392⟩,⟨(R u60 Z2252 60),(R (R Z6294 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3353,(R (R Z7188 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7456 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z908,(R (R (R Z4859 u72 72) u100 100) u102 102),Z908,Z908⟩,⟨(R u93 Z1528 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z264,(R Z3988 u72 72),Z7699,Z264⟩,⟨(R Z1037 u88 88),(R (R Z5050 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1824,(R Z5720 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R Z6868 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z480,Z4350,Z480,Z480⟩,⟨(R u93 Z1281 93),Z5197,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u34 Z2150 34),Z6074,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R Z3025 u63 63),(R Z7067 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4757 u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1414,(R Z5343 u102 102),Z1414,Z1414⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6342 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3410,(R Z7271 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R (R Z7475 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z957,Z4914,Z957,Z957⟩,⟨(R u93 Z1580 93),(R Z5545 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6748,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z310,Z4074,Z7780,Z310⟩,⟨Z1106,(R (R Z5087 u63 63) u127 127),Z1106,Z1106⟩,⟨Z1871,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1871,Z1871⟩,⟨(R u120 Z2773 120),(R (R Z6917 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z507,(R (R Z4468 u63 63) u127 127),Z507,Z507⟩,⟨Z1341,Z5229,Z1341,Z1341⟩,⟨Z2197,Z6142,Z2197,Z2197⟩,⟨(R u60 Z3068 60),(R Z7094 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4783 u63 63) u72 72) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,(R Z5377 u100 100),Z1430,Z1430⟩,⟨(R u109 Z2326 109),Z6414,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,Z7351,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3758,Z7547,Z161⟩,⟨Z990,(R Z4957 u102 102),Z990,Z990⟩,⟨(R Z1654 u88 88),(R (R Z5608 u100 100) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,(R Z4156 u102 102),(R Z7822 u64 64),Z354⟩,⟨(R Z1147 u88 88),(R (R Z5126 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1995,Z5879,Z1995,Z1995⟩,⟨(R u120 Z2878 120),(R Z6958 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z541,(R Z4564 u100 100),Z541,Z541⟩,⟨Z1360,(R (R Z5269 u100 100) u103 103),Z1360,Z1360⟩,⟨Z2229,Z6210,Z2229,Z2229⟩,⟨(R u126 Z3306 126),Z7138,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4804 u72 72) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1461 u124 124),Z5432,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2384 45),Z6498,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3506,(R (R Z7409 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32650 ok32650)
