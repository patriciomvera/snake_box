import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s25148 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 12885450816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 9297915704756752678942) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 134151559610406) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906726061)) (node (node (lf 110512261111941) (lf 864790095440904244) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362444817) (lf 7895990184446622285868) (lf 4362444817) (lf 4362444817)) (node (lf 64327135043605) (lf 118760544075846) (lf 64327135043605) (lf 64327135043605)) (lf 7986667575)) (node (node (lf 79724123619464) (lf 9297870661063897497616) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669463) (lf 9298122883533751631926) (lf 135802102669463) (lf 135802102669463)) (lf 778323) (lf 3522845)) (node (node (lf 1351843) (lf 11543363628) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 1146892) (lf 516151) (lf 516151)) (lf 1990819) (lf 3408225))) (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (node (lf 7315234859) (lf 7822230222052832739358) (lf 7315234859) (lf 7315234859)) (node (lf 1663051) (lf 129755660517446) (lf 1663051) (lf 1663051)) (lf 7449960495)) (node (node (lf 5167489035) (lf 963877535526600768) (lf 5167489035) (lf 5167489035)) (node (lf 1482805) (lf 7896125292435443646508) (lf 1482805) (lf 1482805)) (lf 65426915254295) (lf 7047159865)) (node (node (lf 3556941843) (lf 6715425569931664982032) (lf 3556941843) (lf 3556941843)) (node (lf 35737953542185) (lf 1135019264605536332) (lf 35737953542185) (lf 35737953542185)) (lf 8389369933) (lf 3309875)) (node (node (lf 8412490009117514285188) (lf 105565196386356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 91268994875406) (lf 581699) (lf 581699)) (lf 16443547845) (lf 3309935))) (node (node (node (lf 11074183301) (lf 918841536971112478) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763625100) (lf 7822338308443889827870) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 8560036937906308562980) (lf 130305886822541) (lf 130305886822541)) (lf 7986896979)) (node (node (lf 918828891447050372) (lf 117660831105102) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447573) (lf 9298059828740921819182) (lf 103916265447573) (lf 103916265447573)) (lf 135804116164807) (lf 1720439936224313406)) (node (node (lf 118208171532435) (lf 9298113855443775946768) (lf 118208171532435) (lf 118208171532435)) (node (lf 1414164371881738282) (lf 107761266884616) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 778327) (lf 3522881)) (node (node (lf 8486285992611741450374) (lf 109964048269376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 1212436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257831) (lf 3441023))) (node (node (node (lf 10134610055) (lf 819749701120606252) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 810740297138339880) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718232147) (lf 9076689898154307928120) (lf 7718232147) (lf 7718232147)) (lf 139104664461493)) (node (node (lf 96217938927759) (lf 105562780467216) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 9298059832039456702516) (lf 31339772698647) (lf 31339772698647)) (lf 6510288983) (lf 3514795)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (node (lf 499757) (lf 9076680864566774104072) (lf 499757) (lf 499757)) (lf 15101305049) (lf 3342675)) (node (node (lf 7046766629) (lf 138552156323916) (lf 7046766629) (lf 7046766629)) (node (lf 963880284776317062) (lf 118757322850326) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638012073) (lf 10940039198)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468488) (lf 7895981169550786134046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906183) (lf 118759604551736) (lf 128107668906183) (lf 128107668906183)) (lf 15906676941)) (node (node (lf 900812293645844612) (lf 1008905283517022260) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369129474180087824) (lf 810742496161595436) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 134704738771141) (lf 135253218738246) (lf 134704738771141) (lf 134704738771141)) (lf 135805928259766)) (node (node (lf 9731932296) (lf 6715371526736136437776) (lf 9731932296) (lf 9731932296)) (node (lf 9076653869361651925158) (lf 954868679756595264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810635) (lf 3490079)) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 134149814779916) (lf 12953575607) (lf 12953575607)) (lf 7047258149) (lf 3195235))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1900648) (lf 13758980235) (lf 13758980235)) (lf 13503516619794991923246)) (node (node (lf 5167489029) (lf 963880277192015939) (lf 5167489029) (lf 5167489029)) (node (lf 31339638464533) (lf 8265096202707324796972) (lf 31339638464533) (lf 31339638464533)) (lf 103367511432038939215151174) (lf 2072701)) (node (node (lf 10182981059645083369476) (lf 7822230214356251344912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288719541) (lf 1135024762163740750) (lf 106115288719541) (lf 106115288719541)) (lf 15101305037) (lf 3408183)) (node (node (lf 30239724216359) (lf 116560312827956) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 6125057700878335901710) (lf 1630403) (lf 1630403)) (lf 1892455) (lf 3449251))) (node (node (node (lf 1543577607) (lf 1134996726899245086) (lf 1543577607) (lf 1543577607)) (node (lf 7449468971) (lf 1134993975838097438) (lf 7449468971) (lf 7449468971)) (node (lf 1062970472097464460) (lf 8707755005684329529380) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16309182643)) (node (node (lf 43432789811215) (lf 1135023665269669972) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996881045) (lf 963865983540903982) (lf 103915996881045) (lf 103915996881045)) (lf 135804653068439) (lf 16913268928)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 127552476479496) (lf 1564851) (lf 1564851)) (lf 778271) (lf 3342661)) (node (node (lf 2751782949) (lf 117660629778496) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 8707691946493453205524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781959) (lf 98966985793588))) (node (node (node (lf 13355901063) (lf 94568939372588) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 864783492666884136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 9002983986652628320312) (lf 16309199059) (lf 16309199059)) (lf 1135041812513980596)) (node (node (lf 711647915559436422) (lf 116557896908816) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407855654) (lf 9298167918430513791028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5973385289) (lf 3326217)) (node (node (lf 10551960982613777367054) (lf 112161460944936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 130851011411976) (lf 12953559213) (lf 12953559213)) (lf 1925349) (lf 3539285)) (node (node (lf 3825541129) (lf 16912449614) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 1343524) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 11543085091)))) (node (node (node (node (lf 1335431) (lf 639011) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 6715398556030482104350) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 108864805060676) (lf 119310502109321) (lf 119310502109321)) (lf 15906480301)) (node (node (lf 5033287691) (lf 100066497511478) (lf 5033287691) (lf 5033287691)) (node (lf 92487031301390908245950482) (lf 7896026213243641315372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117540287063797563540) (lf 130857453863016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986913369)) (node (node (lf 3422740499) (lf 7084324422609508073488) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 7896161332227578953792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 122060556353738) (lf 3326245)) (node (node (lf 88255274414894044026257412) (lf 109962840309806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 8707691942095406694412) (lf 12819292319) (lf 12819292319)) (lf 6778560549) (lf 3211625))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 7527136360068471586846) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 2015350) (lf 59928551661581) (lf 59928551661581)) (lf 16040960233)) (node (node (lf 112711552835723) (lf 1008918479804039244) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 7084369475098456277038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311441748167) (lf 14020088509751603462204)) (node (node (lf 116558232961156) (lf 9297978747454954586128) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897460) (lf 6124958618387998687240) (lf 105565532897460) (lf 105565532897460)) (lf 16980353229) (lf 3391803)) (node (node (lf 100617059377319) (lf 105565330604086) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 101164599672846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986864231) (lf 3391869))) (node (node (node (lf 2617368583) (lf 783718705078321192) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 7379472340983537303592) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 8560118003799113007142) (lf 61028197523471) (lf 61028197523471)) (lf 8389566549)) (node (node (lf 43432789794823) (lf 1135024766928781398) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857885867424759972) (lf 8264961099116549947444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076798002144061571222) (lf 3260675)) (node (node (lf 963870386419851410) (lf 112160789856286) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548349) (lf 8560027915313891016712) (lf 1548349) (lf 1548349)) (lf 123160269340830) (lf 3293515)) (node (node (lf 3825541159) (lf 116561655005256) (lf 3825541159) (lf 3825541159)) (node (lf 47834057990151) (lf 118757322850326) (lf 47834057990151) (lf 47834057990151)) (lf 1908841) (lf 774708755769425936))) (node (node (node (lf 40134926016521) (lf 810743601377476654) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154485289) (lf 9298059825442386935848) (lf 3154485289) (lf 3154485289)) (node (lf 16309182611) (lf 9076897063737167347768) (lf 16309182611) (lf 16309182611)) (lf 1135041811574325428)) (node (node (lf 783713206178758790) (lf 6198817656675055681552) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957927) (lf 7896107283534492270646) (lf 101717107957927) (lf 101717107957927)) (lf 123709622509769) (lf 3326229)) (node (node (lf 122058542669974) (lf 123156577386536) (lf 122058542669974) (lf 122058542669974)) (node (lf 16980091053) (lf 9076842994153359736840) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3473751)) (node (node (lf 101716168335525) (lf 123159664394326) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 134151425392676) (lf 57730333745223) (lf 57730333745223)) (lf 68726792478797) (lf 13087653934)))) (node (node (node (node (lf 1597579) (lf 14228414548) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 9297942726354516951070) (lf 15772016811) (lf 15772016811)) (node (lf 972888033719779464) (lf 134153572876356) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104127393965)) (node (node (lf 13624270987) (lf 918839888039215168) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 9298023798844391161900) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 9076897081329353392216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986683961)) (node (node (lf 12013723795) (lf 7084333429808762830864) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 963880277192065096) (lf 3825655861) (lf 3825655861)) (lf 794717) (lf 3178801)) (node (node (lf 99517413499013) (lf 117659421818926) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 7305586271203111387150) (lf 12953575609) (lf 12953575609)) (lf 15638241445) (lf 3309933))) (node (node (node (lf 13221568645) (lf 864780749256523806) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674276) (lf 8265006123018195828766) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 134155988795496) (lf 112713566560397) (lf 112713566560397)) (lf 15973843176)) (node (node (lf 112711552835717) (lf 116559171977294) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025331) (lf 864786791201767470) (lf 134702591025331) (lf 134702591025331)) (lf 135804653084887) (lf 210014640652382)) (node (node (lf 1237015) (lf 9298023783451228373008) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 8559964864919107715080) (lf 516157) (lf 516157)) (lf 6510338127) (lf 3375425)) (node (node (lf 100617059360903) (lf 116560447045686) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 8781623034677966864398) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3539325))) (node (node (node (lf 9597689991) (lf 963862690173468712) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 7084333443002902364200) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339913230) (lf 9076843010646034153510) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139104664576213)) (node (node (lf 87420906365067) (lf 94567664025616) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 7896071253637961613364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1777753) (lf 3350935)) (node (node (lf 156136825323532) (lf 123155906297886) (lf 156136825323532) (lf 156136825323532)) (node (lf 8389140541) (lf 8560036922513145774088) (lf 8389140541) (lf 8389140541)) (lf 193520556818524) (lf 3359055)) (node (node (lf 57728185999399) (lf 13690847308) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 8560036930209727168534) (lf 118210990497927) (lf 118210990497927)) (lf 15638257833) (lf 918841536031588368))) (node (node (node (lf 110510650499207) (lf 954858784151855150) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154452497) (lf 6641611587432091074604) (lf 3154452497) (lf 3154452497)) (node (lf 64327135158293) (lf 129755526299716) (lf 64327135158293) (lf 64327135158293)) (lf 974935)) (node (node (lf 1140973577) (lf 6715326490739862650896) (lf 1140973577) (lf 1140973577)) (node (lf 105015777091735) (lf 1008906378532208694) (lf 105015777091735) (lf 105015777091735)) (lf 123159866687688) (lf 3391773)) (node (node (lf 303139) (lf 100067101294636) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 90169349013516) (lf 4362592287) (lf 4362592287)) (lf 1990891) (lf 3440987)) (node (node (lf 128105521160359) (lf 6715371534432717832222) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166948361) (lf 118758396592166) (lf 48933166948361) (lf 48933166948361)) (lf 13429788191944845590604) (lf 12214255651))))) (node (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 6420241643651337650206) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125765) (lf 107764488110136) (lf 119310502125765) (lf 119310502125765)) (lf 139104127639757)) (node (node (lf 110512261177481) (lf 900818892459933748) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362412049) (lf 8264925065921484406828) (lf 4362412049) (lf 4362412049)) (node (lf 102762974726248130400632900) (lf 127556637229126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805995245751)) (node (node (lf 79724123619464) (lf 6346436645261274316816) (lf 79724123619464) (lf 79724123619464)) (node (lf 100617327796375) (lf 7822320312737077985344) (lf 100617327796375) (lf 100617327796375)) (lf 1558297154291384394) (lf 3359007)) (node (node (lf 1368227) (lf 116559775957036) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 118756651761676) (lf 4228243487) (lf 4228243487)) (lf 8929278100447367282850) (lf 3490145))) (node (node (node (lf 872488965) (lf 15033172003) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 8264952079822667284510) (lf 3020201997) (lf 3020201997)) (node (lf 5302231115) (lf 134153707094086) (lf 5302231115) (lf 5302231115)) (lf 7449927759)) (node (node (lf 3020038157) (lf 1008911880586788928) (lf 3020038157) (lf 3020038157)) (node (lf 31339638579221) (lf 954857684640317484) (lf 31339638579221) (lf 31339638579221)) (lf 65426781003847) (lf 1693418338862825560)) (node (node (lf 5704425491) (lf 7084360451406527102992) (lf 5704425491) (lf 5704425491)) (node (lf 4362543157) (lf 963886874261880910) (lf 4362543157) (lf 4362543157)) (lf 761933) (lf 3391797)) (node (node (lf 8412526037914533249156) (lf 109963242962996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 1163278) (lf 614467) (lf 614467)) (lf 16443547813) (lf 3482023))) (node (node (node (lf 13221666949) (lf 86866653634590) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 9298077834343338311710) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 8781397866791225835556) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577896691)) (node (node (lf 918828891648401540) (lf 138549404860494) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 918829986730311726) (lf 101716973625493) (lf 101716973625493)) (lf 118211661586583) (lf 2072801)) (node (node (lf 118209782145171) (lf 92369580261406) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 108860778528776) (lf 1564861) (lf 1564861)) (lf 6376054815) (lf 3547567)) (node (node (lf 8486322021408760414342) (lf 112163071557696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 118757188632596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577847527) (lf 3473791))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 8264952085320225423400) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151123) (lf 127555697705016) (lf 5839151123) (lf 5839151123)) (lf 139104664330421)) (node (node (lf 96217938911371) (lf 109960827043856) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508503) (lf 8265060178308352278580) (lf 65424767508503) (lf 65424767508503)) (lf 5973401673) (lf 3547567)) (node (node (lf 1288081172555022350) (lf 100066832859176) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389107757) (lf 108860778528776) (lf 8389107757) (lf 8389107757)) (lf 123709958095064) (lf 3375445)) (node (node (lf 31338833158153) (lf 14227767374) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 130851950936086) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1049465172316979368) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 13691543628) (lf 1597573) (lf 1597573)) (node (lf 1044936279962452104) (lf 8264916051025648255006) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119310502125705) (lf 127555697705016) (lf 119310502125705) (lf 119310502125705)) (lf 15906676909)) (node (node (lf 900812294115631238) (lf 1135006073083625524) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1369129474045837328) (lf 7896017206044386557996) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 119311307415701) (lf 127557845188696) (lf 119311307415701) (lf 119311307415701)) (lf 135805928128694)) (node (node (lf 1543675923) (lf 7084306408210998558736) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 963875879145553984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827027) (lf 3522847)) (node (node (lf 29140078370853) (lf 98967723868206) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 6789140486433576091660) (lf 12953575599) (lf 12953575599)) (lf 7852630117) (lf 3228003))) (node (node (node (lf 1409392645) (lf 16912449571) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 819741998834958366) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1053954476615417994) (lf 1933420) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040943791)) (node (node (lf 5167751181) (lf 1135017065582231619) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864357) (lf 9298122878036193493036) (lf 64325255864357) (lf 64325255864357)) (lf 103367511432038939215151126) (lf 1711436585663037532)) (node (node (lf 117110136283283) (lf 9297969740255699828752) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974313) (lf 9298122900026426048596) (lf 101717107974313) (lf 101717107974313)) (lf 16980386013) (lf 3424567)) (node (node (lf 88858040197222780681601030) (lf 117659824472116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 8560027918612425900046) (lf 1663171) (lf 1663171)) (lf 7449944167) (lf 3187075))) (node (node (node (lf 2617319431) (lf 1134993975838007326) (lf 2617319431) (lf 2617319431)) (node (lf 3154436111) (lf 9298113863140357341214) (lf 3154436111) (lf 3154436111)) (node (lf 8707854107422429315212) (lf 8560262117887677497380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1108019665060905138)) (node (node (lf 43433863553039) (lf 1135023662652096579) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859460757) (lf 1008901980485697582) (lf 134702859460757) (lf 134702859460757)) (lf 135804116066455) (lf 3195139)) (node (node (lf 118209782145159) (lf 100066161770526) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 6125057697579801018376) (lf 1564843) (lf 1564843)) (lf 15101321431) (lf 3162439)) (node (node (lf 31338833174565) (lf 123158187999296) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 9003074038853966594068) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 963864889196724268) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 7896071247040891846696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 9076770962947600744504) (lf 14295916691) (lf 14295916691)) (lf 1135041812513849524)) (node (node (lf 783705509597364358) (lf 117657408552976) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 864791189248278582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288969) (lf 3244303)) (node (node (lf 122606218043535) (lf 11274928168) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980123837) (lf 134149546344456) (lf 16980123837) (lf 16980123837)) (lf 1990885) (lf 3359063)) (node (node (lf 7046897705) (lf 117661971955796) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964805) (lf 118758262374436) (lf 48933166964805) (lf 48933166964805)) (lf 16040943787) (lf 11544059948)))) (node (node (node (node (lf 1597575) (lf 639043) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 7084333437505344225310) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1605700) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590605)) (node (node (lf 9597722763) (lf 963870386754863158) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 864785691690139692) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 130857722298476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913337)) (node (node (lf 5570224147) (lf 7379472327789397770256) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 8265096213702441074752) (lf 1515577) (lf 1515577)) (lf 6510321749) (lf 3162407)) (node (node (lf 99517413531813) (lf 112161863598126) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 8707754992490189996044) (lf 12819226783) (lf 12819226783)) (lf 15906709733) (lf 3228009))) (node (node (node (lf 9463472261) (lf 756694358199435294) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 864777995108745246) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052438445024641036) (lf 127557845188696) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1958125)) (node (node (lf 95117487743109) (lf 1135019267223158860) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 7527091332868290822190) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804250415315) (lf 16980484317)) (node (node (lf 116560313360530) (lf 864770298527350800) (lf 116560313360530) (lf 116560313360530)) (node (lf 101717040857256) (lf 8559928836122088685576) (lf 101717040857256) (lf 101717040857256)) (lf 1135030266232471756) (lf 3506491)) (node (node (lf 96218610196615) (lf 109963377180726) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115941660810297348) (lf 9076626824669780443150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927751) (lf 3416479))) (node (node (node (lf 4764852231) (lf 810740302842593320) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810447) (lf 7895981175048344272936) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879339946054) (lf 127554489745446) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 8389566517)) (node (node (lf 43433863536647) (lf 1135030262339436640) (lf 43433863536647) (lf 43433863536647)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076770979996205891734) (lf 3293443)) (node (node (lf 963870385950048390) (lf 10603839518) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 6789149491433807593480) (lf 4362575925) (lf 4362575925)) (lf 1843297) (lf 3391821)) (node (node (lf 2751782921) (lf 117661166649416) (lf 2751782921) (lf 2751782921)) (node (lf 98531217785703672605851654) (lf 134150485868566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7047028777) (lf 783715955024183312))) (node (node (node (lf 9740205138888510980100) (lf 819750800632234030) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362461229) (lf 963862685006020648) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 108864805060676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2023543)) (node (node (lf 1187857) (lf 6346391609265000529936) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 918834384776822838) (lf 101717107957911) (lf 101717107957911)) (lf 123709622493385) (lf 3211543)) (node (node (lf 122058542669966) (lf 138549740404776) (lf 122058542669966) (lf 122058542669966)) (node (lf 1564735) (lf 78074720927756) (lf 1564735) (lf 1564735)) (lf 1990887) (lf 3490135)) (node (node (lf 92919941079177) (lf 138552827412566) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 135250937036836) (lf 48933166964745) (lf 48933166964745)) (lf 68726792478765) (lf 12080021539)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 7084360459103108497438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 1622086) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9298226494919463764140)) (node (node (lf 909820592747806859) (lf 918841539252813888) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308953267) (lf 7527172396562072010796) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 9003074085033454960744) (lf 1761367) (lf 1761367)) (lf 7852597337)) (node (node (lf 14161207443) (lf 7379481334988652527632) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 8265105225299742343240) (lf 35737953558569) (lf 35737953558569)) (lf 6241820749) (lf 3211569)) (node (node (lf 125906229502117) (lf 123156980039726) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 7969669057857863204878) (lf 12953559225) (lf 12953559225)) (lf 16443613413) (lf 3342701))) (node (node (node (lf 10000375941) (lf 878307491057238046) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 900806792127774750) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 134156257230956) (lf 130305886871693) (lf 130305886871693)) (lf 1990771)) (node (node (lf 774698310208405636) (lf 116553870327875) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 7896071250339426730030) (lf 99517816152213) (lf 99517816152213)) (lf 135804250415303) (lf 210014640652350)) (node (node (lf 47832447049751) (lf 900799095546380304) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 90169080578056) (lf 499763) (lf 499763)) (lf 794719) (lf 3408193)) (node (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 9076770939857856561166) (lf 112713432342661) (lf 112713432342661)) (lf 16040927463) (lf 3359103))) (node (node (node (lf 10134560903) (lf 1134999476013858856) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 7895990182247599030312) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 107764488110136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104664576181)) (node (node (lf 96216999387275) (lf 95667175669776) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 8265006135112823734324) (lf 1499191) (lf 1499191)) (lf 53332287348821) (lf 3416479)) (node (node (lf 156136825651220) (lf 138549069316126) (lf 156136825651220) (lf 156136825651220)) (node (lf 4094074925) (lf 101164197019656) (lf 4094074925) (lf 4094074925)) (lf 193520556818520) (lf 3457359)) (node (node (lf 57727112241161) (lf 116561923440716) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007083520135) (lf 7305739397988488773654) (lf 127007083520135) (lf 127007083520135)) (lf 128108608430249) (lf 954842291477438480))) (node (node (node (lf 110512261111943) (lf 963877534318641198) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362461201) (lf 6715398563727063498796) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610181) (lf 130855037943876) (lf 64327403610181) (lf 64327403610181)) (lf 974903)) (node (node (lf 1140957193) (lf 7084261372214724771856) (lf 1140957193) (lf 1140957193)) (node (lf 135802505339063) (lf 1135007169977630774) (lf 135802505339063) (lf 135802505339063)) (lf 123159866671304) (lf 3440925)) (node (node (lf 319523) (lf 105564659515436) (lf 319523) (lf 319523)) (node (lf 532543) (lf 91268860657676) (lf 532543) (lf 532543)) (lf 1925315) (lf 3490139)) (node (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 127554489745446) (lf 57729259970569) (lf 57729259970569)) (lf 13429720636300764741676) (lf 12215148598))))) (node (node (node (node (node (lf 1138821) (lf 13422362659) (lf 1138821) (lf 1138821)) (node (lf 828755251310133384) (lf 7379472335485979164702) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147973) (lf 108863999754296) (lf 128106595147973) (lf 128106595147973)) (lf 130307900154029)) (node (node (lf 756683911430455428) (lf 954862087988478004) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1369129474180087848) (lf 9297942734051098345516) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 102762974726248130400632852) (lf 130855172161606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805189939383)) (node (node (lf 9731948684) (lf 6420223621556246741008) (lf 9731948684) (lf 9731948684)) (node (lf 135801968320663) (lf 918839882334961728) (lf 135801968320663) (lf 135801968320663)) (lf 1827037) (lf 3408159)) (node (node (lf 1400995) (lf 117659287601196) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 127552744914956) (lf 516143) (lf 516143)) (lf 7852597349) (lf 3514795))) (node (node (node (lf 1409359877) (lf 15033720928) (lf 1409359877) (lf 1409359877)) (node (lf 7315234853) (lf 9297969747952281223198) (lf 7315234853) (lf 7315234853)) (node (lf 99740291179273090748661770) (lf 135253218738246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449927727)) (node (node (lf 5167521805) (lf 1135012670153392192) (lf 5167521805) (lf 5167521805)) (node (lf 64325255864371) (lf 963864884029276204) (lf 64325255864371) (lf 64325255864371)) (lf 65426781003799) (lf 1693418338862694456)) (node (node (lf 3556941829) (lf 7379508356586416799760) (lf 3556941829) (lf 3556941829)) (node (lf 3825639465) (lf 1008922871206674510) (lf 3825639465) (lf 3825639465)) (lf 1024093) (lf 3424565)) (node (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 129751902421006) (lf 680003) (lf 680003)) (lf 15369543845) (lf 3252619))) (node (node (node (lf 13221798021) (lf 954849988058832926) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 954849988058923038) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 8560118002699601379364) (lf 990904631520952460) (lf 990904631520952460)) (lf 16443662515)) (node (node (lf 1171471) (lf 1008922875703066708) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 7896125293534955274286) (lf 134702591025317) (lf 134702591025317)) (lf 135804653068487) (lf 2072769)) (node (node (lf 100615985488007) (lf 94568603549726) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 1114120) (lf 1548467) (lf 1548467)) (lf 778319) (lf 3195205)) (node (node (lf 8486322024707295297670) (lf 12885540928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 134150351650836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911047) (lf 3506559))) (node (node (node (lf 13355835527) (lf 878307491996762156) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 9297969753449839362088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 129754720993336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 134705544077493)) (node (node (lf 96217938911367) (lf 112159850332176) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258007) (lf 8265096207105371308084) (lf 65424633258007) (lf 65424633258007)) (lf 53332287332425) (lf 3178761)) (node (node (lf 1288081174635470870) (lf 105564391079976) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1024061) (lf 118756383326216) (lf 1024061) (lf 1024061)) (lf 106994141370981130044981282) (lf 3391829)) (node (node (lf 57728185999397) (lf 14362001486) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 91270471270436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939) (lf 13087522846)))) (node (node (node (node (lf 1138823) (lf 13690830915) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 9297933719155262193694) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 129754720993336) (lf 128106595147913) (lf 128106595147913)) (lf 16980484301)) (node (node (lf 900812294115631236) (lf 864791194952532022) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 129756868477016) (lf 134704470204565) (lf 134704470204565)) (lf 135805122822326)) (node (node (lf 3422724115) (lf 756683907470262288) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 1008911876090347584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827019) (lf 3178789)) (node (node (lf 88255274378863047984037892) (lf 100067235512366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 7305649320498383061004) (lf 12953575583) (lf 12953575583)) (lf 7315693637) (lf 3309923))) (node (node (node (lf 2483134469) (lf 16912769148) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 7896026205547059920926) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1949806) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 95117487743115) (lf 954875284275494988) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 7084360467899201519662) (lf 64325255864341) (lf 64325255864341)) (lf 103367511405016791359471638) (lf 1711436585662906428)) (node (node (lf 117110136283269) (lf 7084369458605781860368) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719529) (lf 9298167936022699835476) (lf 106115288719529) (lf 106115288719529)) (lf 14832804045) (lf 3506487)) (node (node (lf 88859811084653856798556166) (lf 123157382692916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 7969741115451901263886) (lf 1728707) (lf 1728707)) (lf 7047274567) (lf 3219847))) (node (node (node (lf 4764803079) (lf 1135014319085289502) (lf 4764803079) (lf 4764803079)) (node (lf 7449468967) (lf 6420241649148895789096) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097415308) (lf 9003056033251550101540) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007157)) (node (node (lf 43432789794827) (lf 1135024764781297750) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322458773) (lf 1135002771931119662) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061571270) (lf 3219847)) (node (node (lf 819742003734659206) (lf 105563719991326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466539) (lf 6789140484234552836104) (lf 1466539) (lf 1466539)) (lf 15101321375) (lf 3293511)) (node (node (lf 22542605918217) (lf 138551351017536) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834058006599) (lf 108861718052886) (lf 47834058006599) (lf 47834058006599)) (lf 15503777959) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 1008900885470511148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 8265006128515753967656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 9003056044246666379320) (lf 16309215443) (lf 16309215443)) (lf 1103514964915290292)) (node (node (lf 783713206245908618) (lf 123154966773776) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104703966975552176150) (lf 7896071254737473241142) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 123709622509781) (lf 3277077)) (node (node (lf 104464276177038) (lf 116559507521576) (lf 104464276177038) (lf 104464276177038)) (node (lf 12685058221) (lf 135249057988616) (lf 12685058221) (lf 12685058221)) (lf 1876163) (lf 3408215)) (node (node (lf 7046766601) (lf 123159530176596) (lf 7046766601) (lf 7046766601)) (node (lf 57729259987013) (lf 127554355527716) (lf 57729259987013) (lf 57729259987013)) (lf 1071986469458493610) (lf 11677319203)))) (node (node (node (node (lf 1204363) (lf 1597518) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 7822203200455068467230) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 118760409858116) (lf 128107668906121) (lf 128107668906121)) (lf 139104127590573)) (node (node (lf 13624254603) (lf 963877534855512118) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 7896071249239915102252) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 9003056061838852423768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986815065)) (node (node (lf 10134659219) (lf 6641611572038928285712) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 9298113881832055013440) (lf 35737953558581) (lf 35737953558581)) (lf 6510321741) (lf 3457325)) (node (node (lf 95119098552453) (lf 11677581358) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 134149814779916) (lf 1581121) (lf 1581121)) (lf 16443580645) (lf 3342697))) (node (node (node (lf 10000343173) (lf 878296495940796446) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884109) (lf 7822284265248361283614) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124504285601153036) (lf 134154915053656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1958121)) (node (node (lf 112709673787525) (lf 1135019269370642508) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740197) (lf 819750794927980590) (lf 101716973740197) (lf 101716973740197)) (lf 119311441748119) (lf 1139544861982818492)) (node (node (lf 954862087049461892) (lf 7822284257551779889168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897448) (lf 7231799291609604079624) (lf 105565532897448) (lf 105565532897448)) (lf 1826911) (lf 3522875)) (node (node (lf 127005338443943) (lf 112162400469046) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943859833552900) (lf 7969885230639977381902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449927719) (lf 3441021))) (node (node (node (lf 2617434119) (lf 819747502097350696) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943849737030778894) (lf 8264916056523206393896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322848423038629232654) (lf 8560262118987189125158) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 7852433461)) (node (node (lf 43433863667727) (lf 86871082516496) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 864790089736650804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076798002144061472918) (lf 3318163)) (node (node (lf 963870386419851398) (lf 116558836432926) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575917) (lf 91268592222216) (lf 4362575917) (lf 4362575917)) (lf 1585320401457348696) (lf 3457357)) (node (node (lf 7046766631) (lf 123158724870216) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 135249997512726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13282128667113555558440) (lf 864780748316999696))) (node (node (node (lf 79791760605864921497911300) (lf 864786796906020910) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485265) (lf 8265096200508301541416) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 118760409858116) (lf 1744981) (lf 1744981)) (lf 974963)) (node (node (lf 9346855575561) (lf 6420178585559972954128) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 8265060179407863906358) (lf 135802102669491) (lf 135802102669491)) (lf 123159866687700) (lf 3277079)) (node (node (lf 999903581552427150) (lf 95669054717996) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592311) (lf 81373255860236) (lf 4362592311) (lf 4362592311)) (lf 1892547) (lf 3359067)) (node (node (lf 128104447402149) (lf 138553498501216) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 101166210285606) (lf 57729259986953) (lf 57729259986953)) (lf 68726792429645) (lf 12080930868)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 7379508364282998194206) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 118760544075846) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1957999)) (node (node (lf 1155085) (lf 105564055650368) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 900814488709169196) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 9076897090125446414440) (lf 65426915254343) (lf 65426915254343)) (lf 7852597305)) (node (node (lf 945853788350218387) (lf 7527055287578597376016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543159) (lf 9298122893429356281928) (lf 4362543159) (lf 4362543159)) (lf 8389369941) (lf 3244337)) (node (node (lf 6641602578041397330052) (lf 138550143057966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304824) (lf 9076473702282449567758) (lf 106115624304824) (lf 106115624304824)) (lf 15906676933) (lf 3211631))) (node (node (node (lf 11074117765) (lf 900806791725080606) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763674252) (lf 7896107270340352737310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 6789149506826970382372) (lf 130306960629957) (lf 130306960629957)) (lf 7986913395)) (node (node (lf 918813498284261508) (lf 117658683621454) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 8265006131814288850990) (lf 134702322573477) (lf 134702322573477)) (lf 119311441649815) (lf 210014640521278)) (node (node (lf 10256777044238822162438) (lf 9298077826646756917264) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516147) (lf 91268592222216) (lf 516147) (lf 516147)) (lf 6510338079) (lf 3440961)) (node (node (lf 6715398561535624495238) (lf 123157516910646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 101165002326036) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 3383707))) (node (node (node (lf 11208302727) (lf 783720904101576748) (lf 11208302727) (lf 11208302727)) (node (lf 105015105872015) (lf 8264925063722461151272) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 108863999754296) (lf 1728595) (lf 1728595)) (lf 134706483601589)) (node (node (lf 87420906365063) (lf 98965710602256) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772796951) (lf 9298023803242437673012) (lf 31339772796951) (lf 31339772796951)) (lf 5973401685) (lf 3449251)) (node (node (lf 156136825651212) (lf 94569274638376) (lf 156136825651212) (lf 156136825651212)) (node (lf 499765) (lf 8560117987306438590472) (lf 499765) (lf 499765)) (lf 193520556802136) (lf 3162451)) (node (node (lf 3825541157) (lf 117661435084876) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044231) (lf 7969822184643240591382) (lf 127008023044231) (lf 127008023044231)) (lf 15638241481) (lf 963849490866397200))) (node (node (node (lf 92918464454789) (lf 1135002774548742190) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362444841) (lf 7084333445201925619756) (lf 4362444841) (lf 4362444841)) (node (lf 48933972254741) (lf 134153572876356) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575)) (node (node (lf 79724190736521) (lf 7379409277394614468624) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 8265096208204882935862) (lf 101717107859607) (lf 101717107859607)) (lf 778333) (lf 3473693)) (node (node (lf 352291) (lf 109962706092076) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 101164465455116) (lf 4228309039) (lf 4228309039)) (lf 1925283) (lf 3318163)) (node (node (lf 101716168319113) (lf 7895963155152276619294) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 129753513033766) (lf 57730333745161) (lf 57730333745161)) (lf 16980484331) (lf 12885426211))))) (node (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468516) (lf 774706002561171486) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 110514274869385) (lf 1507384) (lf 110514274869385) (lf 110514274869385)) (lf 16980484325)) (node (node (lf 900799099506311300) (lf 963869287243235380) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1369119578441187344) (lf 7379508371979579588652) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 119311307530437) (lf 134153707094086) (lf 119311307530437) (lf 119311307530437)) (lf 135805928259798)) (node (node (lf 9731948680) (lf 6641584550441164013584) (lf 9731948680) (lf 9731948680)) (node (lf 7010591510958326464662) (lf 7896125303430559924288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810643) (lf 3473695)) (node (node (lf 1466531) (lf 123156845821996) (lf 1466531) (lf 1466531)) (node (lf 516127) (lf 129751768203276) (lf 516127) (lf 516127)) (lf 7047258181) (lf 3539297))) (node (node (node (lf 2483101701) (lf 15033172035) (lf 2483101701) (lf 2483101701)) (node (lf 7315234829) (lf 7084369466302363254814) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 1769560) (lf 15772262603) (lf 15772262603)) (lf 7449731119)) (node (node (lf 42334217707533) (lf 954873077803057219) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 1135001672419491884) (lf 64324987412517) (lf 64324987412517)) (lf 65426780905495) (lf 1693418338057388088)) (node (node (lf 5704687637) (lf 810727102998806544) (lf 5704687637) (lf 5704687637)) (node (lf 4362543145) (lf 1135023662652096590) (lf 4362543145) (lf 4362543145)) (lf 15101305045) (lf 3359031)) (node (node (lf 1368103) (lf 12080234548) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 130851414065166) (lf 1614019) (lf 1614019)) (lf 9003074085041038983332) (lf 3424633))) (node (node (node (lf 1105927) (lf 963857187447791646) (lf 1105927) (lf 1105927)) (node (lf 3154468879) (lf 1008893184392675358) (lf 3154468879) (lf 3154468879)) (node (lf 1062962225558880396) (lf 8707691955289546227748) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577880243)) (node (node (lf 25840603766799) (lf 1008922877850550356) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 954858784151945262) (lf 134702591025301) (lf 134702591025301)) (lf 122609976533143) (lf 1843393)) (node (node (lf 118208171532423) (lf 95668115193886) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 118756383326216) (lf 1548459) (lf 1548459)) (lf 6375989279) (lf 3293509)) (node (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 8707601874500905631764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911015) (lf 3539327))) (node (node (node (lf 11208417415) (lf 918828892922937388) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 8264961092519480180776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 8560262128882793775160) (lf 14430150867) (lf 14430150867)) (lf 1135041812513980628)) (node (node (lf 6420178585566483398790) (lf 9664315408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633159703) (lf 8265105214304626065460) (lf 65424633159703) (lf 65424633159703)) (lf 6510288981) (lf 3211529)) (node (node (lf 1288081174635470862) (lf 109962437656616) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559221) (lf 127552476479496) (lf 12953559221) (lf 12953559221)) (lf 1892581) (lf 3424597)) (node (node (lf 57727112224777) (lf 15033172046) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 101166076067876) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449960523) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 13691805772) (lf 1204359) (lf 1204359)) (node (lf 3154485291) (lf 6641611579735509680158) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 135252279214136) (lf 128107668906181) (lf 128107668906181)) (lf 16980484269)) (node (node (lf 1006739467) (lf 878307492667850806) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 9297969755648862617644) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 135254426697816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986913385)) (node (node (lf 5570207763) (lf 6420241635954756255760) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 1135012667535769664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728715) (lf 3195173)) (node (node (lf 88255274414891845003001860) (lf 105564793733166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 9002749775282748817420) (lf 12819292335) (lf 12819292335)) (lf 7315693605) (lf 3178857))) (node (node (node (lf 4630618117) (lf 16912449603) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 8264961087021922041886) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 1998964) (lf 59928551710733) (lf 59928551710733)) (lf 131407344877742)) (node (node (lf 112709673787531) (lf 1008918477656555596) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 7896017207143898185774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 103367511432038939215052822) (lf 1711436585126035516)) (node (node (lf 98966046916740) (lf 819734302253563920) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288703145) (lf 6051171642093026263048) (lf 106115288703145) (lf 106115288703145)) (lf 16980353237) (lf 3359035)) (node (node (lf 88859811120682653817520134) (lf 138550545711156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8560036925811680657422) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3375485))) (node (node (node (lf 1543626759) (lf 774711505823563816) (lf 1543626759) (lf 1543626759)) (node (lf 7449468943) (lf 7084324435803647606824) (lf 7449468943) (lf 7449468943)) (node (lf 61028197556239) (lf 9076843009546522525732) (lf 61028197556239) (lf 61028197556239)) (lf 8389566579)) (node (node (lf 25840603750407) (lf 1135024762163740739) (lf 25840603750407) (lf 25840603750407)) (node (lf 6936804533563976614036) (lf 7084369478396991160372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8191327264458147414166) (lf 3227907)) (node (node (lf 963857191810515078) (lf 109961766567966) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104466222563498) (lf 7969732104954111623176) (lf 104466222563498) (lf 104466222563498)) (lf 14967038111) (lf 3375433)) (node (node (lf 57727112241189) (lf 13422411848) (lf 57727112241189) (lf 57727112241189)) (node (lf 56630687948871) (lf 1228822) (lf 56630687948871) (lf 56630687948871)) (lf 9076870068535266164902) (lf 756694357259911184))) (node (node (node (lf 1122313) (lf 1135001675037114412) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 7527172394363048755240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 9076843020541638803512) (lf 14430134419) (lf 14430134419)) (lf 9298262528114529304756)) (node (node (lf 783713206245908614) (lf 138548129792016) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730989123407757334) (lf 8265006136212335362102) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 119311441764553) (lf 3293461)) (node (node (lf 122056462221454) (lf 117659019165736) (lf 122056462221454) (lf 122056462221454)) (node (lf 16980091061) (lf 8560262102494514708488) (lf 16980091061) (lf 16980091061)) (lf 1876131) (lf 3424599)) (node (node (lf 57728185999369) (lf 138552693194836) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 129753378816036) (lf 40136939708425) (lf 40136939708425)) (lf 1941613) (lf 11678277678)))) (node (node (node (node (lf 1335435) (lf 14227767331) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 8264925058224903012382) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258756) (lf 127556503011396) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 130307497500845)) (node (node (lf 11476787339) (lf 1135007172595253302) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 8265006130714777223212) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 9076843038133824847960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986815033)) (node (node (lf 12013707411) (lf 6715398548333900709904) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 954873077803106376) (lf 31339772813353) (lf 31339772813353)) (lf 8389402717) (lf 3457327)) (node (node (lf 125905692598437) (lf 116559910174766) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 9003056020057410568204) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241477) (lf 3244397))) (node (node (node (lf 11074084997) (lf 810737553727979550) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 7896071241543333707806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 135254426697816) (lf 130305886871749) (lf 130305886871749)) (lf 1941737)) (node (node (lf 112711552868493) (lf 116553870327843) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 8264961095818015064110) (lf 101716973740181) (lf 101716973740181)) (lf 122610110881991) (lf 7986864191)) (node (node (lf 116560313360516) (lf 8265006115321614434320) (lf 116560313360516) (lf 116560313360516)) (node (lf 105565532881064) (lf 7969669054559328321544) (lf 105565532881064) (lf 105565532881064)) (lf 6510338135) (lf 3350935)) (node (node (lf 100616656707719) (lf 12214452278) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747322053) (lf 9076689875064563744782) (lf 117111747322053) (lf 117111747322053)) (lf 7986798663) (lf 3506557))) (node (node (node (lf 4765048839) (lf 864783498371137576) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 6715398561528040243240) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879339945998) (lf 8781623047872106397734) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 68727329169461)) (node (node (lf 81605370723237347941498886) (lf 92368640737296) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857884217955877012) (lf 7822284277342989189172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9076798001593970114710) (lf 3326211)) (node (node (lf 156134677839884) (lf 117658348077086) (lf 156134677839884) (lf 156134677839884)) (node (lf 532541) (lf 7969741112153366380552) (lf 532541) (lf 532541)) (lf 1585320401457348696) (lf 3490125)) (node (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 8560027923010472411158) (lf 127008023060679) (lf 127008023060679)) (lf 15638257865) (lf 878307490117713936))) (node (node (node (lf 92918464454791) (lf 878307492130979886) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461225) (lf 9298167911833444024360) (lf 4362461225) (lf 4362461225)) (node (lf 46734814781461) (lf 127556503011396) (lf 46734814781461) (lf 46734814781461)) (lf 974951)) (node (node (lf 1140973581) (lf 6641539514444890226704) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 963870381587415094) (lf 105015777091751) (lf 105015777091751)) (lf 119311374647496) (lf 3375389)) (node (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 81373255860236) (lf 4362592303) (lf 4362592303)) (lf 1892515) (lf 3391835)) (node (node (lf 101716168335497) (lf 6420223629252828135454) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745221) (lf 1359910) (lf 57730333745221) (lf 57730333745221)) (lf 68726792233005) (lf 13087703092)))) (node (node (node (node (lf 7158066364012550996100) (lf 14362001475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251149) (lf 810734799580200990) (lf 3020251149) (lf 3020251149)) (node (lf 1044953874296242312) (lf 127556637229126) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7449960527)) (node (node (lf 3020005387) (lf 107215269249088) (lf 3020005387) (lf 3020005387)) (node (lf 8929043885775664726162) (lf 9298059827641410191404) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 48934106488855) (lf 7852466233)) (node (node (lf 1220629) (lf 9297942718657935556624) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 954875276826361932) (lf 3825655849) (lf 3825655849)) (lf 761941) (lf 3195187)) (node (node (lf 8412526040113757855906) (lf 100067638165556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 90169483231246) (lf 565315) (lf 565315)) (lf 15906676901) (lf 3285391))) (node (node (node (lf 13221601413) (lf 918823944785068062) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 9298059819944828796958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 7969741127546529169444) (lf 121509793800333) (lf 121509793800333)) (lf 7852679251)) (node (node (lf 918828891648401546) (lf 117653516173379) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916265447589) (lf 7896107279136445759534) (lf 103916265447589) (lf 103916265447589)) (lf 135804250415255) (lf 210014103650366)) (node (node (lf 100615985488019) (lf 1134986279256702992) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 101164197019656) (lf 417835) (lf 417835)) (lf 6376054863) (lf 3506497)) (node (node (lf 8486322024707362447522) (lf 138550679928886) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 107762072190996) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 3408255))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746023) (lf 9297942731852075089960) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 7969885253729721565240) (lf 5839167571) (lf 5839167571)) (lf 139104664461525)) (node (node (lf 96216999387271) (lf 100065222246416) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508531) (lf 7822320306140008218676) (lf 65424767508531) (lf 65424767508531)) (lf 53332287348809) (lf 3482023)) (node (node (lf 1279072875734794252) (lf 95668786282536) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107765) (lf 107761266884616) (lf 8389107765) (lf 8389107765)) (lf 15101321433) (lf 3293523)) (node (node (lf 2751766537) (lf 123158993305676) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575462789314) (lf 9076626829067826954262) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638241449) (lf 1134996725959720976))) (node (node (node (lf 110510650499205) (lf 819754099167117364) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020234769) (lf 7379481350381815316524) (lf 3020234769) (lf 3020234769)) (node (lf 64327403610133) (lf 135253084520516) (lf 64327403610133) (lf 64327403610133)) (lf 7986798679)) (node (node (lf 79724123619464) (lf 7822131135164449013776) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669479) (lf 8265105215404137693238) (lf 135802102669479) (lf 135802102669479)) (lf 761931) (lf 3490077)) (node (node (lf 417827) (lf 112161729380396) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 108861046964236) (lf 4228309023) (lf 4228309023)) (lf 1990851) (lf 3375457)) (node (node (lf 128105521160357) (lf 8264898036627138740254) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101460469257547055112) (lf 130853024677926) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 15906726093) (lf 12886237248))))))
set_option maxRecDepth 524288 in
private def p25148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b424943e38752017c1f14df98bca18a26fbc2270b1a10c42fd4df58e260a1a6f9c0350111374e2cb848b1ba51cbe3de872f06810f4e2d9845107a537c61b782ce9bdf0ea42df840d07c512660c18d1c892b12542838498878f0e9c1e34d7d869a0992389cd7d0e2537b61a382649bd7178c6f4c56b0d0d37961c48307068a0e72160c3a7007e379215bc2c1056e0d3a2fdc5e50bf5379e085813c85e70bcc1a74de588820f126f1c43f08721442260c4c10a2137460268dd08f131eb43c485649bc3060c0e14ddf8b7e10146eec5970bc5374e1d38dd29bb71be43824dd984320d3a6ebc6430d0d374e0218dd2835f05ec2dc81ae8ddf17043774dd5897e1a2a6e9c40f078d37461d085b7093a0f526e7c0030026168424483c69b9b143422145798af218ba26ac24d0359134e269850b09a934ce0358d329b97119c2684dc98b4212246ba4cc9874e33226e3c5b7094e0f526e2c05b01110c3e2e4805f07c90c361868349061d1e962ca85e28dd71e943754dc3800e000c0a6479f8006053a1efc3a907bd1bd63cf86f49b83080c20a808a85b301941f142d585b20d1416a4dbf8a760e1c6dec6bd1b7732c40b24db98a4e36de2a585629a3b01ac68e415589760f7a0a8c155001e05426dac3211b5d36ce6d98db517da078c6054db583ce07bc5f34db396922cfc0f28b3a9b63060401e819c9b5f0c9c4d04115822a04ba338c52709e6158a335c6710ad619aa38ac7a30e292c563298655162936b62d281a49b57024c05d4da98c8619a26d3c6430b4219a26d2c62f0c710bd617d82f5069d07161c883930389368e1c783069b4304540a747958e6e1e526cfc6431a111a3604980e68d171a2c2b9868c99bf337c2884d9d8306366e2e581c49b330e2c6984d97874e149c29483c89b2b1f1c39ac3410e861cd26c9c7c10e571ea43954d918472090410980bc9b1f15342b14d8d812602f26c5c4690c95362604980e899330614109801e98e332ac09746a187160e721e9c3a107a51a6e350869d0d3631aa350cc710d4232626c3c293069d319e349869118cd12d60c185c70b0503be07786e488e7046c25a84729b0b07dc2e3805d0381360e02c81049b0307f411b49299b0224ac32889289b03194c32a89408e1f121c6ba46e78e1e1eb4373471d8f4a1c726bfc5d5035a1e3e077878e9afb1eac38c47bb80ea1d2e3a587ab0dc91d8e3dd87bd0ec535ee007801501d135e610882649aef120c3da87678f521d9a6bac3a7082200e41e34d738d1e30ba6b8c31d137d1ec606282548db71ec436d87810aad1e9e3da86a50dbb1b743d346ab8a2e1aaa1d8c39f076135be3d5874a9adb35b45fd81c917d935b60f081d517c906360bc818c9ad7016c0434d6984220d3a6b3c211012e039a6b2cb8101ee2e8a6b1c1150261030e2118515086502fe05f80050185358629683b70889197e1c180d502cd196632f86590b05357e33c86b89abb0d8c2fb86ae826f1e0c3c2873e8267155c23f815a811b04cc003813681170234001808a8d9b0054007854f01d11b2e00086cd0d950f9e03483e69ab715646acc6bf1aaf32bc3bf43e78752132c2e483e69aab165c1e046ef83060bf40fc81c28dab1b543774d5385360d3a6a8c52d0891353e14983089a9b04540a94d4b88ce14426a4c211046d351e2d2804507891d1e3be87469a8b1eb438747118b7e350208bc117069d1b6636c87108de31b643784d43813203a21f0c3a907c135061d483e29a7b17142e682669a670ea469e470b832a007a371c70b0ab21b8c3c347039a661c0a69fc61d04d5331e22a87078dbe1c1a3adccc70eb534f62e683e29a77172c0e14d398306071269bc119029934d608a814c9a671ef43bf4d31842209aa697c52d092134b62e48d2b87520f9a694cd190ab1349e1d485cd07cd34960c185cd0389348e23384968eb31ef43ac46ed8f3e1bb23cbc7a50f2d348632186669a3f14a42224d1d8b9a070a68dc6f90f011b7e36f875a9a3332f43c0476b8ed61ef43d747738f0a1dca3b7c6dd0edd1e461b48cf48e8b1d143d687909a2f194c1af86ac9a2b1c943d487b49a2708441334d118422185c0cb82389a1f159c3444d0d8dc21eda685c15d0d5e02742f78cf49a13170c3444d07825a0efc24c4d058d7a340e65787ae9a031efc67fccbd19d133f61b4839c99d30d746744cfb862209be1a6826e99f306140c3834e99ef33cc1cb4cf5842208f2679cca50d7d33c6214851099df0dc430c86b499db1a443478c3299d701840744ce98a4a194c3564ce799a20e5a672c73b0df31ecc37c4ce383260db411b4a9f86b20d5454f4ce181ca05ca66fc11b02e11c8e39d87b30e4533761d583ad0a21336e15a8cd499b3056c356811f0c9a124a66bc29319ab08441b6834e99a714940ad4cd1997a1cea667c3231345333614782ea999714943564cc98b420f1a386c70d01df1eac38940ed81da003407747418dc61d02663c7a30f851c5e3d18716998b152435f4cc3822a007a660c0b9047932fe2338492997b1ecc3d84cbb80b203a265cc167196f1ce465ac7bd0e0532ce0b38cb18f8a1c263c28708995f1ef43dd4cad813a08f2655c32f19530d9c1ce4ca786da08e2652c7bb0f7a1ce237fc15d0dc31b8437f4ca38a721562650c51906ae056a64fc53d06f205922aec4270885156e2ae84fd0ab5) (q (ReplayFast.packedGroup 6 0xdec35e4ef58f723a82779c32d07393bc63bf8eef995e3bb629d82a68d4b19ec352476388be137433c84850ec61af2775c543195e3ba61c38ed49a0b150c1c386791a0a3a82773c5290ac53b9605980ad003d3b8e28684489dc316741e34edf8ce604e41864ecf8cae3b3a76ec549054d3b6e28784489db302dc0844ecf86be3b3a76bc5a107891da638087689dab19e435e4ed38f5e345a768c2370b3e068a767c2b10e4a1ed43564ecd86ca14942f786ae9d97064c16844cf88ce133a764c64d05a53b1e0d482e895e319e433d8af09d8b371c2244ec386ca1aba760c063003d2b7e328865315bd3afe02c80f09d7b184475dc0b704793ae628e8d168e0f1c1c22b4e978d020a3c74b4e8d87263a3275bc4e10ab53ad61c38cb30d793ace2e483de9d6315142118ea69d5f02742f7823c9d5b189c35f4eab8f7e3aa665e8d169d4f1afc3ad84569d4b02740af4ea38a3a19443564ea18ca2384a74fcd030d593a763528e9b8dba1f023a8c7510f893a663b384829d2f36543604e95871609aa749c6810d793a4665782a69d1f1514153c3810cf61af2115c2a7045510ce74384329d1b03843c64e8b81c209aa744c5c1037d3a1e3aa86fc8ee71dcc3e247378e6e1eda742c5a3033d3a0e21585109d030e241948ca89cff01040ce4e7d827219cc1854e7b8362099273cc06907c139de47388db01aa23526ffc0370341341e2068d0699870184661466d8cda199c1498dfe9c77018c71d4e758a9e05c22eac5890ba939ce032830e85870b0c0464e498b4a3922733c0411ccd39c62a781729cdf191414f4e478b4a01147234e6d80ce0bf46f04e6b8082168c16681a29cd300fc1e14e5b8b12396a2d6c5a5008a0f22262c5ad07ea009c2c484c48bd717ac10d4e49808a0f1a262c4c500e912de25b84b10a21357e0218d5e83eb07d472444d58b6a1352733c1ff0b32399616181a29cc7109c2f64e6185260c2a72fc5bf05b103be07781ac8e9717340e0419185420642039c74b00e5397602e80889cb700b4111818c9cb3168c0d14e5785260e3c1854e558a0a1342729c36d19e9394605b84469c9f16640d04e4d871632aa725c52709221d262858562831f1d2436c818e9c9317042cc8e479bc207040d18259034139162d281a29c870da41ce834b047939062d281a09c7f016c0424def806e0672226c05f1bdd0bae39482ea888f111c284844c9c7b184431c4e3b84c238e62e38d389c6f0e441854e358aae1ccc3c04e338b96070214dc29b1b1538c610c85829c5f19e44f24e2d8b8a34aa715c527092138a627088ea9c4f14a42214e2582560472711c24b03591b3e0fd808881af1b3c06b4e218072387e2cb83c49c3b16f42f14e1b871a05b270cc095017937ae2de8dea8f170a6408e46eb8f1631140ea8c3c8d9f1bac3674e178a5a3856248850f0889371e28685629b6b15340b746cb811e1b2a6afc48d1991347602f83e09a0f017c1f24cfb8852026a670c38f19f5335e1a6831098cf13844e947bd8b0e17523d9c71303551eb610f82a30e3d1eae2ce83c48f530e3c18447a387221e362a681728f1707ac0e88c408f0b171c0e046ed8dda00021f2c5bf07c904ce28c81328f07019c68e477d8b5e335a3bdc3a11b8d1de61ca8db48eef1a3c63347758a82357a3b0c52d1a0d06460bc8190831f05e40c743b5873e0ed20d5c17b03550f561d083d4835b05ec0d6474387263382380c7430e011d463c287508eaf1e143c147378f0a1d5a36bc7370dad1c863be8720884b1df421246d38efa1b4a3a6c77d0e991d563d187548e4b1ea439247338f661cca38fc7b30e3d1d4e3d987528ebb1ef43ae47278f7a1c9a368c7ad0da11cc63d587308acb1e342b2475f8f161592281c7790a051d763ba85028ea31dec28147338eee140a232c76108c91cc63ae84648e431d7c23244258ea210921a0c73306811c7e398834085231c8414846d18e3e0a42000c6d100011b3e36780008da71b4c00046d78dae00021e9c5c507bd014e02983d29b7313b46dc41af80ae06ba6e8c3f31ba10b661d482d8838b060c0e24dad830236b2239c3ad08e5197e2a3865e99fb0e2c67e4d55874e355210dc185043507060c181c0837f060c0df442b875610aa0d2c1810349068e0c081a2833f06040cf41a1830206820dec18303790f0e1d383c287930e9c1e443e587520f9214fc187053d06760c0819c9c270d9466543c5874e0f121e0c3a707810c1603383048997172426546ef80ce1bba692c06b1a49351e1d38d4699df14c46774e11869a0d2c1844d1d8306054407081bc848307dc68e423b84760d1c1204e0f880e35026c2c05f1a5535fe00a80ba99af07546bf430f8b8a3502160c40b075212ec187425f8b3a0b0212cc38f19ad070e0fb805d030636142e3825904be070a706c4290891070e0e18e0b85e20d3a704c5c30af23422703c5c30d0d35fe0bd824d1afd1e3e3c785d49c0b00e42088dc49ab714ec6ad4d3b810a0014075430583060c1469d4e0385fe0cd2700c18305fe172c0df41558b9205523b2c7b30ec9349e0358d2687670e7c1d94dff86de0d3a6cdc06703060c146cd4d1d8306347226ac17b09a937f62e68dd49a3b0bf468e4dd580ca34aa2d5c5870b5617523cac3011ba91ba62e58686898b1ba43ca85d48983131426044cb875201a426583e49bf7) (ReplayFast.packedGroup 6 0x40344b8502d84f6266a7ecccd31c26047c7ec502b9e9a27c2814c14702dd409e1ac86aca04b057427e851f0d7a19ec57e46bb8c1e3e0a128c2510d75408e2a286bca04319cc30e86c09f370db47cd82cea03f064c11d501d8c2208ea6edcddb1ef5406e04e815ca0330d5c7bd4ead8a8a3ab280bca5d018e27fa80ac3791f6d39f67818e7d02c9404e0c38fdea00b0dec8024d3f998a34fc7b7500d8326338c8068238a017149480550118dc237e2807c43118b540362f78525013a402e3578d0d1bf1402665e86f90a4a37e4357809d0bde394a771c5051dc53abe65e86f906da14947648df90d5e0d347574fc98a923f22803c61d0c7140163d787b9067f3e3c7d74251867e094417450038706059a66ac29519a9400629283651ffe056a7f1c0e51fc5029e6ae8737014d2c360648b0c9fff34347094af59ef62bd27fec1991b193fee0b980931f853fe6185806703813fde7988d0d1f013fd633382d49fe70c744de4fb98a5a3ee27f8c3b7088d3fbe1938970814f14842fb80a69fdb00ec0984feb813a37e27f4c3b91b0938c61a683471c613f9e4f8813b12b13f961a6834705a13f8e071801e99bf05c466f81529fc30a5c3254fdf852a007a7eec4bf082d3f6e29683b71f3a123a7ecc64d05ad3f5e6c28003007234ac20e4fd585060a0452a421b884e10a410d4fd3807e107a718ccf91c620d3a7e8c03d1c9d3f3e01e8daa9f9b0ddc7e64d67997a3e02346cd670d1a338a7e6c375156d3f2e14b834e9f93031c0b34fb386da3eca7e2cfc51596032450b4fc7833608ea7e2c0c70196291a7e1c17102e601840754fc1807e0f227dfc01502a5361620f8d85082d3ef602e81bc9f7708441b68cdb99b608da7dcc3b708853ede064854702cd3ed60cc823a9f6708e421ac2b5069d029e05384349f6308547314faf8e820e5a7d6c54302cd3eae1bc81669f531cec7d3c6f91ef53e961c8834e9f47064c7c182ce9f43150c0b24f9f86da064c7c182d69f3b143c2214f318a4a3cc27cdc34d047d38de1498e369f270db40cd8f7f842208e2315c62b0c5a160a79dc5391e753a1e1b08e868f770fcc3dd4f058a263c120e2c06b03893d9e0fb8f669e8b14c47a24eb58a923ad2765c36d1d9513160f384c498cf13ac6334e2380a2388a390c3a50e411cc61d2873088cb0e94232429182fe0a42368c17f0da110961d184248c130d843044f038a923e4a749c3811d2537e61b28f7e9b43016c6d04c6986c63c0a0aac3a902a916ce22885b3049e37e234dc69b0d1e1a5c34a8c688467167c1194e41808a3902710c4131c4136b60228dac8c13148c3044f998a460e5c672860884bf351c12f82369f2f15243d78cb5195e059c7cac24f19893e4e1c386bc9d930d9429286f9197a056c7648e129f2306c46d14e938a823a4a7c7c549196a32bc0b282e30d793dee2918f7a9f1b14ec2ab4f8b836a160c14b8cd4836b06d43168d129f1314dc28c85569f0f0d0c11c46ed811e00ac3764f858aae355e6ab86bc9cf70e3c73d4f83869a0d140c982389d83099c13580931d813e061ac8ea29eff14940ae4f7d8c2208f25cdc49d17353dee052815c867b128c3994233807a08cc0d242ef886e10f428842ed85de0cf417641c58b9a34ac2a781c502e13de62cf823103410ece01885910765353602d8d4c8f1f000c6a041ad8f1e06b22c3c58707ee1df27bbc0310b2206327bac61101793dce09388dc8763161c1d84d299a521aba7b8c03d0b3e08cc0d04f679ece38fa7b7c54902cd3db603180f09d8714947614f6b8cbe32de65b83968e9701ac3a54f698a4a1aba72dce5b050f1c6c14346ed8dda04a26e8c70d09a91eee02687bb1ba1131602684c49cb7078472d477b8bd212d2039c0730ef5186e2b8861a9a8b1e643a383b08e37351438d474d8e9a1e827b3c2fd1b853d9629e8f349ec717040e04f618106178420d4f5f86f20e5a723c5cd00d6391a304c0ab02b917fe2ff86090b053a1e28a80ab02ba3a1c3034f5d836a173a39ec72b0e793d6e0a08147003d1966306853108ce13bc1db8f39091e157432c4f598a7614643994f5789a6135c23384fa9eab085c13546078a2a10d22fec6070bfa160a7a9c65b0cc2160a7a8c53b1dda3d3e6ab85569e9b0e442a7814902e13d2e20f84190b7e34aa7a4c5191e611dc636f87709e8f0e440a2816c9e8b18342254f438a323cc468d85569e8314e479fc5191e623cf668d85589e7703240b387030ab53ce62eb83d7082d3cde287850d09a13cd60b38f338e06155a798c36101460572797c4eb09c627c2796c1b104d13cae2b385710c3618e2794c09d1e1303140824d1583620cda159c3871e1109b668a82b284d309b41a582689e4f18342214ee98a863ba2792c67306113c8e1c78f218362384670882669e3f19e4255476d8eda32f47504f1d8b9606fa78dc5171a2d0ac632b82b09e3311bc08e4f0b8a920e1c3408f0a9e2f018c0de4f019e021ed2662c38719893c562cf81a09d93047c7644d958cf60a3c6ca86bc9e2706cc0dc83329e23194c787c6791e1b1e9c7094f0b82761b04784ccb102d134fe0628d3e833f167c0cf4f078362099a782c4e709093c0e2fb85210d6135762908d5c886b108c21a44ab88be13742554f018ece121277fc1b91b453bf630586010b053bee1bd8ed58a823b5277cc6791def))) (q (q (ReplayFast.packedGroup 6 0x6c486ec38f1a2533de1bd8cf68c9711c432550db853a0d3a86cc0150179435e65a8caf1a7d43561a990c89de70e2477946c18a821b02128c28f04a13ea61ae8fa9219142ee1ab90baa1a742946868eb8a19f0d9486750d19a1a3df2867c7bf0f8e3ebe12d8faea19b06040c1820688af108c22b50cb832a02e411d42518cf60942864c37b0559431e39c90c5995e3b52861c3231395430610681a704c942fe3df8f0299530e446544e11871e06c419690bf0e121f147818cc50ce6187470850bf865a0e1c2a48f3102ca42f606281391cf60d347c850bb86f633fe67f873b055b0c8c1cb425b86ca0ab204bc25b012d42e61a3839ca163167c85850b785320d3a85ac61d0ee942ce1088cf5047200f42cc81a2a16300dc0d150af996a32bc73e834d1a7d42b61088d0b0f7e1c1469f50ab8e021ee468b50a999d2340c76a50a7996a32bc0b284a10d79334e38087b919d10ab637c8cbd19a60ab470942b1824e0ac2748ce9119d142961ae851f024e056a767c525024e3b3a851c375072d342e1b285250df232f46854d3f870e34fa850c6531695427e2928eab1db9427637c815a9c8b0114722509b8b2a19a284cc007001e0212358c52506ca1ac46fc5097847a08e401e8e58a10b005c00480bc95ff143422247278cf62bfa346c7270d1a4212821d0430e711c9e3628726a12b32bc77b4e9d8cf63a72849cd8900ca016420d5091800604c2844c26b04ce018c6c44f8f87023e3c37b4fff8a920e1c0b24f6f86de198c29786b49e630e1c7b747278e4e27d2697c3bf025a34ba393c6c91ffe1c9c1948f312111112e296844b0a1e125a393cfff05021c9c4e5508f93da13a44ea4ff39fe6272a393c727211b0d9c350508b87ae1072844c9bd1d1e279a843c37b0a8a0e5c65282a6a10b272c14089869977099c13482171975420e30e80c504d14206277846720ff0edc697507da0e61eba83dc27f14d941e60c2818304cd32ce66283870a9232ca360c6810d8141de12b8da2a0eb119c277852d076e123a839ccaf20e61874662507386fe32d46578f6f05ca0314397820d04d505160a2813f003d41c6837806704c90b961c085491e060b940b24f3196a63cc2748c7af0a8a3a42837c26b04ca171e2e38de09a9714b46a54b3b96922cf40e78b3aa0db000c07545eb800a021204bc0970bd541ae78e8033001a02ea687c6431a1e199a834c773095140c6237851091630a4c1c89030915f22bc458801e9cfb15241c38cb5195e39f2833c39106113e961498fa48417081c105805d1a71086e10d834ea0cb0e1c7db5061806a04c282bc5310c1a1ad2821ccaf1e05405e0a4905c8e4f405c4cd425186fa32bc39382510e5d40e602c8084a04b153c0ba501784ea3ffe34689869fdb33447094fc5871a05ca654c54f029205d25acc38d19512d4e37087c496973ffc79846b18e021ac20f2cb53169607945ac46bba0862cfc5fa81db18151a36346860f01e640e435d868d19de064c1b68f9f20be407a35dc68d0c1e0db481c81931efe3f1435d832b1f9a0c4c3468663203e02741ab83970e721cec65786f920491aee346836d2072064c7bf905701e6198432d866303260db435d901f059e08e405c8fed030a085400e800f1ea6405c2ec84b51c79415e7e2903920c20cac7e6831306ae415c831cce5072d418634680f32072064c1b686bb203e0b3c82fc03b1b21416e2eb86389d4f1514753505786ae3dec4ef504d80b2017413250399f8a0a0c4b84fc59f8a272a15ec34d057a08e27f7cfef1395405e10382050bb6021a806c36d056a416a804c36d033240f27e2c6c50d1936f633981391b792c3605281588d1b4034804868d07160e4c51c838f15de19ec5868eb49efb0d947bd4bb38c4e2e9a57ac6791d6927fe1b28cd28d1b40344e5905720120e341a5836d01e627fc0c982390c6e082c3468fc5174527fe804838913fe0e345d949ffa0120d2c1b689ff032608e431b820693ff40241c6838906e60d2c4fa836d13fe2adc5178fc90e0a1be41b28df91efa2bd24ffd009071a27fa7bec09d1ef927fe4ff9017063e301a4ffc9ff209e40e2346c0590d1940268069009139536ee1c385491b763312804d04d20be27d4194900895ff19e457f5009937a279c1b283810cf6151480487bf0d7940d61c39034a0bf33f4826505d85260c1a826d04d0d913f661b28fd8a0170d948055011813a4042358c7b90d61416e117834ea0b3072459d504da09a415e197899b04f225c27bacf75046d41560b8806102e541463d78caf1d253c76019808497673c7478b905114ba2adc18f867b1f8a2eca829c05b0299414613c8a67202e27fe4ff904f8cf63ad2826c36d201a0e744e5504b8066021a77ac36519a61c0477a5039a072285a824c7090f8a3c0a823c543070e3a4c09d8dbaa08b41140f181d717c9411659e81cb1675410e82181d903ae2d22821cbfb03de2cf2820c3851da940e60d4903885770aec1a74d3b80b234ea81fc05b02a53abe1b28eaea07b00cc11b50358422099468980c50c3a40d47b74e3380ba38ca81dc05d1bc140e618f8bf49b3b01746ce4e3980ba38e281bc03505a940d66588cc4a06711fc3564f938c163e4a818c149061540be78e8d25037a019c269502d871e08441b68193065606c411c8d130c62081a806c9f5205a0a0c1ac821106da) (ReplayFast.packedGroup 6 0x306a8c8c5270ac5463e0f081dd1815063611281dd0319339e1b28ce71d85401e2038d1c8b67145c8b540ef8bde401a025c1d301f6012c07785b29ccb0104732518d806e017c044518b9ff644ba8c4c9b3063a27027bbcf030567152415948958cf22252711c4bd1cf11c362b386868b7316e40e48e230e1a3dda38dcf770e360a122d7c225031906b602881d5049616bc0d651879676079c0ed8be4a2f70dec28b917aa147139c2898f8c9bef0da468541338266384a3ccc31d214507ce0f98f1c89ab015c12684d50e271c4c14243b5876a1e626a2c85510ae0c54429474d80b2021a2d9c04b03a601d2017c431005e35146fb405380a61d342d9518597ce2fd40e68b3e9223244477b51838a4e123a3a3c50f0a12123a1dac7470769460629d8d56a2ff14b424741c180ba0702848c00f212132fe29384ed197d45f629285551a32384a8bdc3591f1a30fc3c08787197a1d048138693072d45e63d39026a2ef16fc1ef4e638ab604dc86446038c06398a156c353055945d629b917389c2155a780ceb90cae3c028b8c35d02b545be0318f6282d30e1c0b4516d8cf212ba8b5c385187d2c362918b0c95330d5c54c50eb86fe43aa756c3851d59192e14e864aa2d3009c5f44ec1a0f23b023b1c5410ec53a5e1c08e969b2b0e046ca513987022ac2831c35720c5314e0f081c918a53e5e1bb8f969ab314ec5dccd590aad2eb61d48183227129365268bad049a2ee28b3c3630d5945961b0815c96a30dcc1a741e983d607a40ee8b50a2c71be489d4a9986c22a628b0c35706f6418e831815ca283165c8a0511d818e44728afcd0d1ab932b67648df9069a32b2801c0c72005457600680030175456e29e8f3ca2b31e042ac5157807e0f1221ac4410869455618284cc9897312c5d15153985207b45a251518a1e1424249491192221f126abcd570ab1453e29d8ef6a29b0d241a182d0a29710c45c04b558392077c5aa47bd83021ef27fec36d04723ff411e514986f6356a54cc3651531451e27588e2997311ac65c4c45852e311263ac3fb18e93e661b08f98a28b183c7b75143875a15fc2ba86890999450601f83c6a27f1a2426b513d813a44ee1ab815c8f7b061411c47459c92111a1d8c7bd0e8a0ec289cc5cd0bfd44de2cb83c6a26b0cbc36451339a321ab2898c3890716349215ec36d057922b628a85131159403e427828110ad3e161b78f530d6930fe29d8f8496af14c42214b4f987e2d5c0e48b4e987f077c0e98c3e9b370d5c7af47d39b361332262cb451852306c2628be8840b060410247d19f821f4c13987d09f830a0413d885c9e6713ac58e4e258816041a6c5c0b5003d32e614a8e2498ab167c6ff461b8ace186a625c0f91689311632e8d8a927b145c28a893c988304b40424c3d9c821244166848e96bb0db41694b4da01e3192513c083020d08160c1820493f3320464583f516c910d62ce8fc0857f289c193831d13f103d65d18b8101ea2d120f7c53d1e6605920f2c3791971078e27084e713d5076615f843483af258c18e89648397072c0ec81d7039e079c0f241d9839607bc0ec81e483af2d340ed8c3c8397075c5ae81cb03c607925aecc51039a2d720ebcc451882075c5a84b6f96de312c0e781e716ad312e5a781db187d2dbe6258b6f039a31522d0c5a10ccd44be5c080fb168944b61a6834705ad3f7e030806320b9242e13a8aba9207240c4854c5799f23f7c1a74bff80be041a527c24f04962ffa488c7570ab1242e62b89111216293a62bca7d14b209fc48c4a4d849e092c62b4903949a240a895c5730ace199a894c4e712a923c6478912904f60a0c4fb48f191ea23ec13b88f0a253284c13c89faa24f3e041ac8ce6a24b4494501827b11e54496139828111e9448e29e8379224315643818166a23f32dc0b3511d87063d92513c9fb063e289a581c4eb09ce2c0a485c27104ea242a520c4e71481446e27389c6a23313844c2511784fa09cc4af4f358a7a0de479a511584f60a0c4af51138eae156a481c903121e09f44824a4d850209ec1418a4ca22309ec887c28112e93efe0068fbe920709cc13b8902922309e413889109a7f32bc65a8211071e34fa875c543027605a20cfce41033e36c4223445d88ba135a7b4c3650df232f46fc8f69013a43aa886c28f2185442e1a782f104c93f9e7f389bc965b168c3344ae595ca2cb45744ae58ca62b9214fc32d065e0a7a884c061029d17ae02c85eb01d141b6002906ca20f001400180e8a20b068c007856b053d440e84c903ea20300dc0424d938c8e0a7a22bc5450196115a360c3810d021b046c98ec694cf19ec53350ff995e1dd287ec52f091d09461288ed2a1f7413404250ad86d20e2c85650f980ce34da7e4c3810d813a161c28fc89b97153c6e54e7f871e42ba225ce85033e36c46d68e7f08952b963288ae4a1ef0e5439e50f586b21aba128c35f04a13a6e74d86b8a187083c1ad871e88af189c22b45798ae615e26dec38f03620e1c2a48f911b7a0c2239ed0c313590ba6147837521461cf41744ddb9bb63eda879c371069d33fe1ae8cfea1e3049c5e24cd386ba334c7bd40e7802e004407350ef802a003c07550ed8a5a144421c8496965b195459650eb8bde08ea874c11f092d439e685873a8c931924237829ea1cb0e5c871cca51db943860d8838f20690abe14782aea1bf)) (q (ReplayFast.packedGroup 6 0x2d260058c98896b002c25a45838016160a00fc00b003d23466a08571085522d602f8e0e915b00dc8cf489ba2be0fe45f5487b8a2e14ec61f8557067244ca43bc5170a7621da432c51d1e01210601c83c288f711ec3d748358cd6369c24841fb80ba07ec6f948318b8207ec81d482983ee3972407c52520c5202601c808880970934011804a900700cc04447f78b7a1a1a3f8c3570a32456c0ae470b801608f411c80930e151f96108838f069d1f361a68347059d1e7e0f082231cb51da600580af1b151ace4b2832312c11a26005859f0ef515fe003879e83db07b45a481d317f507b60f681d5167915ee7568cb10cbd15d61a98e628adb0c4c73f43ad894e30721d5c519074f3e343bf8caf1df101261ab8798803b0a4c73e400b801615ea009cc2d1082306a005c89b0026002c2ad87810df220c4401802f1942012408f83ac80171364418801d0016461487e8663025d00be28c802e802714640098fd30ada3e343c086f910621f341ab815d013a0eac1d38f7b1e8a203a2b6c89b100515461898018875303841c98d30867b0e4c745418d8e820e3c7af8313215d058e79a8057849e3562029c54f086100a604481088027004c0148808805f3e343c38741003100a602b856c80330d5c8c14013867a004c414889b0d9200a420a84d90ed2146444d818d0016006431c86b30c1e33740608535020a155c062877f0f0232d465786f910ca0dec79888350a9e038443d402987d20ea41d384170c6e06341d483a7185a306c6098c2b0b1a00bc5c080fd00a62e8a009c02911360cf445a85750026002c2bf80190d0e301c3448f4d00921b243b48109020e03c412c80c0805322d419e8029180e012444d88290752004c1d380190d921da420d84190a7618dc26c81071ede031427a88ad1e9a155c078877f1cae32d409c81630fc9012644d880306461fda014cc31067a20a400e80130052053429d85510a32041c2ab80e10efe32bc3f8402987d203cc1d483a71836304c5a28bcf0052012245ac89b07520e9c7b08337066a106c20c86370212041c45a84f10d86234245ac89b0026002c00c86c90ed23dbc27a80c11e9a03c4108838f1f6522561c4889491430e2c68948218a7615622a8c82909b215441d484d91041226e3628830912b0ca47304821a286208240ac65122cd154641485750afe1a242a8854f1042225461b455187520074009814d09a61542375c6eb03ba07840e48c508db7345c27086da8fe3205475687f0908311445d148359082182441a488f870a189c0658ea690ef1b6c357484d81922bd2222c0b7088920ee5aa8be88fb3340c6ae47d7872205c20c6c18d0af720a419ec6c31061063630e8519229218748db833d031a15ec28c889b0a76356c2ac83391f4d15ee3ec91bb0fad063619e91b70d8a18cc00c800b017a063445a433d8c3a46dc41d91ad22920cf42bd8575001600646ad8387109a18bc0708105020e46d4060483b8c3a14643629149067b46dc28c853b0c3a356c2ac8387070a223c19e883b10ee227e0708ca8911f0dec1c0888e867b18743bf8781195e1d6435f86b906f6226c450889f08460cf422951bb8a2a45228dcc3811ab546de3b48830a2970314659443181c210c2432c8650c12226a45ac3a7229622d214fc29f069d46d61b491b4a297304c8a58c2a912b19ec44a51b59af2070c67e51b39e7a18228d8c361044e05727d3cfa70f0115b61d483a7182615b460d51af826e0e5a754c5551d521e028d6c5170a2a22d28d5c52d092d21360c6884ca353056c37c88c18e76460a3b4c5311181121685287690909469e3398e60978711fc5e151a58c1e3dfa668ccd11ebd431e1bd90c685a70d9c16943ad874e0eb4331852f092d468e1f78b48980b2cfc60183ef1809431e1a990c72191466e33c8d011e0546161d383ad0a5e12427c1cf831d950b4e149832905a520c60c68830a08b0e146ac4f27a08a4612460c3ab074e3c9a43dced50d7e21ec31388c091a3466c0c688d1234319e4618519f8402068a8cec54b099946665df8bd09ce30e347384d79871635e22d7c58f0b5d464e11186b0a1fb0e9c1d690fc9ba3305460e83ef168d10c61c98172831b0e9c609843100ae06342b6c3ed185106361d48c1a80af0ea460d919d07de0fa42ba856d0bc618d40e38637185a2d146158203040207ec2c68c0717d22fdc01880571ba206328afcb5f07d62d8a686cd0d13fd31ce8af8608918f05f40bf871e88f732bc756443198e610c423d88c7233a1aa477a88c70ada15fc2408667185d207623b875c88f74664639919d184e11ec40e4c739012464c2798c72a32f0e4c0b85193905210c62929193232e46748cf87810df232f46fc84311d85467e2929193a3261562219c0a508653d861d483a71ec146761d38c12a33715d42bf8686a33315842af8cdca32f1e0465e8ec3074e1be46fc809d0bde111c40751938a7220528c1c37b072d208627088209fa7139c40e4d0d9a1a3b0a639c3a7075a149c63984911c17193408f900098e70e9c1d69182984b17bc23ec09d201511ee23d847d20012fae1f98c7285ef00cc7e9407385ee382a024c04900e52f565f581df168d2f368c98c26977f2efc5e684a118492efe24f849d17a911fe23f8bbf08f62f1223fc47f08fa306276bc4911dae124a8cacd47016e39028c9cc2907e2) (ReplayFast.packedGroup 6 0xd5c45c882d0fc20de47af9127188e1cec40c864d179522e633688b91e9a3d6a45cc66d105a0dec1898357072e311c39d864d0df232f44ff811f197e3a841ab83970e7232bc45c85451ded2f263268bc897971be45e54efd814602944334bf386da2332441c88320012cee1958f86919b061c0c088bd85a221ae70582ce90b315340b8466d8cda16042bb8687030621641898b3b061921661bd88591dfa233242cc37b06ae061c0c085251126311c760864d0ca6047c44382d505ae0cac1b6885904fa21aa449c37b1df919b62c085770d0e0dec33680190e7232bc45e466d86f6060418e8897112619e476a866d0f7e218437c8bf3044637e245eced511263a3c45e4f5b8cf61fea792c5291b1d3c2e39c8cb5195e30ea767c51719a30d641918cd11a2d33e668c917499e717bc87a4b87a0262e1c113822516f1332e28b9026988f3fb41cb4c3b9e62420c6624c0189ce38c25feccbd1e352fbe28b8556979727fc5e4c11f197d2e260c1818507262dea448c0a302ad220e5c4881890e70dec67990c890df329486442cb85961fea318c63110de0e2c439832f0fce1fbc13887ea90e70604318834310de061c168864d10e60e341b986c50fc2152433d86bd0f7e32f441687eb06c6332a439c86f0c620e241a18187030221844398855065e0b4416786c5023e1934800889690e70e241c5827110e521c6657872f04921afa437c631071a1f84318886f07161fba437c631071221bc438857b112121c61b987f5051e430c3f5486f8c620dcc2a4870502ce0e2c2be8577030618bc527485f8c4e03547854853890e378a37fc67b112d18c60c281870c620dac1a746318c620e6c67c4631873a18c41b3885f10de1bfc0c181811eb51bfe0c18185030e1b1c31a886d19d2099c3d7853b10ba32bc1c28eed0d7a3c944304631873a0d9c1a88183030a060431886eb0d8e18d413386ff04e221f237fcbc904e221c2318c6310ade16040c0835106ce20b444188530a4a19a487e8ce90dfe2e3a441d0cd030606142f086c70c6a099c2928bc91112220c275853b044e155c68d8df89793209429d8183030e450c3f78e13041e0e143d78d95195e1fec79286bc971f089c1128b8e97233f8c3298fd28dff027437f87b696f70384132463199f23e9c31847cb988e088c5c8463186ce1f2c0c18185030235b45e4885f16f62fbc318827104ce21c25bdc85f0302060c6b68009030a006c0e4822304e22ff45bd88710c6232c25e4c181030635b42b781850b0219a45e4865322b6062c5f7863104e2099c43e4bc98306060460081c917e11f2e1b3856f0b0206043e58c3b10a6216c42786690ca6419a5e3cbc917960aac5e34c3b86ce0e6c0c18009030a16040c08017219a3b3c84d8637017603f46068bef17fa30ec1328ba50556092c4385067a3262fc23e5d0af20ce1f2a857d00b1059419e04e81089f4f33e47d38009002e03cc05d912e9f4f3e9c0798009002202127d3cfa7073643327d3c009002e03cc05d836704063b3e31b858103022e1c6068bef2026426c42f82ab18753b160c281871ba30da41a74bfb8c320dc43de4b89824e1fd25c2c369001206140c0801716eb3dd43de4b3b8306004400d8187029e419c0a9489b91363742446c5291d891f468c38b3b17f607345f647a98306061c3d4469d851e0c54767466d8a823bdc7b487be862f0c5c190888c85971fd418a87fe81cf03cc0048011002e42bc7d3913301ce0b2c05d8b7d010e178434e8b8485973e9c899820481cf42bc165838907220e3c07980e70306002400b80bb16f61f445b942cba15e03cc0048017171202ec0c285810ade44cc0c38183060e0d3c3368b7d03022de41658b7505521fd43f58663169620b2165c2cb02292e2685780f30012005c05d8b888fa31f441258874a2673e9c1969132a2b7217c329886ea2871fd4329882ca2671fac14087fe9f4f03cc00480172266213c05d8fa6a26742bc0c2818704fe44cc140885707120d3c1b5836710a6216c2b785810cd2194c5c4513381e6002400b80baa1fb214c329885aa15f028c3f55013844e088c5f74fe3911619544644fd38ca222127d3c1c701e600240088085225d2fd65f381c917e93e2e2df8dd49f0f06c46a7477b84d61dec1324f859bee1e027b0c26b20f2362a7adc2070dd6213a77fc00d000602f2666c13b063219f41bf8ccc996f32dc0b24c0f85263bfa605c523014a418a604cc0f18121a546054f5387261e3222cc53f079a11627a2c3570f7e1f1437c870902ba03dc79846038432180a780c39301c205b23b1c6550ec51c0e832870319453bf676a8ee5994a0062694c3591a511a261088d3104ca33d434482369d830d5c8d44e8b818a398e3138eb099b31be465e8cd89cc30dec61f44858a3e049c2424e5d8dde090420b4e5b85fa3ef201dc22f04620d3a005c0930076002a689c2111f0e344a368c06507c117a62f485c50b050b7608882dd0da21bcc09e4e318a26155a661c7bf0f8a1be43848cc29c1f1ebc3db8cb50dc2330e0b386ed93fe1bb46fc400b8016330a6f9c00b1f09369e005901298af002c62b4145801605126c5c00b1fc533760058e309963002c7604c9980163e2a3bdc00b0ef531460058efc8c57002c3154c3780163d6a2fec00b0bf9196600586588bff002c2ff4beb80163d4a5aac00b1dc9)))) (q (q (ReplayFast.packedGroup 6 0x44098821d0c6104c60988875001209c40084317873215da0c2cfb90a1e41fa098c00904fa0042073c009002209f413f82710faa21d45c488390012071c19a838f10c1006e28b84eb0a723aa2004c0090f9e18c2004c7ff01ce04c40c2831703020044336836f00123e6440590570c1a198c809801b20c500260c1818106261fec1038637001119b63fa80111f32202c00881810cda1834809466da0c6146441243178d9206163ff86c30cd9056633e8c3082630dec3ff83730aed039e0ac80e70f9e04c20acc0e7071a15da073c0e7030a215c0ac8630830b20cc0c18357002209cc428886310c20e3c42a40e790b620cc0c28181062e039c42b43178f9e213c1ac8395030609cc428886310c20c4c1a1838f119a0c5a3e7c21d0021039e07386308263213c42b888504e61f3c5c488508037146428f88c48013002400d8f6f065604c444348978a2e328a434ccaf196a15244348164911719ec61848899f0222063d7887d995e3bea436c4730a2121a676f8f0290cf119c27684d090930e4c8794197832e3dfa41fc49922a920b62788db681af082401b8206811f013c04780d68fdf00f46c647e785323c620fac06b03e91f962d28e64850f16bc11282868fc30b1472c47df800e000c0a947bd82160b8c09e47a984761d5672284468d130e3c108826503720dc434490b716a91a261b8838f0422354c344472986ae061a37fc54122d90ba61a982e88b0314ec77c4317862e35120f9c05d03e507ee20a81fa82d315240b4456f86963372264c599115912fe3028fb088f7415466f433b9f26326219cc38f22150ba618a82e88597150474b42b186ca0ac2152c4eb0ae90916735823a84533adc102ceeb0efd061e8d7855682ef0dc430c8eba82b30dc41144135816e407200bc47b19d100463f58011002e0da43de860f030a06041b48237013a1ef42f7813502b2402c43e415986d21ef42f78185030208dc04e900b030a06041b48237013a2e1405b88b30a46061c0ae815906720cec08f858106260cbc194885b040a1ca43a98176840b225c37f8ec6826b04d45c2888b06ba06140c08369046e027405b88b30a4605740c3c6fd0eaa05de0c2818106d208dc05b88b3013a1ef42f781770d8e234a0bbc607118504d60c2818101cf0da411b809d0f7a17bc805401780221fac0c28181002e1ef411d8ca706a20dc404e817701ce0b2c45240e782ee027433680e704f60ddc09a80b710d220b404e8183030237e437b87010f72384c15282ab0e5e09145f241358fbe1494191906281cf0b2c43e401780221fac3ff8017068606140c08237013a17bc30790ae802f1fbc0c3818521e620b41bb860f06ae17bc0c181811d86339c3d787b706261b845f989ff02ee0a8c154872f048a09243198c4280231fac0088135002e06140c087d501ce2294102823b194e027444082cb8a4a42ac6fc42058faa06140c085ef0c2222641029085046d081607388a50a420d4486886ae826b23243f54017971220e410288a5030606047b487bf0e0a30ea008c7eb026a004400481850302005c3fa836d1eea329a102c181047d04d60c0823f002200240c28181002e04d41a18b74826b00440c1818504ce04d433681810c2208ec04e88250a32458209ac181210a18cc11d401183060d5c0088863171206140c38181026a0dc45fd8237107e02742918b5120c504d61ab8181171221247b488c080232e2400887e710ce1f82008c313030206145c483950ade060c00480110036061c866820510da0b2c0978e7b0fca1ea46d18371026a03f46d4814f097e1254233823b09920bbc710486d830e0db43f287fa90d30024008801b002e418c3e48519115d219e0c1818110c2218c1a183130f7a18dc37548639e163d7a430c183030a099c132861d229521767ca8f309033293c44447c98a46418a2bbcec50c6108a630787bc81cf20643618181045208fc2bb80e7030203cc004801701763bf45bc87c90502089444c8e8711391f2643388630a4640642bec53b1e79039e36188190452060411f857701e6002400b80bb0c1a2e04073818110c2404c43485191de2328a2bbc8a3050221b211fc371234908a60798009002e1f2440c823f045215dc0658fc110e915de44e828110d108a611f80f30022005c1148efd01d62dca114c23f01e615f42bb80110302005c30680eb174a2e7c5b982290c5e21745d98868847f06140c083710c1e08fa464c38b1d8922265d0824d174d2186051886090ff0d747bd4317862e220418d887e910f061c0c08df0910b403c141827f10c521be1a9886e90ab0c7442a4883890e11ca3fac3230fe920de1c783108ec7147c0938762903320640c2818106d608dc318481981e6002400b87c981762fec05e466f86ae148c0ad452b8a56363a0bbc177110116060c3818106da0b3a2a8ceef0e7105de09a84750cda222444591430a321f241ab81772002332c3d787b70f7232d43ab874122ea1e64443887f0aa220dc1bc853d02ce327c027810b1c1d15460c18187072205242a88306826b19b409a888911162214273917a826b006c0048135172215bc2c0866f21e20c8c1ab88c906f6311a336c66d1032220c6dc8bca8ff70c743fd4bcb8ade002400d8581030204c47fa48b98722405a441c82d0cda15bc004801b0b0219a40978cbf1722220a40cc66d0626) (q (ReplayFast.packedGroup 6 0x384c4f28545115d1d7e0c98ca6873f1e5c3af408f873e023a5d9c39f19851bb61cf86ec80030e7c00046d7873e1b5a3afc39f0ebd15961cf85648f130e7c3c446d3873e1b4a36fc9c90d8e1b7a5aacb5512ad2e966bf814e97430e2c1b4821105e633f257bd06515ed2e7e1c9861106da08447c98e531f9602e42da8cd51ec12e461b68f9f032604b46c84b898406022a5c2c4170b923612451c3af09051b7e4f889f30dbe23ac4e4827b133227947a08897130a1e0465e8d0b19d20db44d5433b86da0cec0c986011efd1b7e45189f088af1b7c22b4b798a722792451c8a313e623ac4f28f41112e3e144c242d385a627fa5bac3b709f24542451c99913e6145c4514b0188fa319a451c7fb13c921164228b00826f04dc2ac47f191461ab207bc7f101ee448a485c28112152dce685878096bb0a4c7644b558af627925a8c61d114128b673f877e91a719ec51648cf872220cc049878c8e6f1cdc30348cd9d46340c77647078a76108c32f80d50c4e1c1a45ec36d03260a4c45e48cba2261eda0a9c31d19ed046608c815291930cdc18640ef8a2e21dc0778d58918b3a8c68c8c0082a7019c0a948c38b6a09aa45fc627229104de09b87fe91771564455c7870e824352454c65f114f32d439c877f0f5e0e5c5f7869f19950b961c38cb5195e0b9439748a59d92210a44cc293065636f243cc5b52111219e1ac82a7194a1e62430cfff0d963cc2427c5250dee1ebc423d1b11d852116345888a8de7148c1c387c91f1e44ea365c39f0ca6013c67490010f6e042c09286e1027a37e436586f290871c143df8f031ffe20f63398139112900761c48329003920be2968631077e38521d2c77f0ab10e8e3488e12873f0e7c28c83a5074614ec7ac9158904f18347b7481f8e72006240dcee51ded0e7e1cf8826901b0ca484648078faa05ca400c46d1fc1002e1c6854f001639c23f1c54f0b0605d23eec5b50c711f6e1a987988dbf1b7c3e18eac8017002c0b844558a7211523eac0dd01b2007a3a8c0dd1e8d14ae18991a68953145c67c8d16891b1864677848d1ca10e860d482ec873f0e7c40042d3823e0b4a1cfc52b0fba12a41bd87db06ae0e7c29483a50746363c3a883a1108e1b0c46785250eba1f5439c87af10ba1af23eec54b0fba136427686c30fc51f76773839f873e20321d0c847117e0e843ee44a98952201a3b8ccbd0df227fc5e48e1288b71dc422d48138a96219a3f1c8131035146e29288a48a07047c33743ff87be0f842b3800307890e7e361839f07fe14ac8c885351b720dec254881f0a42140c454851b184d140e1bd884f0a061f8a40fc4a9115636e446787db89c6213a3a8c54910850e861bc83a08a37138c40f44338b920b621ffc54d073e14ac8c8439f873e0ffc36188cb0a4210cc3ed8e8d10f222ec1d283a30ea10ffe43083ff103513a618e8c0a87ff12a4274439f873e0ffc40d44e989d2201a1ffc4a90d860ffc274883c87ff146c2a48503105d0e7e430839f10890e860648898873f152425488a7073e0e941d083a30a4610cc3ae87330fb61bdc3a7870522763cc404e80c5020601bc1ff486190c21b0c417481390c220ba295c4d90a56204a0acc2db02b1212e3458c3090271b0c41784d910c2206a295c4ed118512a640984a90a561b0c425452b918a14ac409882e918b200426c84f111870dec427881e9167195424241598d160562427c3a5074219e476a854120d11d1e37c8fea88fb0edc427864d1fb61d1c2f7847d1ac1204e29288b30a8a204a460c31d224d22ce400837b06b20e941d1875d0e661ce43d787bf072e1ab4457c6931ded22b63998886914b0dec1ac8ec11792311a400c6c710011d4675685450ea1228e32686af0bde3f6a44ec6f91ef9210e2a2884288670e7c1d190190a4610ca44cc3a10746151c6638166911f15740c044a98d8612a2443c7bf1da922161ac8f5e90eb32d438487390f8a3d7c34c8ef6895312a44178549074a0e8c292875d0e661ebc3df8e130d223c0a281c359074a0e8c3ae87390f5e3d7c34f9026895312a440f8503105d21861cf83a50ca214746bb8f808a0715242818db9103521761ac90270d263d7a281c51d0a0512a62a183a5074219e4254876f0f823ba2281c39f074a0e8c3288e990a05133e2a784ce90b70d9c6c3422d845a07623bcc7790d65215e65a8caf10b913fe3fd84ff111d21563f58d1b10fd21462908820909f14b48008e13023e1edc8088e1490730c7418c89a087cb01941f248338a9a05140b848258a2e3aac7764131806204c2405c38f065a3c823ffc37b06b245ec28b83970d321a7c74f914e8ff70e143138d5a8feb18443c847eb8a2a20823eac7bf0f8a1be4384815d1e523cc23e7c7df1b891da6250849d17b51c2e1498b5c84df0d24137468981c209a233ecbdb17be12745ee41ab849601440d5466d81fa3c72004c0090d11002e004800a8bd300242f4465980121c2a318c0090ed118ae0048df2828b00240a245ff8012362a19dc009067517f60048c508b6b00243154583801230da2bbc0090bf90ece0048658862f00242ff418f80122faa0c1c00916a906060048582803f002400f4131876616440c7404b8b6a012a073c0450fc100464d8897904e62632004c009062e039a004c1830012060437580110c6e18d483c8d1307161fac13e87fe8023) (ReplayFast.packedGroup 6 0x1d5c42a88aa91971e6455948b78df232f480c8b1f1f022c82455c73b197a1ce465788b7164e2b1c81390f50a761afc8a7858b17b521fe13d8ac310a22b3242ac4e71f19207627d8c26890b14c431540498092238440e88ab0a32328c242481d80922372242c04911cd115628c855880930124242845511ee207428c8ca30f021be443f9171023e42044e1481d91ee012422a8485103a2c3c42a83b31609207667482a50f6e232c582448588aa23dc242851919461e0437c90a5138d12165848513214a1be43c08c510aae1954280848488ab23dc0248ad50a7214642ac877f0f0232d465787590df223ec40e8add0a5e241c277846715aa153c28884211dda2b3c6548149018a115426748fb91ee2b5428c85390ab21dfc65a8ad711f6241e8328a1a91f723dc56a857515ba146429c85590efe1e0437c875301862b4c27f81b5155920761528f7d15a5030e28c8539014a108c586881d018523e637c873b21a923de60b88f70a3203dc4a448f78a3222ee29d88ba91971b8443f45759d42139c465445587961152152d0751c164202024c5750a320124491893306ba14e42ac877f0f0232d437c8cbd02ba027478d893906e2305c47d8bf3123101262ba8519054a14f41bc85590f0e1d0415685190a7a15643c38741224603141bc8161124a249c275804906ae03540c388f9122a0c9c1088e7b120d0a962ba88f7182e0a9447e49219e9a237a47bc575124a23dc275855b0f0e1d040248f4d124115d62ba8a3b0a7a36dc28c85590efe1e0465a86f91d0a36a41ae815d013a1c0c1b88bf3157136a651d85750a3236a26dbc53d0a3215643c08cbd1b5233a43818b0e9b531c0c56a4a3b8aea305c4a64a1d8c4e284a2bacd8b182e36a41b8851906ae28742ad87810df2057404e8bf30aea287c27f8a0e943b146451d8a1d1156328a6d4cc171b5245ec4ad4da98a3228ec6518781197a28742758ce9147d28762758a1c947713ac51d4d8b8a3203da6bfca350e062c226bbc0c7157133061df80b9088d2ac67a68aeb09fe2ac2488c53b122105be2a7816f02e605040a383430696330464c4c179e9a337a424c211109130460628f309487406452147a98172432c3d44b41968230441f691a29823307c1fd8b429683304460b83f51681353e236860499333264058801e9a8b3dcc47449199232197c4994d198bfa06040cd8f9a91f324b449088f906f20ab2656c92f125a245c68c88f8837f01b465681bf0ace0f2268cc0d51e69010611e823b00822d22689c53d2241337e41c8331180d20e666f88391361337e41c8cde99f3052c0a1801e99bf0c8c4cf4b15962a2b743288ad6867f0dec3bf833f0f0d24fe480891f0af624fa47fc8ff1d7223da66ec5071ca9332e30e8d58998f139c474461785260c42302c6170c0a060264ccc99003d330e28b8513128132b60368e890835176e1eb85db082d2ac67768ab0994f0dec1c2913891a323442884c9f877a45fa64ccb4919f52bee2a780e315f617fa585c01515f711bc7414aeb9dda2baa520ceed15f51fae3f58a411f19225e29d8897161531462738b0897e7183c67a4bdf89ce278a588c29921e52c2e3f5855709ce2c7a583c4ff12a504de29d813695ef0d2c82a8b489593153c1c9817302e205042ff4ac589ce28d255dc8f7104a23e2550c45713d12a4636f86c508ed294e0398d530b6a099a485c1e313e1234e0f18c2688ef11dc36186de906f06ec41b4797876e13cc20c46f5864626aa2d1c1b919c1046608c826488ef27c42d1847711d60dec48582810506294c1ab8519104245243bf87870c3a32bc3a0914f072e19cc1898f2315211916146821a8b471b7c3cb860d08ee23ac1b885a319ea06d4141851911a5168e28c860d04f62fcc5648ca30f021e1c37c87412276435404e86f4836b33bc11f85a306e2183467a803d04222e7c1c98e5921e606d432285b5152b12fc0c0479788ee23ac54a85190f2e2a843f58aafa2c61e02550c28115412a5623b86df11d60dc4307851910421e0437c8a9504f6406456248d3842223ac41091490efe187465a8caf2112453c776838f15ee2f7c4694a95a27a33d237acaaf047511de36f88eb08ee2c1c54a860d0a320dc458584ff19462aec3bf878119ea32d437c809d20ca057451b835d173e2b6223bc8eb0dbe11dc58546078376353a23bc51919461dfc3c086f90ea614e428c80a510fe2c3430380c308462b642f7875d1ede11dc588413d827a000637a80009887410c0244aed8cf62bb2540c38f1e0d242e4858a80986f14947a28f0297f7149480c8c0b0e021a4c3dc902697e72fcc535827b14b52fce141827915752abe0c98aae84b70d6412d8f5e97d7162c1cf4a95952a3d045854a81950209ec54a4be586ba05725efd0df13f92f761dd844697b718f43128621073f0e7c2fd46d38da615925e5c5170ab234646ae4bc98df232b2548c67b152122be1b188c4913b0d8c29d88c490a3214444e87808f2f02940518aa08dc714f43718e848dbf1b7c4f941cb8116072a36fc8eb0dbe1e5c4ee835906f609ec4cc88af12ae2f2c37b8739072e0a0c4b78bc90c2243844dd8df9062a027472989aa979732d483289e4915f22bc5e4c281130922be1bd879713ba0a0c4b78b9f13ca26ac2a290cf0d7e187486f8e8f13751e5e1bd901918161bdc3808caf0f72))) (q (q (ReplayFast.packedGroup 6 0x2fa438d8c128b1306e46bc45878caa292a1ccc1d9046d0d268808d6c839325cc750896c80a3014402481c901da153c1c68d3b23150726024834900a207220e8c5051b9907266b28c4b006607545fb81d1180e0e640e441d580ba02120e4c1c903aa2fa46148599045a068a1a4c051009239c428c85fc848b18641228cee83a72d140e98bf685c311b4177424b871a3d34199839c835b3d4455a41ab8ad6159c89f40f9976203e45ad405180a2092c0248369073a0e3407683890692071c10e8c4b00f606b40c982cf1a6a06aa0d6c04906d20e741c680ed1896178436283e90712071c10e82e10c2238f471c81ad09de3ee41db85db084e18ba0d6c66b03590b861ce838d01da312c6b283890ffe06aa125c589009201441b4839d071a03b40e3821d0b0e06ae1c48395180e2e8c5e781ab17ee44c471c8d9d002630b4618824f05c62ad20d5c24b05c21c4c0d54589809201441b4839d0696161c2c48d6a8b0f01240288369073a0e340768c4a80ab2f3c5fb8c13185230b461380550b0d16260ca903c8b0b3bb44c644919c76082201ac039006a124226aca191e36283a25ccdf91339110e34181808103050c3f340518092014404084ef07321a442778c4b1b821354282850d097230c437d861108863724272cd73185113560248d65189600cc2778087001e017c6b58dc108ce0e6419684d70df638f46388d9f21d9045660d8bf709aa30b2040c05100920e641b481150aa613ec10e8c4b03ee07f420584110101045683680ed21de153c82a8ffb16923604897408197462fdc5f48c1b0b72304a028c4e508ce01241cc832f065a0da441a85e10b0a03b46b282f700a2184471e907520fe3ee46cf81151e6d014662581fd03ee17841f480810c662e8c6148bf717d230b402885890ef920d6272804907321a4423386c507320cbc37d8c4b0c2214b48658087001e016c02f8c7109a620d424944e580921b141cc84e4810302040fe8d9089cb0124197866b09ca0fa42f0858501da312c0fb81ac89cb146427247ff9b863bfc3ff4691a0da03b42a790551ff6021c897458586d2153c73881710282462c04081fd15ee160c0498236835b30bc6148bf7174616140d644e5984e1a44272853b070a355a348c66b184e1a4461747ef8f221fbc11c4855802a001c87787e28fff43640a647eb84220da4768879082671c1465a86f9197a1dfc0994481978630d42408c148ecf29bc4288a708ea7064c7f28ce28df7312c6b28eff2095199628b851513c1192606380cb12a513964cb84e5132117f64af86e312850dce6a986048333436c30240f78c920d3a075c3fd07ee2d7a061c0d51a250126024855301ee03ac061893509ce066428c80491ea2096449640c3833203ac02485531f26030c3648cef0cb616d425f818106e6175c71e43738aa62c0c40e40c383320844075804906da154c28c86c9047e2fcc30781931dfe3ff412c906f06e60e4c29d85590efe1e0465a8caf0df21d4c5758d7f1f6e030c51841998092066407588e101d6446c2ad877f195e2ac40768ba30b9f173c6bb8a328b9f03240658a128297105c01c841c81d7052c075804906da154c364914517e6027429d8cc70a322abc2ab416f8a0e3e720a5c5fd0aa61b242988049228a18443f584d901d6146427d816f0a761ffc07685570f021be489d809d0892111c28784270776100c242868502963b8c26b414b8296050c64c416f8aa6451427d861109b214642a78f4d0ece199433986fb02de3c5c6ac861d097e12141eb85d70b9d1bee80f875f06963fea2fec7eb09b203ac28c80490aa61b2430785fd0a761ffc2ab88210f0e1bec3a0832710a917f62a986c90c1e01241b6854f0bfa43bc8368d8d15ee08f22fec0eb1e9a153c3f584d900920db40b9834b0ebe17f242acd9b11e120861b681930656407c82f852a8fff14647a88cac8fd7012407585530d9245146638c2682df18440b7476786ea0ddc48b46fb920a22fc48646658a3239822fec37b0a32156c3bf87810df230fc1ab802f2276027411e820d0e5e0b7c19389088a570db47d144838cca327a15fc5530d9108ee34a8c2881d7012407581998aa603de8a286c881d701241b6851901ee03ac0cc82110476184472982bf047108ee0cc804906da03ac28c80f7047608fc5f982bf8326027412c837b057e418a11dc51901ee08ec3c086f91a16290a11dc51910410666075851901ee0d5c024836d033209ec50a8799050628444fb82930656064c76582cf0c9a047c65086fb0df21d9c3c08f050a0230020ccc0eb0a3203dc39d873f0df21d943ab913b194602740cc860f0fd633bc32684831489066628c873f0eae328c10e87fe81d71464024836d0aa617f465187810df244ec04e80eb04220e4c7e58b9f1f2633d45f98d490c021dec299819915f503ae1ab85190bfa328c3c3874104f61e0437c913b013a40643bf8caf00920db42958611203e21546778283047a08ec1a5821303320b143cc87e301d63f7c52b48558a32328c3c3874104f61e041b6801906260a0c42a452b86ae232c00c914f0722052429548559792297a2fec51900920db442a821107262e7c7c98fcb0b6a099c1358ffd0c1e17f40dd88b70f7e1e0444b8a4090ab09ec4ca448389ce30042808483075e111a3ffc85504f61ffc566485586f621fc21685190e7e) (ReplayFast.packedGroup 6 0x19661c78b3a8c470d5c623461f86f232da2fac5170be9180606a8f648beb0d640c3425f8a321ca211dc49b047617d412f83790a7a264c3f6851512221564891877f0f021e1c65a86f90e820594650913b0032042c02787bd00560284000425f8476097c4a345f58476263a2f8cdf91d8602a405085f10bea1b4a2fec5590493215c3bf423b8476097c2ea82490a2a0b762bd89d88493097c11d85d509360b7411d825f0baa09cc89180d51302183c89180d506ee09222eac9510a2a22fc4a942dd86f214f42ac877f196a05943c387410f0232f489180cf01aa27a41ac86ad110a3b3c12387350c9e0b722dcc36d1ed216e411b40c38706030a19cc90f067224722dcc193066916ae65e8cf28a67270c4e68bcb12f512664c6851905bf19ec8c0425f85be08ec12f899313b2199445f425f85be097c11d43398a762f2a12fc25f0672126212fc49b0a6614543f68995133a14e421191491222156430f86230efe1e043ae86f9197a190465090f5204e043c2fa847904bd14ce1bb851505ea09244f4853b0bde34a224cc97518e626721ccc313046d08e611c899c85bf08ec16f899313b2146445f42df84760b7c28a8339132a14e42ac83498f021be4304897486730bd417342df8a2a08ec16f837b132a183c124c3570a7645242ac824904ee1dfc3c087870e5e25ac37c8741194244ec1cb809d0546407c4d342df86e2145411d85390ab21dfc3c087870df21d0430782f506ae328489d837b12220e5c04e8673062608f4106872f05460b7c4c588b113190bd628a88be85cf09cc4c0425f8e42159211dc9c5131e270c28a87fa8473108c29c85150aea15643bf87810eba1be465e8df913fe345c70980a9021e04a432786f108c908262c1817081f70e143138bb881ef19ec4d84087863a2632031c0fb167d014654c815c8097312c8258d648093081c1048037010d011e02486c5009608441b4855300c61fd430880b90472011c67e8e81065a1f84722833905cd011e024804b00c618441c58211008e3ecc84640478092011c025806300a20da4108861104721fd405c86c5071603dc11d908911de098481a8aba8477119c2a785ff069e0a7408b8b2d21d903de28c8cc71a8a3d444949001126101461b482110c221fd405c838b1b3235e40288cfd1f660cca031c0490096011c03180f71e9a20341c5910711aa40d470881b91b121faa07bc28519f9018e023804900960e2c1088369047603dc8468f93065e3f2c0ec85b51a9208e4450863700c6126433684c481ef01240258cfd0092011c025823b0d8a031417a80e30bfa180421586331142153c1b48211071603dc1ca855306662b240f8800704be352217ac93d11de2aec1c38d1284771b141b48d990c3a08ea14fd10520dd08ee49e853b0ab246e43c08d0b1261012e023804b0417236c08a88d48097012c1058048846f32f42dc420b871a21542a783691ce241541ce8ffb20da2d241cc404b8096011c02486c5041623541c38e771a25082e28b893e822b15ec473404b9e9a01241b4824b00920e341b4839d008e0124105854f05ea14641c683691f8a05c40a0823b1ab218747fd8fc320da084c11b81fd03e204541f484ef17f22e0c0258b46822b071c1ca821d053e045211dc04705ea14648a385e10476460217ac3810a65082e02380490d8a082c7408cc7198614ec2ab877f195e236c8b58ead0cf624ba145c34903d9082e0238049198e1b14661853b1252155c32c877f0f0232bc65e820b0d221adc1458f65049e236a145c8ff1201082e024820b06d2092a105c0490d8a0da4145832f032632ac740834b229a08e4895863704150a2e0238049198e1b1466182f50a76155c3bf8caf038e0e5410e85530cd61a444948c350cb20a2c27d86770e3a0fa42f083390f2630e42d585d5183216b45f846919ab233141c288f48d071a6c64a42f580921b14023838d195619ac17a4659a2d621ec48f41bf8e9640bc78b8fbd037a13ec0018067037d176e01c83c88b733b345e44533870a245a272cd250fa50ce6023907505eb3514046892917890a7e1b4806505b22d242b9829e83e7177c0c041959dda26da028c2111a2206cc2da90db1931011e024805104220da42a981950c221e4411c804719fa3d34740832d216639140f9909305cf074419c4047832a012402886110f2202e4108836904720e2c67e8ac903b2011a0f9cd7903e6312a0cac04900a20e2c1088369032a33f47a68e81065a0a1488387eb05ea294c8448c310c1618d484b84e4850b35e417885da832b0124028838b04220da467e8195008e07647e58f9310f23522023ccfd071608441218369072a087419981c7092a35ec1a785b91b2630c429981f1114218cc32c8bcf17ee011c14282e70f6514ce1088d491efe18cc844449584220da46cc8d790c6607c411c419580a2012467e838b04220da47388ac90d8a065465581d91ffa3f2c8048f931a9218cc3008637030200fc45085cd1682106c8a98766832b1b142a7838b02e2050473880e315921d0c67e821106d20e542a980f7066619640ca86330c023524450842b04bf002c01f8511069e14cc737849509de097a32aca1f1492209451545fd84220da43f745db871608446e845b980c234da19cccfd04220da417a8ba1067201cc7ab8e731141097e1088243043a071c0f88f7f04be)) (q (ReplayFast.packedGroup 6 0x15f6746898c8aef27cc82389be88a7085c14443cf879e114a230c36d1f490f4665e86f91fb10f3e1e883cf08c217c22a8c5ef1041051606c81448a6703848388f00892b3c0419e8689068e0bf435042df8d1646820c6cf0101c20e4c67e8d791a622e8424a80670c5a37820aec67922d501560568055008e25fc47282df0502270a02ac519015a0b7c4e1835700aa13944da405580aa227c05682df13860d5c02a853306f614ec2a98951031a045c7c686f710ea057479481668a6702b416f89c30cca04dc4f04221909e0d6480282e504423b0a272c5510f3106363bf818d0f0d045e6578cb5187639fc08b8d1489ab0a4c19488a4898b33a43d78cb510c10b7e29d82df008e02b424cc97f1e7e239216fc05500a61b140568951070e14f44f086650ab246043c0867b197a26d478d8e811349029e4e288e1014e2732056c499008e02b416f84c5097314e425c42df8a2a25e41c082de898b14542be877c815b3d340564499815a153c21880548307060c37840ad893213144a680ad008e235414089448993020c08440ad8932015426284c90a76253428a89110ab219cc3bf8787195e1d0477690d5129625240568659128a09f44a144c992b6145409b894c898b1b1402a849912b614ec28a855917961e046fb89448933126426280470a7a14542ac87810df2182446c8d8b12f5131602a8499098a132429e84b88993132428a897b070e14f42a98559230222ec3bf867b12ee045c4bc44c9815a1bc404e85150a7a0e1c2ac91810f02458c07b44c58a7a12e424c8515070e14f402a855923021dfc3c08787197a1d042628d3f0a6621744c444c5870e14f42ac87870e821e0465e918101ee217433d89be89330154362853d093212e628a91b28933126424d89890fd20e2c29e8365067241cc65a89791ffe3cc473f86cb065225da24cc38b0a7a084486b8338885f0e3c6c3440d81b6037c00f43a58362335c73d4219a1ae0d0c6854117995e32d41c790d71ffe3c0c61d8219027219cc12b81bb031e20042bb862b1ede141c2828cdd09f6389426b40ad871e08441b886f1001202cc05680df003e045c0404389945a155a1a4ccd51f6618547dd8fcb0306037c3bd43398a2a0e92181d0d71da50b767aa8289820a041c01980c0849b40c400f423b9d3a3bb211ccd5d0bee02ac39b423389d61552115c53b1e9e1ae2105c3630bee182405586f70dfa1ac43978715045506fe1c2910c80ab06fc02a823b0d8a27820dfc055132601540df8f4d0a2e0e1429d85591ab61dfc3138caf1dda2bca0dfc05505ba2542077c4e7130501563b38055008e03bc0df853b047614542ac877f0f0232f479f8caf1dda2a1453d8f1b071229e419482931cfa3d3450141bf8672247a077c0ef00aa011c11d8e71018a1c740d6c98104ea239a077c05501de2c1c46a40ef8a2a1b8c105405584721d9c11d80ef00aa145429d85590f021be44a3838d0a9e39c406c81710b0601fc084809d097103be11d87670472015428a80ef09b20e148c08d5b0ce618743138bdf08ce254c2a78f4d1b96139412640ef8ab61dfc657823b0ece08e402a80f30a2a154c29d83851d5a1afc30e80ef035a309c12684ef1a4a06fc04185e1021213141198638835b08ec2a98c27049a13bc0df8cab071a1352077c55b0efe32bc7568781197a015428a8f4d1d020a2202ac0ef09b20c0c28a853d0ab21dfc6578cb51ffe3c0c09c867309a616143bf8caf196a3ffc09c8cc50c3a3cc406287b3020e1d2c206840700a903be18185150a7a15643bf8caf196a3cc466280c501de06b42288c1b1c4a309a077c5150a7a15643bf8caf1e0619cc65a8fff02723cc4062838706061e0444a86f9133a0d946fc83491ed203bc04e84c902050c0e29e85150bf909263058fc68473145412482390f2614ec1c285591ab61dfc313842e847309243b383030a2a126c11c81ac860708ec3b382490932156c3bf8caf0a2a0e146ac8ead0c3a0c0c26a838d0a9e415465581bd049913567a88a2a8607156c3bf8caf1d5a29042ad877f195e3ab43c08cbd09aa0e342a78e7120aa05c40a083030faa060c1b4824b00fa042226ac55b0efe32bc7568654893313541c3849889ab156c3bf8cb50cbe10be6578194849314547a6824909b21e4c29d83852302356c2ac86730c3a1dfc217847989d6253a217ccb51e623ffc09c84d31a66293a144ca1f1a2e2922124c28904923d342ad877f195e3ab44a94249851209242ad43039aba3c6c544428984763d3407987670f7a156c3c08cbd0df21d9c28a823b072a126c181832909aa18244ce853d22fa3b0c4ff8df9085e1ccc14484790c7e043c39887188607156c3c08cbd0ece08ec3e9853d0ab61e0437c877f195e08ec1c487670aa60e1c7818e7d10d219cc181874b09a63d5c1a484fb0a1614144ce917d1ed227fc3268d4721d11ef6196855b0f0232f43de87d389aa28641b38b5c8f7b1ecc2ad43498692156a3d9c32d0efe0e241ce83451cf90936616824d17ed1e4e2758990807700ec168477d8c1226023bcc385128d1d9e362823a859314e4164474389d6139c4e8472989ce265a38ec3851cc50b2628a855885770b2415d471b872a1de2389c38910b51bee1c8883282b3126c0ac4303860643e2378c37117e51b4e0238a908cdb016433646b7842239ea348c1f71cb5) (ReplayFast.packedGroup 6 0x1e64490847682231b0c55088ee82170dec2a4810b133a236c2908cd110ce262c4c6836d03260a4c19582d10c9a409c3d78cb51f6e2652085c1110a420d6413d8f971a2e3e0435786ad11ba23a42f7864d1721033e08780a70d86033c085812906f604341898327063a1c6c4a1896306da3d3411b888712dd04361bd801919ce1f2439d85ef013a3da408683371c8a2d32094c99d04ee25ca085c1290a420dec668810b0d62262c3e4809d0219042e2a4886706b214847cb820b0d5a19bc326811f02160c4c193871b0e16258a085c20b1bf202742908cd106f6042c08687f2825326744158973064e042a086c36d19fe0d648938ce70c461f241cb85ef0c9e02a439d823d0df216e4106866f05b61c7c08682910daa04a2067c6c3019e054c1ac852106f633fc0a2809d0e62402c3e486f70e0217bc1898caf0f723b54356864d1f0625240ac8838828b1b0c067815306f633fc1678cdf028a262a167d01f0a4617bc1898ce6828b0dec67f82cf0626148c4a4854d07220424082817100fa0512291c19319c61d4c70587cc859f0dec67f801919ce1ce42f78caf203e41044a481599e9a26aa0a9c37b133a256c1ab8153013a02cc3e488cf1ae1054e084810500fa036437d89e9137e15143138152819f1b0c0888521019e027439886f70df21c04657873b0f72217478140cf8a92219c2908cd1019e26344c5832b05260db40c9886b0ea5033e2908cd106b23e5c10586ad0d5e3e04337864d0bde047c80f87f31352033c65f89aa82232674415877d135e0db40c9810b06260c744df8293059e047c105866e8217148c1bd87c90152028400c8ec10e7232d465790410215029e0878111014e270c4bf815905022392053c58512f6056436180a68dc7441c3a6458582b21b0c37188d913120dec29090190b0a302c67f86f7128a0a0c189831d12ee32bc4ae89791daa06c445c84768dc71b0c1bd835502b21b8c76a8477050209f447788d71aba15b43dc88d50e821e6449046e38f7e32f46ae828111dd15b62b6873921aa1e6446e889911bd15b665a8caf1e0630ec33d81b111bd140e13e88d682b3140c4bf8e8d12a215244e1837b0d86278443389b50dc627740ac8f81224e15b43d746e38a92219c4da90c7134a09f444c89688a07140c4bd86c318e62732281ce8d0a06251429186c30b0a26222fbc6e307bd16162a4837b19a2219c4bb8979113225741939127110a260c39c873b0ee232bc76a89848a37182437b837b0ada3e62281ce8d0d8631cc1bd895b0c1202ac7cc86f30dee0c4c73f89be84eb1704134424f88be22b2088c111049e263c88888da849f091c4bd827511c1091e139827b11b1044608886ec82b336e44ed4111821e140c088852102b2263c4ba83590bee0dec35787af0f7232bc3a08ed50f3216147a6898c82b3091c4bd837702b226147a68db912f223044c1415986ee05644bc83910f1a3a2c173424784e635743d78caf1d5a2712088c11118e625d2088c5210e6625ec3f489451f2e33447c090271306033c4c2851b0ee21a4c85f40cf9f2e3e042a4835906ee19e476a8eb50f7e033c12782470e3e2ecc0888dba8e6709cc4a68d5d10ae1eba281c503021d1bb64e1897f04e6264a281c6c3139a2624139899c8417215c37b410f93be140c105810f0d8a27d437688ed0d1a334c4d646ed831a42b44ac410f93be266c3e989f50a42208c4f383650846189c2a2838501a73ab43df86f9197a1ccc0ad8ce91d463a9c08780d30dd9082e28189df130e082c3ec89ad0d1a23b436289f51d0226f43f3895900a61d9a3f3c363071641f46ae420b930e140c4cd820b12b20e343ec89ad195609c44b847d9930e277c3e989f50ca631a43db86e10c11082e4cd89870a06277c3e989f5041626b474089bd0fb23b72105c9870706083c10547d38d8a140a129c25305c9140e4e589df0a0623b43468fa913591ef677b854513cd15f687190d48a071b242be850313961bc404e87310dee1be465a873b0f7a256407080091fe600623dec3570f7a1e644de47bd982200222bec9870afa31cc4fa457d9396261c1aa850304861ef4070837b0fa626f43cc8739195e15f23e9cca913e218245a98ed48f7b272c4c3835512b20de43de89bd1fe643923dec959130e140c30486f7195e045c77489f08a07272c4cd83770f7a261c28189f506b233fc4d6836d13ce1ece3138ead0a8a33dc1cc87be8a07272c4cd83570a0626f43cc8739195e3ab44f3450393961ecc3de898706ae183c4cd87d3135a279c3138ead0a8a33dc3df83131fde1be4281852a8fa7272c863902a8f7b266c13989ca8f67266c3bd89588efb148c1bb8323218e43543e48ec10e7202a40508cb5195e042a3bdc57b13cd1d9e0ac89f08e6f0d746ca4119823243ca398c5232275042e7ff8f311e06042c067867b02791c662bd89c48e2b09ec47346fd8cf6310a34acc3119da30d434a8c388d6b0dc435a8f6f212d0fe663b8c8b07f22d9a0cbc371032d18566a082d917fd065e30a81968dc71b4435946cb84220e3c58846b9938e049c4d046b38b8a34cc13446b1931e0c9c4af46898d660c946d74659936e0c744e24087810e263a32ac0a50156236231fc1a9136918ae08586ec8c170c4c442457d80a615f22fece7f12a517c609c88128afb1614749857d137916164f88e8d1331))))) (q (q (q (ReplayFast.packedGroup 6 0x146445f8011134d091605b861102eb1d1409a4011874e05d4008805504890046008824587562662059c519026e2672008c3950aa600441b68611016e3af4059901f1ca21b241a6834b0426160c1229057228a409478c82491991004628c853b06f604dc4ce860d1ede3d344cb84e700211d56657884e8e7b32e4095811b1bf505d60ba83a68ddb18244c24193832604d232cc4d909c2319c0f1837788fa27ca17ac3950cb1004628c8357072a061c18e801084770c7411d42bd89c23d420bac6ed057a05d48a2805503c614648b5867905e905d615e86ed06ee14640ba42bd8e7a015415e805504e6446215ec51905791cf6376860d0dda3dbc28c873d1e9a078c15ec27305791cf628c83950a623d44008453184e603ba15ec14522d5092606e87d50c622f72014c00f1fe200a210ac53716f105d630780b3228a0dbc05b853119de04d475e8e510492407c77182450cb60af41628449069608541e38d190a1e198c2eb81e30e79040e3ea8103207e05d217ac05513ba0bd44f2473d999638f2104c36d0c223af4059834b042608221d3c73d11b61cf41d3910e875713841d5475389fe269a39ec27b0e791d363a691748e7b091c0238e29072a11dc1d5c53707550e9e1ca804708ee14dc28c873d074d1d363bf8581995e160239ec39509c211da399c0331b551cc627f89e28e3f45d4862877e8e37451c83a8e288e2b145c09b470b9e922a9a376c395057d08de11b87808caf3a4c6578338873f17941cf437d816e18443aa813485d70a3c1be90c305d509b675c8657024e09b20edc1db17511b565b280eb81d60fe21f8cb6713f20fc45b1404380860f12365c07f00f2007a35ac50d02e100ee1b880b70c3233d467781351d7a0d341a582131ca2011435a87e11c8a00ec08481051c9201e407846b586e23af410980b70c3233d4084810500ee03c2331d0f30cc6084c2c14663823a1f540ba40b381663ed201dc3710cc600ec7b742e985d20dc43078087016e1b1467a86b5203e272c4cd827712e11ad617480870c1e02dc1b88cf50d8a272c4f3899b21ee26b42a2862706a633da359c00901be1b2c0c1452f8a5e1ad226ec3b71ca10ba64c386c5139613741aa837b05d20dbc04390570c9a18347b789ed0a3e093c4f88f4d137a19ec3cc8739195e1ef226ec6c50d66272a127c54109ba117c76a824f0f7e10843b288a316ad1ace1b082e9010e18347b786c512b21acc4de86d50ef6266c44c81171fde207a36ac9ed13e213d426e8c268d67256433d90430f311ac641881068d0318d4134466f8d663502327c0db1ea915f682180188adb0dec3b144e991f242921bad0310c610ba63628987135a272c2be856d137a0a3c1ba835b21aa19ec274873905d203841c990c10e5d15f64e5856d137a15f44ac456d8d8a272c4c3856d04fa25c2324c27d04e62972309c0e10ea23c0473d813f042e007c03e81068adb15b44e545b9888e36b45c345ab870e16e22b6c56d03620d5c39e85aa8b7332d46578f311ffe031409c8f2d20420e922d5c9ad218e218c4f8889f12b11616318813c8a430e443a8816d0a4204122b6c9cb09d2261a2a8cdad088d03fe6d88def01fd148609f8630827b111c22483bf0852007a091c123027913a6139899a890b184c24243a5871e0e92255cd7d06210c6608f8ec0862b1a2c3938c30855f0c54157417f88be1374459417d82fa05fc39742518632094222bc649132a03244a343038a8219e4255876b1d450b461c38778859f150433c876d09550a4633c829080830db408f812b02be02740848d8300810a4633d89ba8433047c75242098a9e08220acc9b70d022792087c9bf0d0227ca043c0870d8e043a0a9c9d700e225ca0a2c6791309034e33c8998814f19e44f94087821e029c04380d31386054c47086c3139a27147be85450dee1c0465787b9054e33a40a289b082a71b0c4e685211d1a25340a989b11dba427c3df85b91341054e108838f0606051612c89a081a7034c0a288e506f61b0c4f089d919fe15144d28867136a40b41418968828b034c36189e11d1a25442a4814510ce05644da41298a4e124a086d0e71109034e069810d06f604a410c82cf0252034c086837b0432054c605421991ae0c9c67387c919fe17bc04e8e5311b904a6069810d043204a414882cf86f613a41bd89b70a8a40645fd90950ded0a461bd8211205a437c73d861d018a3ac467f89a68433152410c815910ce237c141896284331484870854906b2084466888670ada267c4db90150ebe16ac382410d8d8623bc1bd8c0b063a0c9c19189bf12e640b44d740d384221b0c74680d306f6086467f89490222250c193810c84331b0c74680d30a9205140ac8867021a0c9c4b141599a7e1ce4442815384b21c6a0a2c37b042243840888839110a1ce410c873a82230b3c612875e81a7256c069837b06ae438469f89730e720c9c1cb40d38dfa26fa043c10f014e021c4e189d90d8627841ac899306ee33fc4d2836d0f65021e087808701a5042e38c898e81a71b0c4e6898f070a0d9429087fd138a108c2a2862701a5033e1b28cd8810f043c05380cf06f6021c08586b11816236a085c10b08ae1c52085c27711ad021e1bd86c3021604444ce88db014a33fc605900b131615440434111822209ec094c35906f6235467f88dd03263da43df873b1daa) (q (ReplayFast.packedGroup 6 0x15426c9129008211e212fc0550d8a256c12f9129054a11e212fc6c50a32256c12f838522d6411433b86750c420e9a12fc53b0aae1e0465e86f90efe32bc8b3864d1ea23ab41698a2a848f25144ad889d12a9040e47984ff140d030e12380b30022040c28a895701862792081c24702062772127c3650a7a3d940f785571a36027a102c25f06260812123c10300a904ce1b281328207091c12780b305a211dc2418103070614f41aa835909ba229c26c865f09d61c2a26ec519070614f47b285f504e60354189820515490d5628c8383165203541398f6515563ccc11dc61109b9040e28c83830a7a14c41ac8103115208ea081c5190a62040c1aa453187062cac59484e70c01120e413851902c615ec11d43998af627a2123c2d1049e02cc0088553048e1b221aac53d0a323cd42ab827301aa1e045538d6715450b9e28b851313dd091e4138247007614642988f3501aa0b9a123c047048d0b46127871901650af61a583431d7a1b4a127c0b30022093c23b8a3704ee09cc4fe81931411093e127894d057a0b4430880b7203e33047f882558212041402c8088849f09544a6824f06da084c369424fa252093c4aa83550aae14e44a943558f0232f47c082731419084e75e80b704260d460828ebf0211095612a82bd00760b461398944857b011c89242558c1a3dbc51a8ac50a2641143138a32849f145c2898a4a82c70e0c0b1423b89ce2c8a11bc3790a3214f42738c011e6a097c0f78781009e0c7437c802a840b0db411b8bee815702ac37941b7840a45d2091c4e10dbd040e1b683790a7a145c2ab825f07321e0204fc04f0c56056a015c36122ca027c0ad802b024503de1bc80f68167262c00880b3128e14f428c82d10e3e266402a86c5133a0d94462899704763d440f78c3f107a2632059c0110206263c0598055049d02ce4c781b7016508ee26c847d0f2506de4c7836f0076183482b8f6f0c9a0dec3948947132e25d429e851306aa08ec6ac8c3f1e6a07bc0c3898d0c3a19cc0628139222e0c4c18689950c7206dc00985e10e21093e4cc894713260de4125c5150e3d040e008898f128e362c46d40418a5a0edc23390751e72120c32e8029862e223a008c0290022262c3628e81008201543328999057a2632020c6c51d0226544ce898d0a2e3bb41b287bf0f8a233437c8cbd0eae265c7098ec3008219342f78103132100460148011131d00a6127862500520954125835083fb07f41be424b871a0da41ce8055049607f609a81fd1db10956014825506a305744d54255849e1894362838d0052153c02a8f4d1ce205c482a80d90282160c318810900fa3ef401c824b0666111c1a885190bde18dc12a8a611d5a1efc65e86af151e09c45324625805200444d045b39e82269a249c15d0da5093e014824e89231c7c4d543a189c219e42d942558dd637bc35d424f8ea6237210dc21b0f0108ce2ee8fe8843714b437c8cbd13fe37e47098ec3023e027432685ef0892143c2968b75092d08664e689c7102a25ea104c67915d906b6318810882bb14643a240f78a321c7a014c15d0a3200440d680290a721b1475687c10f8a1b743ab8041138208641c2836f104e415c306911b138e193412789c91e9a08244d880f712f609c435286a312ca0c4c2e88083144e124431c4029835a057400885390a3200a44e683651d5a1efc3e286f9197a1d5c75086af0d5a271c2f7864d00822704081821980aa45cc4e441038a5a3ee41db8ff10a1e086424b40418a7208ca014c5390a323ab43e2875700520154020917313e5010602a8367071a0e747408ead0f8a1d5c3df8cbd0df232ac28c83650d5e1ab42f7864d02063ecc106821b018a3f14285850504aa01040f142558a721552020c51909b20104249421b9d5a1f0c38b8627070a1c7412a863f12d1040e75687c50eae1efc65e85390aaa015488c8d5d09c22772014c367071a3ab41ce83131d021f043958cab005225cc4df867b04e20e844c48139016e184477181708053189c75687c70f7e32f43e187171d021f143ab8385071a32ac1b385390a320d9435786ad0bde1934081802907d2155426c8c670e7a1892081c3650392086c0d4827102063af405b820d0c8b1ec4082421b9d4226e2081cea3130500a61b3838d073a0c4c6558e81070a00a410d897d20ea040a10dc20f0e6a0a3410d8fb904e2259a081c98512ba25f44bc86c10c8a3ee2014ce81071a32ac05b8611041233047718029020506b600881ad0d8a27120d6c71b03591cc674989b08e37057400889c50a320e341b38cab13d225ac1b28e81073a06544db83130f7e1f04466867b035232f439589e305da1abc29681390bde386c65c80dd0b091c2e23e8b188c4b39c43b087d482bb00440ae862509fe1b1447046258a721464312805509fe3ab43e287571c521552312c5390a3213fc75687bf0f8a32f43ab88ef06ca1ab43268ea111d21c6c2aa415d82ba06b602a85190e8a27920aec519002214ec0ae860d0d8a3dbc499911b1e8645ac54986790da50576216815d0c4a1b4c0d6462589b2137c26d88e713d21cc423e89ce82bb0e1428c8d5922d61884312815d0da6239c29d85190aae1e0465e86f91e861c2c1b286ad0c7a0e9a0aec51902b90e9e29d85190aae1e0465e8d5906ca21dc35688c717d500461d3801113151d16270815c874f) (ReplayFast.packedGroup 6 0x10436280550186011c087895713ba261405589ba81ef010402382de808303dc08988270cb203dc26c81130082209c08b851909d6270409b89d6822f044c41380f709c2094c02380f709c205ec27582a1003a0e2c1b38113104e14b426c84670082275c08b89b3052622644218c3d07a1045e28b880508ea0a8408b801c82f70b444ab411381ee05ec88d811305ce139c09b89ee82f703dc089804722520a8400e838b06ce0b9c29e84e7102e27bc08b84d5046d045e1b2867b20e636fc75a86f7013d044e3a182a1003a0dbc82b860d0392196c2da860320b6063a07bc55301ee209c364811301ee045c28c83290542007429e8388822f1464413847505420e1c7a887f9049e26fa089c0f7104e011c4ad85170a763d4415f855712960d9c3c082930652137207bc0f7022e0a8400e8243008e0b9c123853b0aae1e041c38cbd1ab230fc0f78f650b62029c0a2836310ee1ab446385f30b1618f42b287890f3a18a42278e35022612947518720822f126c07b82e7008e0a8400e82470a7a155c3c08cbd022e0864173853d0aae1dfc65a8fff1e62013c1c387810df20d5c0c3833f062639fc0bd4237937e26e44578978822f03dc28c8047022e14f42ab87810df21dfc6578cb509363ffc7988f030272013c33988951ea205ee4dc87f9005625e208bc95b0aea255207bc2a1003a0dbc36290570392196c2da8603031e045c061855309ea011c150801d08f602fc0dd8bf902f603dc4c2823713d502fe0a8868b021e2f4461889bb05c602fa061c047129a27241c380c2822f0dbc82b82a1003a196c0e485b50c06063c3628047022e11ec2fa80c50a323cd223dc0470542007428c8f511cc200bc4a5867306260e3c30341178aa6253429d89c7138a14647188f51070e3cec3bf89b1022e23820dcc38f0372185a217c1bb0c2d0afe35482be815b015405689dc86ef0ddc4e4437f86f20dfc4d843b1821e1a2c44589ba85bf146429d85570efe1e0465786f905163ba415cc0550dda2772145c9510c12251204dc21701b610a4057809a83b31b2c083810901be18c20e9c631088d07262b38569090906ce6bd910880db01dc0d9806c82db42743c0416b876e105a0a3c05506a904c62208104825b141c76d412b81c20e4c812814702821f8c31885e481cb02148809036817f00bc4e4404781ca011c150801d0256096409680e10a6e02fa096c2a1003a04ac2a98e8104b2039402385370d920dbc2178217051202fe05f84990caa2e02095c047021f126c16f40e58262154c0728e81021d0396098855301ca043e41386c881cb04c429682a1003a2e7c023853709360e4c3628e4d0d1630c408780e101ca04ac0968c670bee307425384a317a205ac23d84210a3238d2096c3b71e9641ac6208e1682570a8400e81310d8a39341c9810f01c22e7c023849b0aa613e4095906b22061ad46b0412b808e126c2a984f909b20a8400e81310d8a39341c9810f01ca038c0708b9f0a6e05b46d585ff225e3fc465c85190c6e04ac2ab82570efe07b4657812c82db04c4023849b0aa613e41db83e9054200741c9868b188a10b401087df02e2074431b8317083616a469381ed18520ec4609410f808e126c3458c310a5a0a8400e8b9f072605cc0b6850b0a1a1f7c0e4810700b6353404483b720fe3ee424b84d90bde19347c48781197a1aac08741c989363efc3ef852d0a6e154c88180bb01ea38a428c85570efe32bc09681c91ac213e20e4cc3d17a904c6023849b0aa613d4469412d9d262422095c36718ae1c4c3ef4047808e1634150801d0d8a2a440708431031a3a0429a8519108a0d541298557020a1d1c3c040478b1a0a8400e8e4d00aa011c2a782a1003a17e407180e5025616340298393011605c4071852d08ea0d9c1c982a10b061a840968539077e348c25e82b9058a0d3c12b8b4503a6304c60d8be907de04c2023c2a1003a163472682a1003a163402a8053008e17e407786c50aa6072440e8f4d00a6309c07281d90c6e175c2078415088e37847e7883a83b303941b383930d420a2c61481e104ae07645f4412b89de420429c812a8393156c3c08cbd039104ae095801e8bf339c42c6c2a1003a16342fc805513ba272428a837b01c246048a4867b0c3a26ec1d48f2d130a09f44b745f9854200742c680e10aa61b242fac36f0c1a415c330865b0b6a180c13486390b82063a2f2c21719f516362c6847681df331c0778f4117bd16362a982a1003a2b243648055054200742a9836f0c1a209c82b86610cb616d4301818f0bea16343a183bb1e7116362a980550c1a0a8400e882706de415c330865b0b6a180c300818e876b16342f283b50bf1180661385f5a0b613ea29cc4671a5d14c64a689551112256a22bc4571ced1376764895a89070554036401d803a057405943a796a6027a1bbd0471361030e06189c7104e092c4e140c38a261c7a056d0471369007605680110166030c29d86c512ae0e0c00e89dd067232d465781651e063b7409c8673112a26ea1aac9dd06aa261200ec25300390d5663989f284a7154c26c890b06ee319a056c253085a02b212fc7812145094e05980c304be01543628253003a0e642bd82a505a713ac4e742538d8a0b4c00ec519070614f47b2855701aa1dfc1cc801d208a0d9412989b685a715ec5ef425f818602cc008825e85a3))) (q (q (ReplayFast.packedGroup 6 0x3e340b180470a760d4c09b89e507660b4a0b1c2bd02c61fec4f44163816e18446a8850f19823b8c11d848d02ee319c1a68662826f189c439403b803a004408a90c70075045e08a85190a76007400880b31f1a21bc7568bde822b271428c87fa81a30e140008055049623aa059c353070a1dfc3c087870df21d048b880d1072d011e139898880771b4c46c827311c1007600e8947003a14643fd8952803b011c00e803b01661fb408a403b803a02cc29e804700022674362803b131e015e1298974803b011c02b857b003a269c408811581ee0c6a02bc04700ae03dc2bd851900020e644f286c507661c644e784eb02c5015e00e857b13c6269c10590a4808f011c4a380470a76235402b86d31e7e2512081c2291291015e1d0804700ae1b144ad4057808e235427f849314660a04081404780ae045408b81370a2e011a09bc5190e062b3208bc115003a045a08ac11511b5045e7428705197a015c2bd89a71e360e6202bc0570d8a236c6c5898e80af08e408b81370d8a01041c1847700aa0ecc2bd80571d0a1c1465a86f90e72097c13982ac84bf3d2412f428b938213ac10d4057870614648a380571ec9092e12588e4822f146408b86d2847308e41458519008d0a2e27f8bdf0a32447211cc3870a32331c22b8f64808f0e1c02389948453434c4aa421b9e8625ea10cc9891e8227a210ac21106d20dcc3c841fd840a27ba0dbc3170891030e06188dc832f1be45f2418380b6053a0aec38d1ce9051e05b861906e233d207dc0e10a4103de02080f70d8a146407d89af06ca010429b849b0002154c0a340fb8952057407b86c50a32138438f91751ea20e1c3bf80fb12b632bc85a849482bb12a407b86c50a321d144ce4147918a45d410d89a881ef010407b83ab13410466870835a8217042c4a640f781ee431c114894c81f712a44df40f78002126c07b80e10a420ec207bc49b02ba0762055c0b70c2207f4721406d870a42a2004c4a913d1000607b800100120154055806d133227cc856835480db0024055805500d903de3628000815708a4004406d86ee1c1c4f2400180da000402089a500aa431c4ee40018a2a00241c3804100aa12440048387000101b600489c30a2a06dc1c44009815601044a4805512ae01b43628008815700240a380090d8a109407b406d8952256a004c009129a17544a3805512ae2544036828b0df21e040558f8880db01044a4837b0432252c359895b019a0b244a940098a32010402a80fb001226844d289ab00da25dc30485810ded01b61d4861d22910026004823900aa085428c85590f021be486382b88013010402a83a9042a1874004806d13861ff41c489c5139a0b2421183390f023d643ac86f9197a118c1e7406d8a324522004c39301c208441328d27047e002442481190de200f414f819700da230c14e818281f703ec07b4239938625ec25c89c484572664254899c81f7015410a85190ab21e1c3a081d901f643544e441d99332431c4c740fb8a3203ea0a3c6c5031a01040a389af134a269c11c8976828f063402a8f0101c2051c7df8288828f1b140c68147092a184c30e848503b225a4270832508c9076611581d91ab908ae19f8055014e1384115448580aa085419f86db131104661088009023111ee06e8e1b00b6041a232cf1113c1109628c8055042a109407d89e5002e27ca07dc4e1070a015410a85550efe32bc07d8e2f0d79109602a899d0db6266207bc01d00222522068c2a3084903361ae87811f5e1e1a054cce50031023e066808e81430d9407b40018dfa146438f83570a760c8c86a90631d82187c88f8739014202a4090804f1bce05f400040cd889e0344066875d0dae12943208464884b0e1443843d18c1e14ba1d3c5670ad236921adc611026a0d6c05b8e52821b1494086438980aa272209ec52d02790dfe296858484db0d74136432980060ca2157c353055d01b606f806c86ef01544ee436f8a823c7a075c4d901d50d6e1be819e86931d0c847433f8cca021a00ec2a100390a7e1a6829e8653001c417431ba13e1312173c35d0a26049c0b6c53d02da155a171c59b0cd10b7e2f38629084a1e82156c2ad15110b46863847684a71464129425f94fa15ec54942538ab21e043c387410df244ec650835b06f61eb48c142478b92375211bcbfd0f7d08ce2b3823284333a4c65287da840b429437c825e83df3d3423b41d9a1fe1eba080c0b500fe04020e4c56f0bd9063e04d81d8830f340c750417b8f4e459a09bc519022f0e0c38f41138f5e1edc65a86e102ca044665a816702fa027a086c3650df232f4819815a81ef36fc75a83a71e0502fe1ab861e815b121c17740478192344a020c0410542007412c80c300820a8400e804704220db475e8055017e03dc089837f06ee15dc0568111021902b605f80c300820a8400e821106da3af402a8047022615dc07b837706fe02b429d89bb0672429c102410d86da411c4b7831b0219044e02a853b12a2255c32b894a817f03dc02082a1003a030c10880470aa605dc02a914509ea078c05f40f780820a8400e80c306da084402380f71d7a043c02a8957215a27ca07bd08d07160db4108834881870104150801d04b2010408786d2815701542708956808303dc2708041028e010402a80f72232011c150801d0d8a030c05584e100aa255c28d89dc8157) (ReplayFast.packedGroup 6 0x3f32152c00112b10a8e0008986853f0004541428f8002285a145c0011335097e0008ab684a70004568424f80022bba125c00113d908ee0008afc84730004589423780022c6a115c001145d08a60008a22843f000451c421b8002272a10cc001151908560008ae2841700044d6420580022b9a0fec00115b5078e0008ae883b3000441141bf800227c20cbc0011379065600089f4830b00044ea417d8002282a0bdc001152d05de0008aa882db00044b841638002298a0a3c00114a904de0008a6c8267000453b412b800229d2092c0011649048e0008af882430004476411780022af208ac00113cd044e0008a46821f0d844484103870e15243b887bf0e0a3c0c0b286730be103ee07186fa81ef023404084f681df0dec40740878002021a075c4f10a963b9a068c56f04d5018e0318b7c819f000434640cd80020c52063c7cb044a089c5c540918a8214944278c73196a32bc7ff8f311e06331433f84a50eba024422782de8187220467440b380ca38b2052cbbf075a30c2051c529088902861bc8f6a811f023c51086511449023e329858680ab0154341869b18da1a6464e40558c9a1ddc34d8c970d3e31ba027c51d02f501060008fd4805f1b540758c7507f100ae0008a9720f624da00ec00114cd006e82886ac8023000406480c715950026393800180820024008801b0002014c01740018a76023c1b2851900221fcc4a483870002044c05083a3049d000600d8011129214ec28c8009000203dc79e8055003a25dc3f9808f06ca0e2c0998f311ffe1564027877f20e600aa047c0550d8a00444d740558012004400d80f700aa26844d58357113e13944cf405580aa006c008853b0a3225244d08f3d1bf2027408280c522450156004801b0002004429d8519135e26840a3860d06ae25dc79e901b0b7100be07b89aa803b02dc3fa401b8036007400885b312ed007600e80110da600bc05284d909b6137c06189a91346214423e89a4805f004400e86c5135d0076008801d003626841408976803b146400886d30e9a268200dc0c30023006c00e8011005e14ec00084d90a5a146402a8467019e456202ac00109b22c02017c01d0022434c004801b03c6205c07b80530636040a008c01d0022006c00080f706ba146407984d90012090c4f9853b03fa11d40178be522e2047c0928121065204ac4ad8559011e1dfa017c53b0a323cf200ec0110036007410284e109d61b4c36f802f00aa0a943299147169625f202ac21911dd00be0fe88e92142260a00ec05502450046362801106a6028c29d883923061cfc3ab84548023004400d80a3005e0d4c29d86a9001220e4198918319ee1cec37c810f0da611dc00e860d181a03bc1d9914701662b2406640b388ea10b401083bf076a300a017c53b005e006a051c0d1016614640518001001214ec00d84d901ee183407d8f3d17ca45c404e811f020a0ca4040840c81f7146426c8c670dea0c640c240d18146006c04680010012154c0f183490102063a059c0a30023006c88d84e1000200444e440a38036028c05984e108ee01547a683b3228e03366c584788167331c0f18d8b1e9a44a2051c53b005f13841c4911b0da611dc1d9828b11c1006e004801b0146033429d851906ba155c3bf8781197a00bc0688381051e3564397861d041a0cf405940d1929603dc02989ba805f1b1428c80a31ea226c441c802e819b006c079853d0012090c28c835d05ce05b42ab812502421dfc3c0808f032d028e05180090486006c079853b0a320d742ab877f0f021be45f290a522e20494090808f197a000407d80b39a2e256a051c6c50012090c00d80f30a7614641ae85570efe1e0437c8be5214a45c40928121011e1e1c3a080a301ee227c4e486f5005d028e86a894c811f32bc65a83871e623ffc6628f0302fa023a023c0b70f21006e00d80470a7614642ab8781197a345c29d85190aae1dfc65788ef137e3d0c74986d31311011e00d80a3008d029600486d306d22dcc7c440a38a3202cc28c8009071e14ec2ab877f0f0232bc37c8be511de027405180a51312278436982150eea06ec5a840b38a763aa2023c009003614ec28c8557008e0dec0178e61019a356418983210ce618747918972808f146429d85570f0232f400d8d171399006e362853b008e14642ab87870e8202cc00d821a8167146429d85570f021be48b88be50eae0d7446c88e106f600bc151821f0681011e29d80470011015e1c7821106d21e441a780b901620a642ff8589003d011e28c85570f021be45f2809d0de1007636982b880370a0486a8976802313ac1d989c08013002400e8011016626544cc8055008e1b144ce90d3132e0a9400d8990808f002429d801d0022263c02b80090166266402a8047003a153c00882a1057a18443d480d108ce0afc4ce848d0cc60d340bb40d1801200740088205132d011e00480b3131e011c36991108167002400e8011093602cc362822a8167007424d800903b20042023c00911b500ee388863880130074008803b008e13fc36289e901e60024369865316962602023c01d0022011c05980f7046e3ab44f28f4d032902ce01d801d0022011c07b800105421b1405589e913e626247568f4d0f7e06fc4df40478a321fec473403b807613fc13d89c48077045438a801d00220454068853b022e00ec07b85190166)) (q (ReplayFast.packedGroup 6 0x4c41ca894f1e9a26cc8c49087139d040e09889d7030a021c08189d1048a1bf40888f8112fa26cc189811b0f5e39fc88b413193ae274c1bd8ed50f8e1d043df8cbd0df232bc354849b02623b0c85489670bde268c292835906f60e5c427815b062625f408f852a829b0c9c00c8739029a34fc4d9414d93660844230894e82973e8485e8fac82630c9c1ca837b024e11dc58e8359072e1ce46578131147a04461ac837b072e1ce42a4861f0e761be4893852519fe0442098c2371d1a2afc7568b18824f19e42a083271035046e1ca9189199e22644c8857b139d03061058127049502f624f8c2280cf052c377811b083a04c403384c71dce021a033c2fd0dde052c08d841d0262130c263841f00ce07dc69c80bd0776378c06081410b0617fc2f240c185fa019c6f0814d099235ec07a8120817b052c17e80670182069c6e1814d002a02f20d3c12102961bbc08d813103ee0bf40338d3915920bdc89740c18296042409886ef0296046c20e84c703ee0bf40338d3905ee10c437782fd00ce34dc0a68015018208440838e3b04ba0d3c11a86388237052c377811b1a660e8a05ec121017a44ba08dcd3303ee0bf40338d390262046c0d380530431069e098811b0a9e069c1cc84cc834f069c09c83130ce60904176872b0f820e0481189ce84830bf44d9411b85fa019c09881a70272046c3398241145241247ff424186260bb439687091ffe253a0fbc14b02621bbc17e8067211617342e583a30236153c26685070a9e158c0c2411b829a046c266854b0309052e09882fd00ce07dc3488e6d029620fc2a5854f20a63d9c6e18d371a6a371472e8333066a0b4c00a856703ee0e2c1b38cd5069e37fc12b912d22560edc144414b85fa019c0fb81310d22046c0a6825305fa019c08d814d0262119c0fb8e6d0ace1a4412086ef029639742c182e701360f22129c053011508fe33586948263349c3778131083a08fc17e8af1109504c637782fd00ce07dc81f903b0d22054484c85c70f9e1e0c1d48e8d082e0b4c31c81310c3508fe37782fd07d20e8c0fb87ce802f094c00b8122843308640cb423b81ae1aa4364421982420c6433d8381022a151435e87bf197a33a406b42158c9a3c32102c38b0a650626067812081af035c0ca80dd819e021c362821b032e082c140827b05460a2c677823f0c9a062406e41fb86ba0d5c0fe402b81e600aa071c67b0475037615787230fb50046008828f0196044a06bc19500830b4c090402b808200aa039c54f01ba40a2030c34d20ed012602483451de501260d8832d00e60e3c0fd830900c233f47408ef3068e099c31a80d70092081c1f3801501c636b47ee814e83f70cb47c841eba2561a520f1c07d0671070e2b5870c81ff1b1c039c0731d02082a039c0db054a01cc3398f030f7e32f467480fe81b7036c039838b042a42e4780830516f5036e19681b100e63a041c5839d19fa37941a38e7b1e0e036c06bc5c30c6a081c06b81a519f237a20c5c20b064a05b207fc2d3032901ce36382d3032a03fc03980c503c60854740838f069a095c1888205041501ce0f1839b071e0bcc03940df9f72021a039c1e307360e3c06f807304cd037e0c580ff01be0e3c130863306220a640afc37f010d03fe0f182851d02078c19680ff031608641d682f103d60e3c1cd815f05ba0e6c0e1810682bf0eb42928365071e0414083809d016a18c4044846b076e376408e811f02be1c043dc8ec31c261fc42f7864d03f60a6c2d384b50c7108661968e8105fa35e413480ff0c6a35b40b6421581c208540c6852108a508561c780e11c360bf45bd418b9d021aa40f1832d06260e3c1cd86c7057e384c3da872502da082c125826d0562062c1468d69054506760ce8db1006e04220f5c1e31d023c4c06f83ac83c71a841b581e30d8e06520f1c6c703d61a841a3833d071e0d141858e95018a078c102c13919d21ebc65a81690549078e36381eb0d420d1c74a80c5071e0d141858139067a0dac67e880b0c9e3a040f18229043205a43828709197a1f147098ec31aba3c0c7748693057e17bc10a82050896031c05a8cf883d70e3c74086a1068a0da418481b104c21b1c0b680ff0c6a463c5f681eb17cd0eb61c784aa875716fc79541f38bb207ca0e5c1c70395079e67f820a83b727fc4e641cf839e2ccc5d781cd1755073e0ed8b31039e2cba0edc1e703b50e8e1f889f907fa0fcc64143a1881634721ccc5070e910e264fd8a590af629a21c1c61711910b5e16b829306690de66dc882d078d0dde3b48c6086e71d2c8b7841c86e31f546da436f8a12371a1aac52915fe3b9a18dd19b06350d4e3d787b7196a1b847d58f2922750c8e1918ed486831dcc37f433f86ca1494329801a867300fc08443298ca214748bc43238ee60dba15ecfb90a1a19c212fc22b01aa097a15cc21b0646082c19082d3032a021c15c82bd06260ca41518339054a213c19f8e7f05150cfe15c832104360b4c0ca8313010e0c8c105832904e60a8a19cc08705a6065419482a3109e32bc19c827305150ce61bd889f1daa06fa194c0b70a450c8610d812106460c66067820a83a70c5c0e94175816e05d218ac0b70c22111a174c41300720f1a173c1f703a90b7e1c78685085d0006000864885a7000417442c980023f9a15fc00115c90af60008ff2857300047f742ad8002) (ReplayFast.packedGroup 6 0x9fc4b2402b80560c8c043806312ca0a044ae81b5173e25cc869896080c7018c1918087063a0a0c13f897b0c222e7c3d480fa80c705b4141821a805700ac141821b00560a0c4e3832302660844095802b05060c741c880f3010e18445cf8091066e1ea44d08477040a0c94329806305623c3a031c0f321f603cc3cb80631b1a03e2099c02b04fe0a0c4bd412b80560a0c36189cc80570cb401586c312e500ae1968323005604ac099821107a10cb6191808712ca0a044ae837b173e33fc4b0409189da11f40484327864e0cb425084a717690cb65cd8b98864f2edc5dd849f17390c8e88a896504f2263a18fc14d180d0c760a68335180d03be0778a00863330c460486990d2e30ca0bfc17f04710c2e63f8c8905362db215dcc290576304a182c1f7183502ee10b821101750c0e32386868543000c1e341679a3a1b4408341618cfa058462f84a718d5058624f8376815705841c382a1015633fc1814161810e05841828167134e15ec08c898a82cf021c1c38549016e0c2c784816686171c1465a8eaf0e72182a0b0c087016e058405581051d020314827830a82c30584043810b134208441b68ebc815702ac0434305810e02dc182430b810e267c1b689b70af626341088ebc860b15241ca8867133e0444189852302990c0e11089cd19d2434c3d789c7195e0c0c27689c91dd241044a68009131d0c0e0438221139a1ff4792831b12990bf64b6896f128634144b942f78afe45745d242f39c82389c7b88d1e84bf01c40b6412384be048a178c1f719010bb62038e4a85d311fc24042e1826230c205ecc35017a2f4a16ecc130566309a169c5271dad0b467a682d080eb0fa403a42bf87d20f52028c40100a10aee1fd805085670fdc028407180e20142158c4e300a10abe1fa8050853f0fcc028429b87de014214cc3ed00a10a361f58050850b0ff4028425d8ba60142102cd3d0409006e28e801a84af0c74843423186f60c8a07dc0fb1ea5086610c9134843b03f439941f58d8608620f8c59705d1027e1b2809e838b15242d5419984fa09dc4ba41439a3a45dc017400180020a7c13b8146818f0acc66240a5843a15440634093814a4662035c45900a1011602282850b9a22d403581070241011602281f5012609840a1863880d71694022806b0b9a34ac0c2cd9706f1050e2e68dd5051a16b421e809304ae097414280450b4a173415881850a160a640a181a5046206620a1c29505763c62049c28d0b5a0a1472381f1008a34cc2e685a51a4a050c14d8093086e37f426081c50a9e38dc2888d4f03490716146809301da10d472384c91a65024e2d28e471a660a1414685ad02860a6c20185cd1baa34942e68093025a3b8c22484d1084e110a049c06b01260714078429b8a5210fc14d41439a4a173415781431ba90abe022828d0b5a0a146998e470b9a01ac00f8093055e38346ea82b18986131c17742af8a520a6e2648120853301ac00f840d013204841448510851b34cc1db8086850b173445a912f01e601142e6806b0b4a0a14049801f051a3f3c14c8de30d9a34aa14cc46f08e202cc54a428d81e63632144c5cd00d6152c69542858b9a22d4625414f80fa01dc00f405b80b640fc3d1814e84db10341344265979a014212dc007001e0222129c41911360142120c5cd0b82046a11acc0500a1088e00a800f01e1088636182d2805f00bc20f805084330b4c0c442158b3a35d2102cd271baa09920fbc3cd00a1015e308805680770c3c01d41d783ae0f820f9c67911d5075e716905b1a55069e31685d91eb906360c68b8d044a2e4a0c6c223044e31220c2c2e1062d05ce0048218829b075c193831f1361038620e83a300a1036e17787aa80a701a471640099d1a3c040298139029a036c004868b01ae038427a8c8f12160d94181824a81c3038408381a706263a340a680db01ae014c070868b001206341c981730a163c046a68fbf030a0a2483f83b709b208548d541a79d1a053406d805301c21a2c0048393073a0d1c10281070106061602884f91e5e323a0a6ce8d05a61b220a4d1951fa2046e20d8b4100a1040e2578501095902460a48ca9099e10cc6e5401b8ca2006a028c09100a22702048c6c70309014611a814d02060dec0288091122624ec2a287550d7902460a6828112f9014604881a70ce608d408d814d153e0dec0c283950a4a0a0454e8a05019241946ed8cb30e0a32d454d861d0df232f439c852900a23b0c709825b013a17bc3268283150e11240968fe10c72294421381f28123069c3398235029a040c1bd8185072a244c49d88fd0a8a09cc48d8525109e02441108cb5195e11dc4d98f311ffe1afc2a580c5089e04e430e8ce10eba34cc22e41a783ee040c0a6891304e6069c48d41f7829a0a0413d8a7f034f0e4c0c2854d02060e540b8867b0cf226cc0a48476829b07dc0d3811b04822b841298a3f04f62b0437e89b3029a40b45384253823609040fb8ae1034e09ec1418ac114e20e4c19d4241848226cc292835902060dec0c28395063a219c3118ec1224e421c2a0864d023e11dc65f8b16848309040d3828312cd090611b8241199e0062120c10306f606141ca87390e7632bc65e8ed51c2611dc3b88ade846f0cac45e42358236275a0fbc11b2176275a0d3c10311c504c633c84768207040c08dc6c30309040e4eb83590206)))) (q (q (q (ReplayFast.packedGroup 6 0x7f67138000825304a400041fb857a00020f7c3710001079e1aa8000830b061400041d9873200020e2c36f000106fe79280008147028c00041bd8df600020cecee70001065e4168000832b2234000418ba32200020c4cdb5000105fe6dc800082fb363c00041778ce200020b1cd1f000105862a5800082bf157c000415d89da00020a3c4f30001050627880008247149c00041218d86000208bc54d0001045636380008227158c000410f8ac20002080c529000103fe60d828d182503ee1d080b38166041a071c5bf1a660b6413440ad815a3b8206ed19d0001036603188d90a06238206bc0010a96172c2e684d6819f017c71640cd88ee0544345816080831e5c0004017821202dc7e8401180ba1e12000c0170476035c00080110456044c74787bf0df232f467482291bf202740668117002e0044000822b022619ec14786270081033600080cf02f901066188e091859004600b80d70022082c06e81148023005c11d80d706ca010415180cf0f7e1c140668cc51e6230ec1c5861d018a09ac10680110bde3b0c3d782e5032d004600881210d6218e2067c5250df232f442340cd8a921efc3828f31054e00040914041802e035c043823b06ce00440908001215a084a00bc0010022005c152812101fe0a2c2bd811480173a2408740018022048407d800b0002051c23d80cd0c6e05740a0815e8003051c00580010022048407d80cd09de05747388141097a1f540ad8046803b056c89b400b8022048407d80cd00e6002c0a3815d1ce2050406c86cb019d002e27d800182c600041a48c26800300040b180110242051c07d80cd1ce2036423d815d0282007c0ad86cb083204241f3800b18620ba4071400182c603ec0088121028e0004066815d028239c4080832f001211ec0de8041058a343c8958c31003a35b43d286370492021a0b1c0110242051c07d8001019a39c406c847b02ba050400f8539010d056e01c8338828f040407d833504320002087cd251f7a0382080c00116b2005e00880410d910006008812101f6005c23d8001019a0574738814101b2053c067c1ad010d005e00b8011008203ec0908009055a043a00bc011024203ec06b852500120a2c127825103f90006008812100020df40434001802204840048001002204840ce80fb001211ec0de80d7051603340c58333002e05745fa8139028e058c00e82ea8023033c1058011054a045407d80d701bb3a440cb4011802206540ec80cf0636082a008c08701e61b1406e81f50642086c008820b21aa040413d873908ee0a2c1d981c5066e097a0abc0651a8504962ce85da823318e41d6862e822f0da4108908d0716336a087c1e703290406863820a81f73d3407d82b90436224c0df40fb9e9a006a054c6c3010e02a427883b10186006c27980fb13d627244ab89f30a3e15241a98ea081f7021c278801b01520ec406184f30a6203ec05b8611023209fc1a840fb89e613c400d8531010e2bd40628101144e041c17e84150cf230c40e181a11ada2fa4701918e81870e443a8852110b2036409f86cb035902a627884f3003611dc36183b10152030c2a6839102e204e407d810f138e27bc1408983046e00aa087c231059e2732061c01b08ee14c433c80c3138e27bc61b88e88187006c23b83b10a6219e457a8c310386348422b889901822734477828312e503063288c2e815313cc26c86c30936006c05489c713de030c4d440a98936006c22f80a91342273435c8864815322242b689ae8023062410580c1015200440bf81ee818302a416880108153065c06b821b06be1a7412b81248023048406786c902420c8435480d703f603040468bbd066e045c15280a9021e056c0ab84fd0a3e02740bb86f10022006208bc1fd0472087c85285490dee32d40e29003022d0a6605983ab1ba9097e090808b04be2cfa13fc5291c1909e621f837484e3009c0ef8074847b08f4609420596d2081463d424b8ace185211ecb450536306a09bc567026e00346a0420f85ae0cda102c29b190907961db84f306a906d61f38d27061105663458159186106a65eb8b39039a2f620c7cc8716d60a6c63e417b8b1e164463c403197d245a40188b5e82db05b42a68ee707221d440b884f7027e0dfa0b9c2af168905b62a683910f1a05c409f8248826f15a41de842a82670aec5a2412b85be03c2065c5bf0c2901b616e8c288003000408b817b04e204da00cc1e50031015e6318c5b05323172024c42906a1011e60d8c13053230a200dc6c70092065c02382a30d8a06541b181bf022a14fc00d824b00ae0a2c107885f04e20a940b6838d19561cdc1054057832e06fc74987c50e121f043b7872b010e05cc152815105923334875820b019232e4090818f03ee0ac437f40499d02082c02386c5032a06fc15181151a023ab43ba828b0c3a03fc090827f02da01247964047808e1b140ca4047822a06fc02b8047032e03fc14583851d0242a41054047810e0d9405b836907023a4c3df87c3197a1c5c76185ef008e08f4145820d0c4e0b2c105901f02da06a43224057822a06fc043812101960e3402b8cab02da2e7c13c828a80af06fc10581150196015c19f819680af021c02b806d0515032e090884d054901ae31380cb1f921d6c03540fb91de0b3c47440f9868637b2048c38f04224132031c06305020a0c4ae406392f6) (ReplayFast.packedGroup 6 0x6c00f84050491007e022801b009e0ee402f85cd003d017e0808181084e06da00fc1c7009e07cc00f87d0809f006c022801f088e2eb43e8816308160712022c01f00360214022840b033a2fa41058c52808b011400d8115010a017c00f81c71b6607a419b81f501461364003814108ee018c46c827d126a27343288679009d028e0228115010a017c00d802f0772110431c85b504250116042801b020202bc05a80a3005e0edc21c804502e5028e00d8115038e021400f8db3066a0cdc1498007028202d40578101020e03ec0de80651baa091c0788639106e057c21d886c805304040144085803610142df81010052102420285930161017e00d80a300be16fc30284090161017e05b81c7010a017c78e40b183a20672042c0a3003e006c01781410109028e0e381f3003e006c2028101017202c421c8045010b349c3e8404582c20f64126401f838e007c00d81a903e601140f6401f838e006c0d480a30336159c1eb83db1cca007c7b881630a1e10a4085802f006e02146ff86cb216206fc14a811d201a0be40a8410b8b9a102c0f6401f9cca111c0fe816f007a10a40d181a1003e0ad4116811d05f2042c19a419b8036071c08081a9014603a40c0859f088e074408981411baa34ac205819b020e45720cdc1c70336045419b40e9820203a20d4c1010b7e10142cc818101d3109c2ae8f7102c503660e282188147006c051840b0282349c35d40a3838e06740e2820b0d76086402f840701464402038c181097e068200dcd3301b2071c00d918d03d9006e06c80711a66071c00d81a902aa388c08a812b0116072c19a825f01d20e440768457039d04ae2588e23038e058469986eb066a0cdc7a68229035a0b64032812a8353071c036808b00e2036401740e9871e097a00dcd33038e34747598e7900360164036847701d22dbc0d484a105660a145b040d9838e16fc2f18599089a34cc41d4071838e377c0e381f3020201c4036820508720422038c071044a071c08a8e3d01b101c631c8d33038e07cc35d85c500e215a408a8335066e18bc12c80d880e30c3c001800f07a605841e380711a9508962ce85e88427071c4814205838e001c25b84f683e7017c0e6c407101106a65b781a909422dc462c81cd189d07be68e826482b304844f48205024207bc10281591c5e30c20acc117040a05641c8817103e60c041128efb218e1efc65789a71d5e084a112c9e5040b081409089e8840b07cc1bd8359044a449c751820506260bd43d789951e9a17f2112c17f13c508161ac837b224e3a8c17a8f971e9a254a0f9c115138907be4f28953013e27a20ebc46d08d213da0e4c1610bed04fe237813e808700bc02180e0833313dc0364191810e02a40ce4069841634ac0348310831f0adc0464165862e072204fc52506ca150c33c8387233634147748eb50f7e1f1437c88c70e12027c0b240e996de03a414281a8827b04f43fb417b870e24a4311894109d224aa0b9c109020e10d403281d682a71a2c2e18687071e15e20a4c67b065104f62348643025104de60d81731851049e08b87d682370e4409b817082170e340a840e9966e2cd41598b3880e3109c214818107ba007a000c001220e0f0a000d1071b1203a4770800080b3001c27b403f80b238140038109007e0f1c2b584731cd2057c6f140599c46011a015c1f300e219e44b74007828e001c045815d152204540908b4500b201c40a989650a4a3bec7a2802b1285016646b812711c1015e24381230a22214c70c4031866a053402b4007828e05741508007010e057c08280b710a60454083803304b6016c0f78089008e0ec431a8deb0b46046c0854007800e021c0a382a1006203f402c8255027a056c31b80468237066488b895c8063021c0af810910a60a840a38087021202dc0a48221085a057408d86370c6a00c2003c2a1028e021c216815f02ba048c003825b08d6095428880b7029209ac21d811b0c6a0884018cdeb00620c2a0bcc679139100c6615811b17d200c4102817902f608942d8839f0bf618ec31e879b031e1b642ca81910cd10a860a3829f82ba059a0d6c107020a017c4014005800a003400a808903590a762238086851f056c1e3427197d2009e01385af0dce09c2146c33705171a24603428382be0074084815b090e378c70f425187c20f7c2b382a080db09441418d1d00da099212fc3370c2e0cd2036c63500da094471081bf0072097c141828b04d20a345aa8998851b0ac4128806d0072097c710828b04d20a0c6838a4d05e22652145c0fd051318dc0ca428384a201b40b0817f033a210213fc29d02a21a2c08e8d5f0c9509ae2358de2821b27244ab89f313d63eac086870484a3309c036810904d609445a2829f183509ae09181011cd1097e02e86ce80db01b406580fe84a3044c0b081668427213c4c0413f88d613da09bc391027e201a021c24f07fe119c0b081230a2204dc1e280430006084a127cd55078221041e185670f1e0382124c637088d08ee68383e5020d08e61ff8142839306042da81c88457165c0c242138246084c00288d08453040467840ff81fe309a10fc117143a28ca000c27f000105b60b6800083cb079400040c381860002054c0a90001086e176800084330bcc000421385a60002106ce2b000102ae055800084170a2400040eb81d6000202dc05b0001)) (q (ReplayFast.packedGroup 6 0xce04a81048057006c0158046805b265c751899c805718dc00d829d005618d401b402989b2260c4bc81491311007600e8029005a18d4019803781fa0112019c01d0c6e006c14e402d805200ae00d823c8053032c00ec01b00da0164043801d022a08840038047231a0f8c095912b12da03044b9401d8266006e043805100da006c24384f7007a143c0ad80ad025a09e402e813f015e053c0ba821d0966075c441870f0ad2159c002801d12d6257408a8639023215141b089650c3a053467b401b80da01446e4803d02b600a400e822905de006c27b8e49051e05d42b580050056088431c80630c3a090c6f1810504aa031404b8033081a098c103818f0102342426b8139005a031c4aa865112b500b6079802d17d21e7c5ca402d81e6313464d8b97005a0a1a015c03d1e9a160c0d5401b807a0bbc00e8639007a08a4028806d000e053c1358105018a040428884270842122c1de815d05de3724014801d09b2187402f8009022a00ac0ac87dd006e192c3c586730f2a04e402d8c2116fe006c113852b1309017e082822302da1a2c0158c3118461a3c60f40518052007409b403d82be01b2014c06d053e092c147401d80da00740ae823b010e01b400e848702be00a400e859700da017c00340299bc60074036811502ba00f42e883af09b201c4014897b021201bc028887d0e9d00a600e812300da122400385d91ba6057c043802902ba00f40c68201050501c6043801d024601b424480070bb2374c0af802902ba00f44c2818d0402042202fc05f021202dc8ab405f9c42080409a405b8a7e116c081404f898234b201cc04f00722a42027c3cb009e00ac09b404f807a013c14d8c12809f00ac5a2403d833201b400385df007a078c1e2403d833201b40af88530056042200dc01b0dea272200dc9c90036151c00c403384c23db2015c19900da001c0af807d007a121c244848b00563884101820121da0b5409a80db02b207dc019898517d20b5405282a905562e3c5e34033822a2b6454586f5014900ae0cc806d000e00f4243807d02be036c0cc806d000e00f42458489090e01f4091815f0c72045430e85110842021c8768159020a031401580330012329c753403d8796012407e803c80930f2c0238635008b004c0ac402b879603f4015803d808e18dc14e403983ee0562015c19900da001c03b812302be121c2888099010e03c41e583bd029e109c01b81b105b6090c17780fd038e03cc6158b8100562fda01bc68b04fe069c0c0402b844e37d40d74029862e075c17784968037002c1bd815f0052001c090801a8053002c0c884f68037021c4ad895721523bec4a48caf0326213c4a2400b844204544a6895b00162554444806d010e03ac4ab400b80da11f404340058052040408981c700360014014800b01c200dc2de806d02b2058454881f7186200ac5a1403781c23774129400b800a00a400d80e10bae094c2cb805f087205940c083170776010408a8101038e065c3438635024217b403885a1069a0d2c1a3800b041e00dc6b1825e806f03848488f628017071c7938ff9001500a605480288067045c08d40298052001400d8136805304540144031925203240474029838e00a40198ddd0b8200c4002883a8067071c014805902c200c4002801b1076090418b816f00660cd417f86ef09ad00ce11a81dd17d100c60188637185500c62f7801b038e16640038159005201647248e1d0bc6058422381fd02de16ec01e8fd10852135c2c1824519d6004a014c40f0051001608081c7000a00c40459099006634ec0cb805b031100c60e38101000a05f4019801b022a00dc12d80591e9a01cc04486310072111c31b8030806f045408081c702fa030c20a84111f7a0cd418a86eb01d237fc62a85671b4900460a3816a800b071c0028037009e01e4022803302020484008866d01e201240f28e0d08220ee43088c550cce35b471986948023071c0028037009e0114019801b020a02dc054841701b2110431c80111ad9013e0e38033000a00dc0228d3b152242640c1801b009e00e420881d500aa381c71e8e411ad9013e0e38005006e011400d804e80ab115c1934045808a00a2024c04902c500de02c8036800b04040b08005022500a62eb85dd005100160e380550066006c20a808b02b2001431a83510cda004a031c215074e35d202ac055038e001c0a0801b008e3924404805d1ad901560b0819c806f01b40454033838e00dc08a806300aa00cc20880848067015401b81c700c60d6c7208115006601b41dc85b5066a18e418b81bb1ad9015601b81c700c60d6c720803900661bac02e808908220edc1dc85b5024218e433383170b960152042c03904b601b40448829081a001c6e780f920c239241074063806e00e40e3808b03aa40e41dc85b504d100de0e38037003600cc027c0a9082d00fe1b28357139900de0e380330116096c036803f00b200dc02e863102c6143c06b81d2806f071c045806d00b2058426c801b006600fc12d8d6d006e0224136861d009e08640cf850f09ae19cc6848c0f02b20c4c12e86a70a8a3a6a027c115012200c2019c033008b104c0f8808b000e01b2019c0330b6a011413488310b820e3c06840458cda0922019c59303a2111c336803300ba1a02019c033011210540ce401f84d20e3c133834d042e33ac41b401b808a) (ReplayFast.packedGroup 6 0x2c03d81590a0a142c0af803505ce058423b8117024218cc007809300261a2c17d8cbb01d9003e0b085050a16401c10d8d2b091e15cc16382e28017001c0af8161001607ba003c15f000e003a00ac00902c204c2007c00902c20b82003c00702c21434282850b0d16038402785c9001e000c6eb80170251001e004800702c211dc00a8f8b012600240b08015022e441c6bd868b027a005e000832b025d00560b08015000205642f08eb30c6a004a00ac009000e058423b8117002a0cd40fc85d90bc20f7c3408054802b0024003816108ee00240b08117000217642f083a507be0152006c5e10001001e004811702c2005c0a84005801223a2000c1150002006c00a8005000e003400083b1004a02a40704015801200140039099003a060c18e828b001200541c78e57181e4174374864301c9007600d8000800b021c00a8335071e0cdc00282110c223eca002c00101520024043800101d611dc01180050ae60cdc19a8293002a0e3c00681c5033a3f5c10c801d00d2024c71f80e0803b003419a82ff1ad9005e18082e0801b000400684050812071431b8020801b00040548009000e00042ee8159002a18d400680130bd6441c6bd8253030a02ec658838f002d003631b8195010d001e00080a9037e021a000c0090002022c00a800701c2010c0e4819c800f002400081d90116005431a80e304a637742de85c101ba001c08b818b033a093a003c009002a007c00b40018012022c00a80590002001c013823d026e441c6ee862d04e9001e02c8f4d0639000602c8161002a12f48cb800900b212f40aa8d33000e022c00a8001001a000c032801d075a0c7a000c0090e2219bc0008132804f04dc115823c804b002400a838f1a4e00940d9805304de06d2012cd27002a0e3c1c18da30b920c0a00bc009002d008e011896505022572011c00911ad007602c8015066a0cdc67c84830371005e19a814d0199005608a83230012238446b827711b500460ce808680172e24004c011003a00940058b45200e0022005c0cf0165002600a801d1a4e09a41238c31018a005c0048083081603f40f3811502b2048400582990a8e43740a68019041100560118637002200240138083002a01e400e840b1a5a0c62013c0251689005608a8221004618cc01185ef004e00a40168105013a0054189802b1c022062015c105013a005c00e802b12d614fc618838901de309c25080be805b005c00e8313004e00a4015896b0a7e03141c48019001500ae52d8a6b14e627f41ab80a0804f00240548121004e00940118009020e04241b98f7120b22cf2013c0230c6e009c0158573000a021a015c1d9003a00240e08d851ada1f940738128804f008c31b800900fe007401381c11b0a35b40928c551ef208bc75e4027803a00242b98567225600142ed8b850d290096011863700de04240118029005e11040434023804600a40128c26804700a40e28009010601e40118010804b041c0628029038a005c00480870322048408a800b01d63ee429a8af50219008e0e6802183fa021a00bc087005206fa008c009022a005c0418159051a00740908029010e06fc0058c1b002211443138f311d6a32d414880a701a609644278144802300a404381bf001632cc00480170052021c0df800b003a08cc08a80d50022021c0118009198a1efc65e86f9024201fc04185491b7604e40108be9034202ac05b8e5313390086090803f0041008e0fd8008804300240908083010e0bf4016800501360a5c3658471023a047c0ed81dd19ed004600e8009002e048403f80830052021c0df86110c6e18cc78a801119222fa40f082fc803b002400dc0eb010d005e0148087037e002c0048101022a005c60d8b6501c201042f0801b03ea18d45b481970a920564228810d093a127c7bb401b8d120cdc5ad4017802e006c60d804d00de0024079802901c218dc00e8be1191a019c0108b4f04e10076043806f0052038431a8159001204540df800b0a920e1c09080410036306c00e8be308a205a438487c50d7a19cc33c84d302190076037802901c2005c60d80f300ce00848b4883b0f76007200bc06f1836002404380230bc200a400b402380de00a4070401b8052021c004806f01c2178400d8c1b002f18dc31a81590046005c5f44023810e06fc0058009009a03cc0ef802718ca3234649869908a23ad2010c0090bc2008200dc0290036077c5f481c700de0384010c017010d006e037801b004245a40118025005603840ff8e671c9e2ddc05b8086805700240a382c3178100a605480088037306c026806f001203cc03a86e51ade006c054801d8012021c18980e1022a06fc2f089430afa259200dc4a70b6e0afa00ad00b14bd002600d806d021e0074015803d02ce12c42888009029e0264019400980da00ac30a857102ce0574087803d16160914036801b0056059c30a80150ace12c400e80771a66388c388807d0012081c0d28da7023a0b34603801b005601b41608c310d2630ba004c06d003600ac0b38015003a01dc03e84b11a66388c1898037065e369c195811d023e00ec2f78221007e00a46868009139a218c4ad4029994e00fc036802b02ce05740148d0d139900a6036839700521cec1398cbd005900ee00e801b00ee00ec015403780da00ac0b3815d01ee0454198401b803604cc0158e5f020d))) (q (q (ReplayFast.packedGroup 4 0x1b7c1c881710272062c0bb84d900720d0477d400d80120484477400b822a002c1ab825702b1002e00488e10012001c16d8121010e06440ce867b09b2002c36f80390e621f043b78103027204ec4a69197131e01ac0ac400b824227340bf89c7030e3a3c0ac4007822a00240b08477000e002c0008159001a0324470800f1df61f143848009070e411c0a588de801f0024006811708ad0036005801520920024005838702c23eb423b400b8012001c0b08477022e19e4618868b001a005c005800f04f6251a00bc0090002058434581171c0e054c2bc864703620c1c0d986b705ee3592007c009001a058423b8679022e30c43458007001603b42e7821f174d002e004800102c2045c7968a8103660182003c00b0152001a006c009022e2352003c00b000e003c090800d002e17240f540178012002c00681170242000400780070626058423b8d851baa401c29883b10656312c004817b11c1003e00481170016001c189816108ee14d400081590242003c049868b0386348419580bd011e00c400c8b14801f048400085e102c2045c0a88301065608fa005c161000e13dc00580ff04ca45041448d54801705841288142800f002c003850d01bd001e004800b000e05640af8161022e142c00781b31b42083420386330025003e00480070002) (ReplayFast.packedGroup 3 0x560808f4d02fe12c425d84bd000e0024090800102b234cc186832b0a2219ac0ab8c2f00622e8a001c009000e001409086df0562005427b800f07420f848bb86d10266000c02b80f4802b001c01c819d04723072007c30502b1003600581210002003404389bf0c220ec40bf837b137233fc77a9127133e047c189852a801b0ec4002800b024205fc4df89b91fee25e2002c0090016237c004811511c200240078005001a23a446a81111d420c4c3d78f971cfe236a007c0070012001400681210316057436f809f11a90016004811511c2001c00481211e9a0e440b881390dbe003c1188004801f001c00481211e9a)) (q (ReplayFast.packedGroup 2 0x6444e6819d0002057436f8179013e003c618894d0996049a000c121000a000c08a89cd001626c4000800d138e08dc3288b4b12f5003604686b90cd62c545e24003800e06440038011010e002400680031e9a05fc002801502b2306c00b8049002618d46b28c4b009645740488062802f00243719107004d) (ReplayFast.packedGroup 0 0x1c0048003022a002c09080871362))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25148 : (runProg 6 (evenMask 217) (s25148,get4 s25148 0) p25148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h16 h40 h60 h63 h64 h76 h78 h80 h88 h103 h104 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s25148 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4079 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,Z5206,Z1031,Z1031⟩,⟨Z1842,(R (R Z7420 u16 16) u80 80),Z1842,Z1842⟩,(R u120 Z2764 120)⟩,⟨⟨Z183,Z4426,Z183,Z183⟩,⟨(R u24 Z1215 24),Z5425,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2156,(R (R Z7769 u40 40) u104 104),Z2156,Z2156⟩,(R u63 Z3018 63)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4782,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1396,Z5696,Z1396,Z1396⟩,(R u45 Z2302 45),Z3458⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2519 113),Z3759⟩⟩,⟨⟨⟨Z35,(R (R Z4100 u12 12) u76 76),Z35,Z35⟩,⟨(R u24 Z1099 24),Z5240,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1871,(R (R Z7456 u16 16) u80 80),Z1871,Z1871⟩,(R u63 Z2802 63)⟩,⟨⟨(R u14 Z256 14),Z4532,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1307,Z5475,Z1307,Z1307⟩,Z2199,(R u60 Z3072 60)⟩,⟨⟨(R u14 Z465 14),Z4826,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1424,(R Z5794 u103 103),Z1424,Z1424⟩,(R u45 Z2337 45),Z3560⟩,⟨⟨Z932,(R (R Z4980 u12 12) u76 76),Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7069 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2556 113),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),Z5278,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z7495,Z1969,Z1969⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z298 u78 78),(R Z4628 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1345,Z5549,Z1345,Z1345⟩,Z2229,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z551,Z4887,Z551,Z551⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6783 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u63 (R u45 Z2394 45) 63),Z3619⟩,⟨⟨Z985,(R (R Z5002 u12 12) u76 76),Z985,Z985⟩,⟨Z1759,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z1759,Z1759⟩,(R u113 Z2605 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4322,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,(R Z5344 u103 103),Z1193,Z1193⟩,⟨(R u45 Z2095 45),Z7703,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2990⟩,⟨⟨Z334,(R (R Z4740 u12 12) u76 76),Z334,Z334⟩,⟨Z1368,Z5615,Z1368,Z1368⟩,(R u60 Z2248 60),Z3337⟩,⟨⟨Z724,(R (R Z4939 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6846,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u128 Z2473 128),Z3706⟩,⟨⟨(R u24 Z1002 24),(R (R Z5027 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1813 u103 103),(R (R Z7370 u40 40) u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2673 120),(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4084 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),Z5216,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1852,(R (R Z7437 u16 16) u80 80),Z1852,Z1852⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z191 u76 76),Z4450,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u24 Z1225 24) u56 56),(R Z5435 u103 103),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨Z2176,(R (R Z7774 u40 40) u104 104),Z2176,Z2176⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4787,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R Z5725 u103 103),Z1408,Z1408⟩,(R u109 Z2315 109),Z3465⟩,⟨⟨Z883,(R (R Z4964 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1580 93),(R (R Z6943 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2526 49),Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4104 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2810 u56 56)⟩,⟨⟨(R u14 Z265 14),Z4567,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1321,Z5489,Z1321,Z1321⟩,Z2210,Z3158⟩,⟨⟨(R Z483 u12 12),Z4831,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1440,(R Z5826 u103 103),Z1440,Z1440⟩,(R u109 Z2357 109),Z3574⟩,⟨⟨Z941,(R (R Z4984 u12 12) u76 76),Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7082,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2575,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4246,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1152 24),(R Z5290 u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1974 u104 104),Z7534,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z309,Z4666,Z309,Z309⟩,⟨Z1350,(R Z5560 u103 103),Z1350,Z1350⟩,Z2234,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z557,(R (R Z4924 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1489 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3641⟩,⟨⟨(R u24 Z990 24),(R (R Z5006 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1763,Z7243,Z1763,Z1763⟩,(R u113 Z2615 113),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4338 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1197 u88 88),(R Z5365 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z7715,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z348 u103 103),(R (R Z4744 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1382,Z5645,Z1382,Z1382⟩,(R u60 Z2256 60),Z3359⟩,⟨⟨(R Z750 u13 13),(R (R Z4943 u12 12) u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1528 93),(R (R Z6859 u40 40) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2507 113),Z3715⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1818,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z1818,Z1818⟩,(R u113 Z2708 113),(R (R Z4061 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z5223,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,(R (R Z7444 u16 16) u80 80),Z1859,Z1859⟩,(R u120 Z2776 120)⟩,⟨⟨(R u1 Z207 1),(R Z4482 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1278,Z5448,Z1278,Z1278⟩,⟨Z2184,(R (R Z7804 u40 40) u104 104),Z2184,Z2184⟩,(R u60 Z3055 60)⟩,⟨⟨(R u1 Z420 1),Z4802,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1412,Z5732,Z1412,Z1412⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3496⟩,⟨⟨Z908,(R (R Z4969 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1591 93),Z6987,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2532 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4116 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z5259,Z1139,Z1139⟩,⟨Z1943,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z1943,Z1943⟩,(R u120 Z2867 120)⟩,⟨⟨Z283,Z4604,Z283,Z283⟩,⟨Z1330,Z5521,Z1330,Z1330⟩,Z2217,(R Z3183 u61 61)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4847,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6735,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2363 109),Z3591⟩,⟨⟨Z967,(R (R Z4991 u12 12) u76 76),Z967,Z967⟩,⟨Z1735,(R (R Z7120 u40 40) u104 104),Z1735,Z1735⟩,(R u49 Z2586 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4258,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,Z5317,Z1161,Z1161⟩,⟨Z1996,Z7582,Z1996,Z1996⟩,(R u60 Z2958 60)⟩,⟨⟨Z318,Z4688,Z318,Z318⟩,⟨Z1355,Z5593,Z1355,Z1355⟩,Z2238,Z3323⟩,⟨⟨(R Z561 u76 76),(R (R Z4928 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1500,Z6800,Z1500,Z1500⟩,(R (R Z2433 u103 103) u127 127),Z3668⟩,⟨⟨(R u24 Z994 24),(R (R Z5014 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1783,(R (R Z7300 u16 16) u80 80),Z1783,Z1783⟩,Z2628,Z3990⟩⟩,⟨⟨⟨Z160,Z4370,Z160,Z160⟩,⟨(R u24 Z1202 24),Z5380,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2128 109),Z7730,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z352 u103 103),Z4768,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1388,Z5666,Z1388,Z1388⟩,Z2273,Z3420⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4947 u12 12) u76 76),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),Z6872,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2511 113),Z3721⟩,⟨⟨Z1017,(R (R Z5042 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1826,(R (R Z7408 u16 16) u80 80),Z1826,Z1826⟩,Z2742,(R (R Z4068 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4094 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z5233,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u104 104),(R (R Z7450 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2780⟩,⟨⟨(R u65 Z233 65),Z4518,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z5462,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2188,Z7830,Z2188,Z2188⟩,(R u60 Z3062 60)⟩,⟨⟨(R u65 Z446 65),Z4815,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1417 60),(R Z5762 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 (R u14 Z2333 14) 45),Z3545⟩,⟨⟨Z926,(R (R Z4973 u12 12) u76 76),Z926,Z926⟩,⟨(R u128 Z1639 128),Z7059,(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u113 Z2552 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4210,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),Z5263,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,(R (R Z7476 u16 16) u80 80),Z1957,Z1957⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z292,(R Z4622 u103 103),Z292,Z292⟩,⟨Z1337,(R Z5534 u103 103),Z1337,Z1337⟩,Z2221,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z512,Z4857,Z512,Z512⟩,⟨(R u29 Z1468 29),Z6773,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2384 45),Z3614⟩,⟨⟨Z979,(R (R Z4995 u12 12) u76 76),Z979,Z979⟩,⟨Z1750,Z7154,Z1750,Z1750⟩,(R u49 Z2591 49),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4290,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,Z5329,Z1187,Z1187⟩,⟨(R Z2002 u40 40),Z7621,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2978⟩,⟨⟨Z328,(R (R Z4736 u12 12) u76 76),Z328,Z328⟩,⟨Z1359,Z5602,Z1359,Z1359⟩,Z2242,Z3328⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4932 u12 12) u76 76),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z6812,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3680⟩,⟨⟨Z998,(R (R (R Z5021 u12 12) u76 76) u103 103),Z998,Z998⟩,⟨Z1800,Z7326,Z1800,Z1800⟩,(R u120 Z2661 120),Z4016⟩⟩,⟨⟨⟨Z174,Z4395,Z174,Z174⟩,⟨(R u24 Z1207 24),Z5418,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2146,(R (R Z7743 u40 40) u104 104),Z2146,Z2146⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u24 Z359 24),Z4772,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1392,(R Z5682 u103 103),Z1392,Z1392⟩,(R (R Z2293 u76 76) u124 124),Z3452⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4954 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z6932 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2515 113),Z3737⟩,⟨⟨Z1024,Z5196,Z1024,Z1024⟩,⟨Z1833,(R (R Z7416 u16 16) u80 80),Z1833,Z1833⟩,(R Z2755 u56 56),(R (R Z4073 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4080 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,Z5208,Z1035,Z1035⟩,⟨Z1846,(R (R Z7434 u16 16) u80 80),Z1846,Z1846⟩,Z2768⟩,⟨⟨Z186,Z4430,Z186,Z186⟩,⟨(R u24 Z1218 24),Z5426,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2157,(R (R Z7770 u40 40) u104 104),Z2157,Z2157⟩,Z3041⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4784,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1400,Z5710,Z1400,Z1400⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3460⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4959 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z6939 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2521 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4101 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),Z5242,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1873 45),(R (R Z7458 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u63 Z2804 63)⟩,⟨⟨(R u14 Z261 14),Z4534,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1310,(R Z5481 u103 103),Z1310,Z1310⟩,Z2203,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u14 Z466 14),Z4827,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 Z1426 60),(R Z5817 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 (R u14 Z2338 14) 45),Z3564⟩,⟨⟨Z933,(R (R Z4981 u12 12) u76 76),Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2557 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4223 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,Z5283,Z1148,Z1148⟩,⟨(R Z1971 u104 104),Z7497,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z299 u78 78),(R Z4642 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1347,(R Z5551 u103 103),Z1347,Z1347⟩,Z2230,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z554,(R (R Z4921 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1484 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2395 45),Z3620⟩,⟨⟨Z986,(R (R Z5003 u12 12) u76 76),Z986,Z986⟩,⟨Z1760,(R (R Z7195 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2612 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,Z5347,Z1194,Z1194⟩,⟨(R u45 Z2096 45),(R (R Z7706 u40 40) u104 104),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2991⟩,⟨⟨Z340,(R (R Z4741 u12 12) u76 76),Z340,Z340⟩,⟨Z1370,Z5620,Z1370,Z1370⟩,(R u60 Z2250 60),Z3339⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4940 u12 12) u76 76),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z6848 u40 40) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2483 u80 80) u104 104),Z3707⟩,⟨⟨Z1003,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1003,Z1003⟩,⟨(R Z1814 u103 103),(R (R Z7373 u40 40) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2678 u124 124),(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4086 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u88 88),Z5217,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1853,(R (R Z7438 u16 16) u80 80),Z1853,Z1853⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z192 u76 76),Z4462,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R u24 Z1227 24) u56 56),Z5437,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2177,(R (R Z7797 u40 40) u104 104),Z2177,Z2177⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u1 Z408 1),Z4788,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,(R Z5726 u103 103),Z1409,Z1409⟩,(R u109 Z2318 109),Z3467⟩,⟨⟨Z894,(R (R Z4966 u12 12) u76 76),Z894,Z894⟩,⟨(R u93 Z1581 93),Z6948,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2527 49),Z3769⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4113 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1120,(R Z5250 u103 103),Z1120,Z1120⟩,⟨(R Z1920 u103 103),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u14 Z267 14),Z4583,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1322,Z5497,Z1322,Z1322⟩,Z2212,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z495,Z4836,Z495,Z495⟩,⟨Z1441,Z5841,Z1441,Z1441⟩,(R u109 Z2358 109),Z3575⟩,⟨⟨Z957,(R (R Z4985 u12 12) u76 76),Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7089,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2576 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4247,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1154 24),Z5296,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1975,Z7546,Z1975,Z1975⟩,(R Z2942 u125 125)⟩,⟨⟨Z310,Z4667,Z310,Z310⟩,⟨Z1352,(R Z5561 u103 103),Z1352,Z1352⟩,Z2235,Z3319⟩,⟨⟨Z558,(R (R Z4925 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1490 93),Z6793,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2409 109),Z3642⟩,⟨⟨Z991,(R (R Z5007 u12 12) u76 76),Z991,Z991⟩,⟨Z1765,Z7284,Z1765,Z1765⟩,(R u113 Z2616 113),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4346,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1198 u88 88),Z5367,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),Z7716,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z349 u103 103),(R (R Z4745 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1383,(R Z5655 u103 103),Z1383,Z1383⟩,(R u60 Z2259 60),Z3385⟩,⟨⟨Z768,(R (R (R Z4944 u12 12) u76 76) u103 103),Z768,Z768⟩,⟨(R u93 Z1530 93),(R (R Z6860 u40 40) u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2508 113),Z3716⟩,⟨⟨(R u24 Z1007 24),(R (R Z5036 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1820,(R (R Z7404 u16 16) u80 80),Z1820,Z1820⟩,(R u113 Z2720 113),(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z5224,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z1860,Z1860⟩,Z2777⟩,⟨⟨(R u65 Z221 65),Z4490,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R Z5456 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2185,(R (R Z7808 u40 40) u104 104),Z2185,Z2185⟩,(R u60 Z3056 60)⟩,⟨⟨(R u1 Z421 1),Z4803,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,Z5733,Z1413,Z1413⟩,(R u45 Z2330 45),Z3498⟩,⟨⟨Z920,(R (R Z4970 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1593 93),Z7004,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2549 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4190,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z5260 u103 103),Z1140,Z1140⟩,⟨(R Z1946 u40 40),(R (R Z7468 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z285,Z4614,Z285,Z285⟩,⟨Z1333,Z5523,Z1333,Z1333⟩,Z2218,(R u128 Z3198 128)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4851 u103 103),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6742,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R Z2381 u78 78),Z3595⟩,⟨⟨Z968,(R (R Z4992 u12 12) u76 76),Z968,Z968⟩,⟨Z1736,Z7126,Z1736,Z1736⟩,(R u49 Z2587 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4262,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1164,Z5321,Z1164,Z1164⟩,⟨(R Z1998 u40 40),(R (R Z7606 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u60 Z2959 60)⟩,⟨⟨Z319,Z4702,Z319,Z319⟩,⟨Z1356,Z5599,Z1356,Z1356⟩,Z2239,Z3325⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),Z6807,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2435,Z3672⟩,⟨⟨(R u24 Z995 24),(R (R Z5015 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1788,(R (R Z7304 u16 16) u80 80),Z1788,Z1788⟩,(R u60 Z2648 60),Z3994⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4374,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1203 24),(R Z5391 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2133,(R (R Z7733 u40 40) u104 104),Z2133,Z2133⟩,Z2999⟩,⟨⟨Z353,Z4769,Z353,Z353⟩,⟨Z1389,(R Z5672 u103 103),Z1389,Z1389⟩,Z2279,Z3424⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4950 u12 12) u76 76),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1553,(R (R Z6886 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2512 113),Z3722⟩,⟨⟨Z1018,(R (R Z5045 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1827,(R (R Z7409 u16 16) u80 80),Z1827,Z1827⟩,Z2743,(R (R Z4069 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4095 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z5236,Z1091,Z1091⟩,⟨(R Z1867 u104 104),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2785⟩,⟨⟨(R Z244 u77 77),Z4520,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1293 93),Z5464,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z7834,Z2189,Z2189⟩,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z447 65),Z4816,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,Z5774,Z1418,Z1418⟩,(R u45 Z2334 45),Z3546⟩,⟨⟨Z927,(R (R Z4974 u12 12) u76 76),Z927,Z927⟩,⟨(R u128 Z1645 128),Z7061,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2553 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),(R Z5269 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,(R (R Z7480 u16 16) u80 80),Z1960,Z1960⟩,Z2893⟩,⟨⟨(R Z294 u78 78),(R Z4623 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,Z5536,Z1341,Z1341⟩,Z2223,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z531,(R Z4860 u103 103),Z531,Z531⟩,⟨(R u29 Z1469 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u63 (R u45 Z2385 45) 63),Z3615⟩,⟨⟨Z980,(R (R Z4996 u12 12) u76 76),Z980,Z980⟩,⟨Z1751,Z7156,Z1751,Z1751⟩,(R u113 Z2602 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4306,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,Z5334,Z1190,Z1190⟩,⟨Z2003,(R (R Z7689 u40 40) u104 104),Z2003,Z2003⟩,Z2979⟩,⟨⟨Z329,(R (R Z4737 u12 12) u76 76),Z329,Z329⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,Z2243,Z3331⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4935 u12 12) u76 76),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z6831 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3684⟩,⟨⟨Z999,(R (R Z5022 u12 12) u76 76),Z999,Z999⟩,⟨Z1801,Z7344,Z1801,Z1801⟩,Z2664,Z4023⟩⟩,⟨⟨⟨Z177,Z4400,Z177,Z177⟩,⟨(R u24 Z1209 24),Z5419,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2150,(R (R Z7744 u40 40) u104 104),Z2150,Z2150⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u24 Z365 24),Z4773,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1393,(R Z5685 u103 103),Z1393,Z1393⟩,(R (R Z2294 u76 76) u124 124),Z3454⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4955 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6933 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2516 113),Z3739⟩,⟨⟨Z1025,Z5197,Z1025,Z1025⟩,⟨Z1834,(R (R Z7417 u16 16) u80 80),Z1834,Z1834⟩,(R Z2757 u56 56),(R (R Z4074 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4081 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u88 88),Z5212,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1847,(R (R Z7435 u16 16) u80 80),Z1847,Z1847⟩,Z2770⟩,⟨⟨(R Z188 u76 76),Z4442,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5429,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2159,(R (R Z7772 u40 40) u104 104),Z2159,Z2159⟩,Z3045⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4785,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1406,(R Z5717 u103 103),Z1406,Z1406⟩,(R u109 Z2313 109),Z3462⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4960 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6940 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2524 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4102 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1108 24),Z5245,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1894,(R (R Z7459 u16 16) u80 80),Z1894,Z1894⟩,(R u63 Z2805 63)⟩,⟨⟨(R u14 Z262 14),Z4546,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1311,(R Z5482 u103 103),Z1311,Z1311⟩,Z2205,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u14 Z476 14),Z4828,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u60 Z1428 60),(R Z5818 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 (R u14 Z2339 14) 45),Z3566⟩,⟨⟨Z934,(R (R Z4982 u12 12) u76 76),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7077 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2558 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4227,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1149 24),(R Z5285 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1972 u104 104),Z7516,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z300,Z4654,Z300,Z300⟩,⟨Z1348,Z5553,Z1348,Z1348⟩,Z2232,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z555,(R (R Z4922 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1485 93),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u63 (R u45 Z2396 45) 63),Z3633⟩,⟨⟨Z988,(R (R (R Z5004 u12 12) u76 76) u103 103),Z988,Z988⟩,⟨Z1761,(R (R Z7199 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2613 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u88 88),Z5350,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2107,(R (R Z7707 u40 40) u104 104),Z2107,Z2107⟩,Z2992⟩,⟨⟨Z343,(R (R Z4742 u12 12) u76 76),Z343,Z343⟩,⟨Z1376,Z5633,Z1376,Z1376⟩,Z2253,Z3351⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4941 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6856 u40 40) u104 104),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2505 49),Z3708⟩,⟨⟨Z1004,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1004,Z1004⟩,⟨Z1815,(R (R Z7398 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2682 49),(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4087 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5220,Z1042,Z1042⟩,⟨Z1854,(R (R Z7439 u16 16) u80 80),Z1854,Z1854⟩,(R u120 Z2774 120)⟩,⟨⟨(R Z193 u76 76),Z4470,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨Z2182,(R (R Z7798 u40 40) u104 104),Z2182,Z2182⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u1 Z414 1),(R Z4791 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,(R Z5727 u103 103),Z1410,Z1410⟩,(R u109 Z2319 109),Z3488⟩,⟨⟨Z906,(R (R Z4967 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1582 93),Z6950,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2528 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4114 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z5252,Z1127,Z1127⟩,⟨Z1924,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z1924,Z1924⟩,(R u120 Z2820 120)⟩,⟨⟨Z276,Z4596,Z276,Z276⟩,⟨Z1323,Z5510,Z1323,Z1323⟩,Z2213,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z505,Z4838,Z505,Z505⟩,⟨Z1444,Z5845,Z1444,Z1444⟩,(R u109 Z2360 109),Z3578⟩,⟨⟨Z959,(R (R Z4986 u12 12) u76 76),Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7100,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2578 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4248,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1155 24),Z5313,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1976 u104 104),Z7554,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2946⟩,⟨⟨Z315,Z4686,Z315,Z315⟩,⟨Z1353,(R Z5564 u103 103),Z1353,Z1353⟩,Z2236,Z3320⟩,⟨⟨(R Z559 u76 76),(R (R Z4926 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1493 93),Z6795,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2412 109),Z3649⟩,⟨⟨Z992,(R (R Z5010 u12 12) u76 76),Z992,Z992⟩,⟨Z1770,(R (R Z7298 u16 16) u80 80),Z1770,Z1770⟩,(R u113 Z2617 113),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z4350,Z139,Z139⟩,⟨(R Z1199 u88 88),Z5368,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z7720,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z4746 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1384,Z5657,Z1384,Z1384⟩,Z2269,Z3417⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4945 u12 12) u76 76),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z6861 u40 40) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2509 113),Z3718⟩,⟨⟨(R u24 Z1008 24),(R (R Z5037 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1821,(R (R Z7405 u16 16) u80 80),Z1821,Z1821⟩,(R Z2731 u125 125),(R (R Z4065 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z5228,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R (R Z7446 u16 16) u80 80),Z1864,Z1864⟩,Z2778⟩,⟨⟨(R u65 Z227 65),Z4492,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z5458,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,Z7820,Z2186,Z2186⟩,(R u60 Z3060 60)⟩,⟨⟨(R u65 Z434 65),Z4813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5736,Z1414,Z1414⟩,(R u45 Z2331 45),Z3531⟩,⟨⟨Z921,(R (R (R Z4971 u12 12) u76 76) u103 103),Z921,Z921⟩,⟨Z1606,(R (R Z7013 u40 40) u104 104),Z1606,Z1606⟩,(R u113 Z2550 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,Z5261,Z1141,Z1141⟩,⟨(R Z1948 u40 40),(R (R Z7471 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z286,Z4616,Z286,Z286⟩,⟨Z1335,(R Z5524 u103 103),Z1335,Z1335⟩,Z2219,(R Z3209 u125 125)⟩,⟨⟨(R Z510 u78 78),Z4852,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6769,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,Z2382,Z3596⟩,⟨⟨Z969,(R (R Z4993 u12 12) u76 76),Z969,Z969⟩,⟨Z1737,Z7138,Z1737,Z1737⟩,(R u49 Z2588 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4266,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1174,Z5322,Z1174,Z1174⟩,⟨(R Z1999 u40 40),Z7612,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u60 Z2962 60)⟩,⟨⟨Z320,(R (R Z4734 u12 12) u76 76),Z320,Z320⟩,⟨Z1357,(R Z5600 u103 103),Z1357,Z1357⟩,Z2240,Z3326⟩,⟨⟨(R Z563 u76 76),(R (R Z4930 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z6810 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2456 u40 40) u64 64),Z3675⟩,⟨⟨(R u24 Z996 24),(R (R Z5016 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1789,(R (R Z7305 u16 16) u80 80),Z1789,Z1789⟩,(R Z2651 u56 56),Z4006⟩⟩,⟨⟨⟨Z164,Z4378,Z164,Z164⟩,⟨(R u24 Z1204 24),Z5398,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2136,(R (R Z7741 u40 40) u104 104),Z2136,Z2136⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z354,Z4770,Z354,Z354⟩,⟨Z1390,Z5675,Z1390,Z1390⟩,(R (R Z2291 u76 76) u124 124),Z3427⟩,⟨⟨(R Z776 u77 77),(R (R Z4952 u12 12) u76 76),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1554 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2513 113),Z3733⟩,⟨⟨Z1019,(R (R Z5049 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1828,(R (R Z7412 u16 16) u80 80),Z1828,Z1828⟩,Z2751,(R (R Z4070 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5237,Z1095,Z1095⟩,⟨(R Z1869 u104 104),(R (R Z7454 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2787⟩,⟨⟨Z247,(R Z4522 u103 103),Z247,Z247⟩,⟨(R u93 Z1299 93),(R Z5465 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,Z7840,Z2197,Z2197⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z455 u77 77),Z4817,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1420 60),Z5777,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2335 45),Z3547⟩,⟨⟨Z930,(R (R Z4977 u12 12) u76 76),Z930,Z930⟩,⟨(R (R Z1653 u80 80) u88 88),Z7066,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2554 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),Z5271,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z7490,Z1967,Z1967⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z295 u78 78),(R Z4626 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,Z5537,Z1342,Z1342⟩,Z2224,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z536 u12 12),Z4874,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2386 45),Z3616⟩,⟨⟨Z983,(R (R Z4997 u12 12) u76 76),Z983,Z983⟩,⟨Z1755,(R (R Z7191 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2603 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,Z5335,Z1191,Z1191⟩,⟨Z2083,(R (R Z7697 u40 40) u104 104),Z2083,Z2083⟩,Z2982⟩,⟨⟨Z331,(R (R Z4738 u12 12) u76 76),Z331,Z331⟩,⟨Z1363,Z5606,Z1363,Z1363⟩,(R u60 Z2245 60),Z3333⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4937 u12 12) u76 76),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6833,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3697⟩,⟨⟨(R u24 Z1000 24),(R (R Z5023 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1811,Z7346,Z1811,Z1811⟩,(R u120 Z2666 120),Z4027⟩⟩,⟨⟨⟨Z179,Z4414,Z179,Z179⟩,⟨(R u24 Z1212 24),Z5420,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2151,(R (R Z7745 u40 40) u104 104),Z2151,Z2151⟩,(R u60 Z3009 60)⟩,⟨⟨Z380,Z4774,Z380,Z380⟩,⟨Z1394,Z5688,Z1394,Z1394⟩,(R u45 Z2297 45),Z3455⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4956 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2517 113),Z3756⟩,⟨⟨Z1029,Z5202,Z1029,Z1029⟩,⟨Z1838,(R (R Z7418 u16 16) u80 80),Z1838,Z1838⟩,(R u120 Z2762 120),(R (R Z4077 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4083 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u88 88),(R Z5214 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1848,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z1848,Z1848⟩,(R u120 Z2771 120)⟩,⟨⟨(R Z189 u76 76),Z4446,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5433,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2164,(R (R Z7773 u40 40) u104 104),Z2164,Z2164⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4786,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1407,Z5719,Z1407,Z1407⟩,(R u109 Z2314 109),Z3464⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4961 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6941 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2525 49),Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4103 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1111 24),Z5247,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1905 109),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u63 Z2807 63)⟩,⟨⟨Z263,Z4563,Z263,Z263⟩,⟨Z1316,(R Z5486 u103 103),Z1316,Z1316⟩,Z2209,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u14 Z478 14),(R Z4830 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u60 Z1431 60),(R Z5821 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2356 109),Z3572⟩,⟨⟨Z936,(R (R (R Z4983 u12 12) u76 76) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7078 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2574,Z3860⟩⟩,⟨⟨⟨Z88,Z4231,Z88,Z88⟩,⟨(R u24 Z1151 24),(R Z5287 u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1973 u104 104),Z7517,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z308,Z4656,Z308,Z308⟩,⟨Z1349,(R Z5559 u103 103),Z1349,Z1349⟩,Z2233,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z556,(R (R Z4923 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1486 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2397 45),Z3639⟩,⟨⟨Z989,(R (R Z5005 u12 12) u76 76),Z989,Z989⟩,⟨Z1762,Z7210,Z1762,Z1762⟩,(R u113 Z2614 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4334,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1196 u88 88),Z5358,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z7712,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2993 u124 124)⟩,⟨⟨Z347,(R (R (R Z4743 u12 12) u76 76) u103 103),Z347,Z347⟩,⟨Z1380,Z5638,Z1380,Z1380⟩,(R u60 Z2254 60),Z3352⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4942 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z6857 u40 40) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2506 113),Z3710⟩,⟨⟨Z1005,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1005,Z1005⟩,⟨(R Z1817 u103 103),(R (R Z7400 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2693 49),(R (R Z4058 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4088 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5222,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R (R Z7442 u16 16) u80 80),Z1858,Z1858⟩,(R u120 Z2775 120)⟩,⟨⟨(R u1 Z195 1),Z4472,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5441,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,(R (R Z7801 u40 40) u104 104),Z2183,Z2183⟩,(R u60 Z3054 60)⟩,⟨⟨(R u1 Z415 1),Z4799,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,(R Z5730 u103 103),Z1411,Z1411⟩,(R u109 Z2322 109),Z3489⟩,⟨⟨Z907,(R (R Z4968 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 Z1590 93),Z6956,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2529 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4115 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,Z5253,Z1128,Z1128⟩,⟨Z1934,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z1934,Z1934⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z277,Z4602,Z277,Z277⟩,⟨Z1329,Z5515,Z1329,Z1329⟩,Z2214,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4841 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1450,Z6734,Z1450,Z1450⟩,(R u109 Z2361 109),Z3589⟩,⟨⟨Z960,(R (R Z4989 u12 12) u76 76),Z960,Z960⟩,⟨Z1712,Z7101,Z1712,Z1712⟩,(R u49 Z2579 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4254,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1158 24),Z5316,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1993,Z7555,Z1993,Z1993⟩,(R u60 Z2947 60)⟩,⟨⟨Z317,Z4687,Z317,Z317⟩,⟨Z1354,Z5587,Z1354,Z1354⟩,Z2237,Z3321⟩,⟨⟨(R Z560 u76 76),(R (R Z4927 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z6799,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u109 Z2421 109),Z3652⟩,⟨⟨Z993,(R (R (R Z5013 u12 12) u76 76) u103 103),Z993,Z993⟩,⟨Z1782,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z1782,Z1782⟩,Z2626,Z3986⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨Z1200,Z5373,Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z7721,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2997⟩,⟨⟨(R Z351 u103 103),(R (R Z4749 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1385,Z5658,Z1385,Z1385⟩,Z2270,Z3418⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4946 u12 12) u76 76),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z6863,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2510 113),Z3719⟩,⟨⟨Z1009,(R (R Z5040 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1822,(R (R Z7406 u16 16) u80 80),Z1822,Z1822⟩,Z2734,(R (R Z4066 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4093 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z5230,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u104 104),(R (R Z7447 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2779⟩,⟨⟨(R u65 Z232 65),Z4506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z5459,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z7821,Z2187,Z2187⟩,(R u60 Z3061 60)⟩,⟨⟨(R u65 Z440 65),Z4814,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1415,(R Z5761 u103 103),Z1415,Z1415⟩,(R u45 Z2332 45),Z3540⟩,⟨⟨Z922,(R (R Z4972 u12 12) u76 76),Z922,Z922⟩,⟨(R (R Z1629 u16 16) u64 64),Z7024,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2551 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4202,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),Z5262,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,(R (R Z7472 u16 16) u80 80),Z1956,Z1956⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z289,(R Z4621 u103 103),Z289,Z289⟩,⟨Z1336,Z5527,Z1336,Z1336⟩,Z2220,(R u63 Z3229 63)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4854,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6772,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u45 Z2383 45),Z3613⟩,⟨⟨Z970,(R (R (R Z4994 u12 12) u76 76) u103 103),Z970,Z970⟩,⟨Z1749,Z7143,Z1749,Z1749⟩,(R u49 Z2589 49),Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4270,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5328,Z1186,Z1186⟩,⟨(R Z2001 u40 40),Z7614,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2965⟩,⟨⟨Z323,(R (R Z4735 u12 12) u76 76),Z323,Z323⟩,⟨Z1358,Z5601,Z1358,Z1358⟩,Z2241,Z3327⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4931 u12 12) u76 76),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6811,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R (R Z2458 u16 16) u64 64),Z3677⟩,⟨⟨Z997,(R (R Z5019 u12 12) u76 76),Z997,Z997⟩,⟨Z1799,Z7314,Z1799,Z1799⟩,(R u120 Z2660 120),Z4008⟩⟩,⟨⟨⟨Z173,Z4380,Z173,Z173⟩,⟨(R u24 Z1206 24),Z5410,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2145,(R (R Z7742 u40 40) u104 104),Z2145,Z2145⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u24 Z356 24),Z4771,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1391,(R Z5681 u103 103),Z1391,Z1391⟩,(R (R Z2292 u76 76) u124 124),Z3451⟩,⟨⟨Z830,(R (R Z4953 u12 12) u76 76),Z830,Z830⟩,⟨(R u29 Z1555 29),(R (R Z6909 u40 40) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2514 113),Z3735⟩,⟨⟨Z1023,Z5194,Z1023,Z1023⟩,⟨Z1832,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z1832,Z1832⟩,Z2754,(R (R Z4072 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4099 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1098 24),(R Z5239 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1870 u104 104),(R (R Z7455 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u63 Z2801 63)⟩,⟨⟨(R u14 Z255 14),(R Z4524 u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1304,Z5471,Z1304,Z1304⟩,Z2198,(R u60 Z3068 60)⟩,⟨⟨Z459,Z4824,Z459,Z459⟩,⟨(R u60 Z1422 60),(R Z5789 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 (R u14 Z2336 14) 45),Z3555⟩,⟨⟨Z931,(R (R Z4979 u12 12) u76 76),Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7068 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2555 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4218,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,Z5275,Z1146,Z1146⟩,⟨Z1968,Z7494,Z1968,Z1968⟩,(R u49 Z2901 49)⟩,⟨⟨(R Z297 u78 78),(R Z4627 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1344,Z5545,Z1344,Z1344⟩,Z2225,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z550,(R Z4881 u103 103),Z550,Z550⟩,⟨(R u29 Z1477 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2393 45),Z3618⟩,⟨⟨Z984,(R (R Z5000 u12 12) u76 76),Z984,Z984⟩,⟨Z1756,(R (R Z7192 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2604 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,Z5338,Z1192,Z1192⟩,⟨(R u45 Z2084 45),Z7698,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2989⟩,⟨⟨Z332,(R (R Z4739 u12 12) u76 76),Z332,Z332⟩,⟨Z1364,Z5610,Z1364,Z1364⟩,Z2247,Z3335⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4938 u12 12) u76 76),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1507 29),(R (R Z6840 u40 40) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u128 Z2467 128),Z3704⟩,⟨⟨(R u24 Z1001 24),(R (R Z5024 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1812 u103 103),Z7351,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2667 120),Z4042⟩⟩,⟨⟨⟨Z180,Z4422,Z180,Z180⟩,⟨(R u24 Z1213 24),Z5421,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2152,(R (R Z7746 u40 40) u104 104),Z2152,Z2152⟩,(R u63 Z3016 63)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4777,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1395,Z5693,Z1395,Z1395⟩,(R u45 Z2299 45),Z3456⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4957 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z6937 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2518 113),Z3758⟩,⟨⟨Z1030,Z5203,Z1030,Z1030⟩,⟨(R Z1840 u40 40),(R (R Z7419 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u120 Z2763 120),(R (R Z4078 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25148 ok25148)
