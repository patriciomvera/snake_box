import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20993 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715326497336932417564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 9002758780282980319240) (lf 2751766537) (lf 2751766537)) (lf 1062962225558880396) (lf 16107962560)) (node (node (lf 13624254603) (lf 7084360459103108497438) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 107762206408726) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 680011) (lf 3318163)) (node (node (lf 9731932296) (lf 7084369473998944649260) (lf 9731932296) (lf 9731932296)) (node (lf 101717107859607) (lf 9076626837863919976486) (lf 101717107859607) (lf 101717107859607)) (lf 6778560549) (lf 13087522846)) (node (node (lf 120958896808076) (lf 864791189650931766) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228309023) (lf 9003074076237361938520) (lf 4228309023) (lf 4228309023)) (lf 16175194287) (lf 16107044931))) (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 8560262102494514708488) (lf 128105521160329) (lf 128105521160329)) (lf 16309215443) (lf 3522845)) (node (node (lf 112711552835723) (lf 1080950779504394270) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362444817) (lf 127554489745446) (lf 4362444817) (lf 4362444817)) (lf 15101305037) (lf 3187075)) (node (node (lf 10537312389) (lf 117659287601196) (lf 10537312389) (lf 10537312389)) (node (lf 4362543159) (lf 130854232637496) (lf 4362543159) (lf 4362543159)) (lf 6912794663) (lf 1080959579020197934)) (node (node (lf 1351843) (lf 105558754000960) (lf 1351843) (lf 1351843)) (lf 106115624304824) (lf 16443662515) (lf 86871082516496))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 7969741114352389636108) (lf 1417261) (lf 1417261)) (lf 103367511432038939215151174) (lf 3375413)) (node (node (lf 7527046286980976582788) (lf 7896026211044618059816) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8929043885775664726162) (lf 129755526299716) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1826975) (lf 9664225296)) (node (node (lf 14429905047) (lf 8265006131814288850990) (lf 14429905047) (lf 14429905047)) (node (lf 864792845495992488) (lf 127556503011396) (lf 864792845495992488) (lf 864792845495992488)) (lf 7047028777) (lf 1080963977066709046)) (node (node (lf 8412490009117514285188) (lf 14362001480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630279) (lf 974903) (lf 94567664025616))) (node (node (node (lf 13356032135) (lf 6420223629252828135454) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 134150351650836) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9076798001593970114710) (lf 3522881)) (node (node (lf 11745222795) (lf 11274977320) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 134155988795496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1876131) (lf 774708756708950046)) (node (node (lf 101165137297544) (lf 864790089333997620) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362575901) (lf 9076897071433748742214) (lf 4362575901) (lf 4362575901)) (lf 62129722466349) (lf 589891)) (node (node (lf 8486322024707362447522) (lf 81372987424776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1679563) (lf 7852597305) (lf 100065222246416)))) (node (node (node (node (lf 1335429) (lf 711654508668895260) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 107761266884616) (lf 57727112224777) (lf 57727112224777)) (lf 13624729743) (lf 3449251)) (node (node (lf 1155085) (lf 98966650126366) (lf 1155085) (lf 1155085)) (node (lf 4362461229) (lf 9076843001849941131286) (lf 4362461229) (lf 4362461229)) (lf 1810635) (lf 3490145)) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 127554489745446) (lf 135801968320663) (lf 135801968320663)) (lf 15638241445) (lf 11275624488)) (node (node (lf 1288081174635470870) (lf 963870381587365942) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516127) (lf 9076897093423981297774) (lf 516127) (lf 516127)) (lf 7584211053) (lf 6715317483540607893520))) (node (node (node (lf 4630814725) (lf 783712102706954268) (lf 4630814725) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 6124985642184786214924) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 64327403610181) (lf 3490079)) (node (node (lf 95118293082253) (lf 131951999451166) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834153) (lf 108863999754296) (lf 7583834153) (lf 7583834153)) (lf 1826911) (lf 3383707)) (node (node (lf 810733704834072708) (lf 7084360467899201519662) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825639465) (lf 8707836081472738623544) (lf 3825639465) (lf 3825639465)) (lf 15638257831) (lf 864790095440904244)) (node (node (lf 29140078370853) (lf 112163071557696) (lf 29140078370853) (lf 29140078370853)) (lf 680003) (lf 1108019665060905138) (lf 7084306408210998558736))) (node (node (node (lf 2617368583) (lf 8855301932278463594524) (lf 2617368583) (lf 2617368583)) (node (lf 7315234853) (lf 9002893890470824935436) (lf 7315234853) (lf 7315234853)) (lf 119311441748119) (lf 3359031)) (node (node (lf 9961448974183116652550) (lf 864783492264230952) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 118760544075846) (lf 64325255864357) (lf 64325255864357)) (lf 193520556818524) (lf 810737553593761820)) (node (node (lf 118209782210711) (lf 112161863598126) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 135253084520516) (lf 417835) (lf 417835)) (lf 131957033582820) (lf 107215269199936)) (node (node (lf 30239724216359) (lf 13690896460) (lf 30239724216359) (lf 30239724216359)) (lf 1035945575395639430) (lf 135805928259798) (lf 8264925050528321617936))) (node (node (node (lf 9740205152082650513412) (lf 8855193846986918133790) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154468903) (lf 108861583835156) (lf 3154468903) (lf 3154468903)) (lf 5973401685) (lf 3457357)) (node (node (lf 11745353871) (lf 123156577386536) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 6789149506826970382372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892515) (lf 864780749256523806)) (node (node (lf 118759605059720) (lf 8265006135112823734324) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953559221) (lf 135254426697816) (lf 12953559221) (lf 12953559221)) (lf 1080994218402152652) (lf 13690830915)) (node (node (lf 1384489) (lf 101164197019656) (lf 1384489) (lf 1384489)) (lf 15772246155) (lf 1693418338862825528) (lf 105562780467216)))) (node (node (node (node (lf 1335431) (lf 756690504137375772) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 7969885227341442498568) (lf 57728185999369) (lf 57728185999369)) (lf 16040845455) (lf 3244303)) (node (node (lf 42334217707533) (lf 864777995511398430) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154452497) (lf 118758262374436) (lf 3154452497) (lf 3154452497)) (lf 122060556353738) (lf 3178857)) (node (node (lf 945853788350218387) (lf 8855301941074556616748) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 9076897053841562697766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16443547845) (lf 864785697394393132)) (node (node (lf 122056462221454) (lf 1080963973643927606) (lf 122056462221454) (lf 122056462221454)) (lf 12819292335) (lf 16175194349) (lf 702640712344371216))) (node (node (node (lf 13221568645) (lf 6715425576528734748700) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 1146892) (lf 3154485291) (lf 3154485291)) (lf 102762974726248130400632900) (lf 3309861)) (node (node (lf 112710479093893) (lf 8855211866882985787432) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 129754720993336) (lf 3691421747) (lf 3691421747)) (lf 778327) (lf 3539327)) (node (node (lf 10671546515) (lf 7084369475098456277038) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 9003056044246666379320) (lf 12416639157) (lf 12416639157)) (lf 16577781959) (lf 12080930868)) (node (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (lf 1728707) (lf 134706416615604) (lf 92368640737296))) (node (node (node (lf 10134560903) (lf 10469572636) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 8707836057283482812428) (lf 130303739125925) (lf 130303739125925)) (lf 135804250415255) (lf 3359035)) (node (node (lf 87420906365063) (lf 8265006128515753967656) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 1769560) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15101305049) (lf 89620667334684)) (node (node (lf 14563860629) (lf 117659421818926) (lf 14563860629) (lf 14563860629)) (node (lf 1548459) (lf 127556637229126) (lf 1548459) (lf 1548459)) (lf 131957033582760) (lf 1080969474624847936)) (node (node (lf 100617059377319) (lf 1008923970718318676) (lf 100617059377319) (lf 100617059377319)) (lf 57730333745223) (lf 135805122822326) (lf 7084360451406527102992))) (node (node (node (lf 9731907717) (lf 7527046288075924013086) (lf 9731907717) (lf 9731907717)) (node (lf 61026049810471) (lf 8560262109091584475156) (lf 61026049810471) (lf 61026049810471)) (lf 6510288981) (lf 3359063)) (node (node (lf 1140973581) (lf 8264925065921484406828) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258007) (lf 8707691955289546227748) (lf 65424633258007) (lf 65424633258007)) (lf 1990851) (lf 107212987498526)) (node (node (lf 1279072873654419468) (lf 1008905279020630068) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12685058205) (lf 135255500439656) (lf 12685058205) (lf 12685058205)) (lf 1080994217999302828) (lf 688195)) (node (node (lf 57727112241189) (lf 6125057697579801018376) (lf 57727112241189) (lf 57727112241189)) (lf 130305886871749) (lf 210014640652350) (lf 1008885487811330064)))) (node (node (node (node (lf 1335443) (lf 6715389547731715719196) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 129751499767816) (lf 128105521160359) (lf 128105521160359)) (lf 130856783528078) (lf 3391773)) (node (node (lf 95117487743115) (lf 10603790366) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583686673) (lf 101166210285606) (lf 7583686673) (lf 7583686673)) (lf 6510321693) (lf 3252619)) (node (node (lf 46732801187861) (lf 963864884029325356) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 108863999754296) (lf 35737953558581) (lf 35737953558581)) (lf 7047274535) (lf 864786796906020910)) (node (node (lf 303139) (lf 117659958689846) (lf 303139) (lf 303139)) (lf 1581121) (lf 1990771) (lf 6641539514444890226704))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 6789140486433576091660) (lf 15772000427) (lf 15772000427)) (lf 65426915254343) (lf 3326247)) (node (node (lf 7526974222789667537028) (lf 95668786282536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 108864805060676) (lf 16308936883) (lf 16308936883)) (lf 1843423) (lf 79169669586960)) (node (node (lf 12282224791) (lf 864786790799114286) (lf 12282224791) (lf 12282224791)) (node (lf 106115288703145) (lf 108864805060676) (lf 106115288703145) (lf 106115288703145)) (lf 1908841) (lf 100060390514742)) (node (node (lf 99517413499013) (lf 13690830920) (lf 99517413499013) (lf 99517413499013)) (lf 112163408068740) (lf 16443539636) (lf 7084324422609508073488))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 134149948997646) (lf 130303739076749) (lf 130303739076749)) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 10671497359) (lf 1008898681950765096) (lf 10671497359) (lf 10671497359)) (node (lf 103916265447573) (lf 1998964) (lf 103916265447573) (lf 103916265447573)) (lf 1892581) (lf 1008895937198424092)) (node (node (lf 12416360585) (lf 7084369478396991160372) (lf 12416360585) (lf 12416360585)) (node (lf 104466222563498) (lf 135253218738246) (lf 104466222563498) (lf 104466222563498)) (lf 16040960235) (lf 13086916680)) (node (node (lf 127004935774343) (lf 16107044948) (lf 127004935774343) (lf 127004935774343)) (lf 48933166948361) (lf 7986815065) (lf 7084369458605781860368))) (node (node (node (lf 756683911430455428) (lf 783713201413275678) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131404458745999) (lf 118757322850326) (lf 131404458745999) (lf 131404458745999)) (lf 15034163414) (lf 3391835)) (node (node (lf 79724123619464) (lf 7084360466799689891884) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104703966975552176150) (lf 9003056033251550101540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7852630117) (lf 963859941058854942)) (node (node (lf 103914386137229) (lf 123157382692916) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 135255903092846) (lf 4362592311) (lf 4362592311)) (lf 16175194347) (lf 15033720928)) (node (node (lf 31338833174537) (lf 9002749773083725561864) (lf 31338833174537) (lf 31338833174537)) (lf 130305886822541) (lf 16175079617) (lf 131951059927056))))) (node (node (node (node (node (lf 1106053) (lf 7084261378811794538524) (lf 1106053) (lf 1106053)) (node (lf 7046766629) (lf 8560117987306438590472) (lf 7046766629) (lf 7046766629)) (lf 1062970472097464460) (lf 3227907)) (node (node (lf 11476787339) (lf 810734799177547806) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 108861718052886) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1558297154291384394) (lf 3375457)) (node (node (lf 1543675923) (lf 819749695819005996) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 107763280150566) (lf 135802102669479) (lf 135802102669479)) (lf 15906709733) (lf 774711505823563816)) (node (node (lf 1302559) (lf 7896071254737473241142) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 9076870059731589120088) (lf 516151) (lf 516151)) (lf 16040911023) (lf 5829873768000938803216))) (node (node (node (lf 1409392645) (lf 6715398554930970476572) (lf 1409392645) (lf 1409392645)) (node (lf 828755251310133384) (lf 8707908112678497615880) (lf 828755251310133384) (lf 828755251310133384)) (lf 14430134419) (lf 3359007)) (node (node (lf 86321394720901) (lf 10603888670) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583834157) (lf 130853024677926) (lf 7583834157) (lf 7583834157)) (lf 15101304989) (lf 3219847)) (node (node (lf 12147990677) (lf 8855446056262632734764) (lf 12147990677) (lf 12147990677)) (node (lf 3825655849) (lf 134152767569976) (lf 3825655849) (lf 3825655849)) (lf 16040927463) (lf 11678277678)) (node (node (lf 1368227) (lf 12885491776) (lf 1368227) (lf 1368227)) (lf 565315) (lf 16577880275) (lf 6346436645261274316816))) (node (node (node (lf 1543577607) (lf 864776895194464284) (lf 1543577607) (lf 1543577607)) (node (lf 3020251149) (lf 101164465455116) (lf 3020251149) (lf 3020251149)) (lf 103367511432038939215151126) (lf 3391797)) (node (node (lf 1171471) (lf 8264961092519480180776) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 130855037943876) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 734173611149213724)) (node (node (lf 118208171532435) (lf 8855301942174068244526) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 129755526299716) (lf 516157) (lf 516157)) (lf 108807456308923179341512744) (lf 12214255651)) (node (node (lf 8412526037914533249156) (lf 1080987063388209224) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15503909063) (lf 7986667575) (lf 6715398548333900709904))) (node (node (node (lf 7305658333200028598407) (lf 6715371534432717832222) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 7969741118750436147220) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1777753) (lf 3547567)) (node (node (lf 96217938911367) (lf 8855401018067335692328) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 134156257230956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925351) (lf 810737553727979550)) (node (node (lf 118757323341960) (lf 7527136372163099492404) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094074925) (lf 127557845188696) (lf 4094074925) (lf 4094074925)) (lf 132507057873069) (lf 1597512)) (node (node (lf 8486285992611741450374) (lf 82472499068936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758980235) (lf 7852466233) (lf 864770298124697616)))) (node (node (node (node (lf 1597573) (lf 86871887822876) (lf 1597573) (lf 1597573)) (node (lf 3825541129) (lf 7969876220142187741192) (lf 3825541129) (lf 3825541129)) (lf 16040681615) (lf 3547567)) (node (node (lf 42333143932939) (lf 7527091324072197799966) (lf 42333143932939) (lf 42333143932939)) (node (lf 3154485265) (lf 91270471270436) (lf 3154485265) (lf 3154485265)) (lf 1827027) (lf 3514795)) (node (node (lf 14161191059) (lf 864785692092792876) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 135251071254566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16443613413) (lf 783720904101576748)) (node (node (lf 1288081174635470862) (lf 12214403126) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 12953575607) (lf 7584211049) (lf 7084252365015470014480))) (node (node (node (lf 9463472261) (lf 7895990175650529263644) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 81373255860236) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 48933972254741) (lf 3522847)) (node (node (lf 112710479126669) (lf 6420241649148895789096) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583637521) (lf 1507384) (lf 7583637521) (lf 7583637521)) (lf 6510338135) (lf 3408255)) (node (node (lf 1237015) (lf 810743596075876398) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 9002983986652628320312) (lf 4362543145) (lf 4362543145)) (lf 16577847527) (lf 98960878886964)) (node (node (lf 88253503491431971867082756) (lf 963875879145603136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1614019) (lf 2007157) (lf 756683907872915472))) (node (node (node (lf 2617434119) (lf 105563585773596) (lf 2617434119) (lf 2617434119)) (node (lf 7315234829) (lf 118756651761676) (lf 7315234829) (lf 7315234829)) (lf 122610110881991) (lf 3408183)) (node (node (lf 87420906365067) (lf 7527136365566029725736) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 127556637229126) (lf 64324987297813) (lf 64324987297813)) (lf 193520556818520) (lf 864780749122306076)) (node (node (lf 7896026205551422750854) (lf 963865983540953134) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371881738282) (lf 8560262135479863541828) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1080992019110461608) (lf 105558753960000)) (node (node (lf 88859811084653856798556166) (lf 117661435084876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48933166964805) (lf 135805928259766) (lf 8855220860888101011472))) (node (node (node (lf 9731907719) (lf 92369580261406) (lf 9731907719) (lf 9731907719)) (node (lf 3154436111) (lf 118757188632596) (lf 3154436111) (lf 3154436111)) (lf 6510288983) (lf 3375445)) (node (node (lf 6420178585566483398790) (lf 131952670539816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 8560036937906308562980) (lf 1499191) (lf 1499191)) (lf 1990891) (lf 878307491057238046)) (node (node (lf 118759605043336) (lf 105565196386356) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953559213) (lf 129757942218856) (lf 12953559213) (lf 12953559213)) (lf 1080994218402152620) (lf 117653516222531)) (node (node (lf 2751782949) (lf 1114120) (lf 2751782949) (lf 2751782949)) (lf 1679437) (lf 1693418338862694456) (lf 918813493921644560)))) (node (node (node (node (lf 1597575) (lf 756690504942682140) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 8560181037701221892104) (lf 92919941079177) (lf 92919941079177)) (lf 130856783528134) (lf 3211543)) (node (node (lf 42333143932933) (lf 105563719991326) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583686697) (lf 127554355527716) (lf 7583686697) (lf 7583686697)) (lf 1810525) (lf 3285391)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 107764488110136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443547813) (lf 1080958479508570156)) (node (node (lf 122058542669974) (lf 12214501430) (lf 122058542669974) (lf 122058542669974)) (lf 12819292319) (lf 16175194345) (lf 85771570872336))) (node (node (node (lf 10000375941) (lf 7084360458003596869660) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 118756651761676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 102762089264516544363790356) (lf 3326245)) (node (node (lf 112711552835717) (lf 94569274638376) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 130854232637496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 6376054815) (lf 774708755769425936)) (node (node (lf 12282159251) (lf 819750795330633774) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 9076843020541638803512) (lf 106115288719529) (lf 106115288719529)) (lf 16577781927) (lf 13087703092)) (node (node (lf 95119098552453) (lf 8855446067257749012544) (lf 95119098552453) (lf 95119098552453)) (lf 46734412161093) (lf 16443654324) (lf 6420241635954756255760))) (node (node (node (lf 11208302727) (lf 112160655638556) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 90169483231246) (lf 130303739125901) (lf 130303739125901)) (lf 135804116164807) (lf 3391803)) (node (node (lf 96216999387271) (lf 8855301938875533361192) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740181) (lf 1900648) (lf 101716973740181) (lf 101716973740181)) (lf 123709958095064) (lf 85767544659996)) (node (node (lf 12416376969) (lf 8855446057362144362542) (lf 12416376969) (lf 12416376969)) (node (lf 1564851) (lf 129755660517446) (lf 1564851) (lf 1564851)) (lf 131957033566376) (lf 12886237248)) (node (node (lf 96218610196615) (lf 1080981565829988436) (lf 96218610196615) (lf 96218610196615)) (lf 48933166964745) (lf 7986913385) (lf 810727103401459728))) (node (node (node (lf 92918464454789) (lf 8264916051025648255006) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 9076843000750429503508) (lf 61026049777679) (lf 61026049777679)) (lf 5973385289) (lf 3424599)) (node (node (lf 1140973577) (lf 8855220876281263800364) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 8707836070477622345764) (lf 65424633159703) (lf 65424633159703)) (lf 1990819) (lf 89620801552414)) (node (node (lf 1279072875734867988) (lf 12080283700) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12684992669) (lf 130857722298476) (lf 12684992669) (lf 12684992669)) (lf 1957999) (lf 1597524)) (node (node (lf 3825541159) (lf 6789140484234552836104) (lf 3825541159) (lf 3825541159)) (lf 112713566560397) (lf 210014640521278) (lf 9664364560)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084324429206577840156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 130851011411976) (lf 128104447402121) (lf 128104447402121)) (lf 130856783495310) (lf 3440925)) (node (node (lf 112709673787531) (lf 918821191039942686) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362444841) (lf 107763280150566) (lf 4362444841) (lf 4362444841)) (lf 6241820749) (lf 3424633)) (node (node (lf 10537312403) (lf 1008900880974118956) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 118759604551736) (lf 31339772813353) (lf 31339772813353)) (lf 7986864231) (lf 95668450951214)) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (lf 1441187619047702584) (lf 7986913395) (lf 6715326490739862650896))) (node (node (node (lf 13221666949) (lf 7084369465202851627036) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 7969732107153134878732) (lf 11745452171) (lf 11745452171)) (lf 48934106488855) (lf 3244331)) (node (node (lf 7527046280383705464964) (lf 7084360464600666636328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1605700) (lf 12282388627) (lf 12282388627)) (lf 15101321375) (lf 79170474893328)) (node (node (lf 14429708439) (lf 7527136368864564609070) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 7969885260326791331908) (lf 12953526453) (lf 12953526453)) (lf 7584161865) (lf 107214598209590)) (node (node (lf 125906229502117) (lf 131948912214088) (lf 125906229502117) (lf 125906229502117)) (lf 1026932878448541828) (lf 2023543) (lf 774698305577123856))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 118756785979406) (lf 130304812884109) (lf 130304812884109)) (lf 9076798002144061571222) (lf 3375425)) (node (node (lf 11745239183) (lf 11274879016) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025317) (lf 2015350) (lf 134702591025317) (lf 134702591025317)) (lf 1925349) (lf 10940022812)) (node (node (lf 14563844233) (lf 8264961099116549947444) (lf 14563844233) (lf 14563844233)) (node (lf 1548349) (lf 8560262136579375169606) (lf 1548349) (lf 1548349)) (lf 15906726059) (lf 117653516124227)) (node (node (lf 100617059360903) (lf 123159664394326) (lf 100617059360903) (lf 100617059360903)) (lf 57729259970569) (lf 7986815033) (lf 7527091316375616405520))) (node (node (node (lf 1006739467) (lf 783713202218582046) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 127553416003606) (lf 855780147877691534) (lf 855780147877691534)) (lf 778333) (lf 3440987)) (node (node (lf 79724123619464) (lf 810742496564248620) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 9076843009546522525732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315693637) (lf 963857187447791646)) (node (node (lf 103364630315148) (lf 131953475846196) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362592287) (lf 135256305746036) (lf 4362592287) (lf 4362592287)) (lf 132507192090799) (lf 15033172035)) (node (node (lf 57728185999399) (lf 6789149491433807593480) (lf 57728185999399) (lf 57728185999399)) (lf 130306960629901) (lf 1966304) (lf 6198817663272125448220))))) (node (node (node (node (node (lf 1138821) (lf 711654507863588892) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 8707691939896383438856) (lf 31338833158153) (lf 31338833158153)) (lf 1062970472097415308) (lf 3260675)) (node (node (lf 13624270987) (lf 8264952079822667284510) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 135249997512726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827037) (lf 3408225)) (node (node (lf 3422740499) (lf 7896026213243641315372) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 108862791794726) (lf 135801968418983) (lf 135801968418983)) (lf 16443580645) (lf 864783498371137576)) (node (node (lf 1288063580368977934) (lf 8265006136212335362102) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228243487) (lf 9076897081329353392216) (lf 4228243487) (lf 4228243487)) (lf 1080995317913796782) (lf 6420169578360718196752))) (node (node (node (lf 2483134469) (lf 7084333436405832597532) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468516) (lf 9003056017858387312648) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 16309182611) (lf 3408159)) (node (node (lf 95117487743109) (lf 117658348077086) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583670289) (lf 134151559610406) (lf 7583670289) (lf 7583670289)) (lf 14832738461) (lf 3416479)) (node (node (lf 12147925125) (lf 123156845821996) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542185) (lf 135252279214136) (lf 35737953542185) (lf 35737953542185)) (lf 16577798375) (lf 13087653934)) (node (node (lf 1400995) (lf 918839882737614912) (lf 1400995) (lf 1400995)) (lf 581699) (lf 16577880243) (lf 6420223621556246741008))) (node (node (node (lf 2617319431) (lf 864776895999770652) (lf 2617319431) (lf 2617319431)) (node (lf 7315234859) (lf 8707691942095406694412) (lf 7315234859) (lf 7315234859)) (lf 119311441748167) (lf 3424565)) (node (node (lf 25840603766799) (lf 8855256902879259574312) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579237) (lf 134153572876356) (lf 31339638579237) (lf 31339638579237)) (lf 1585320401457348696) (lf 756694358065217564)) (node (node (lf 118209782145171) (lf 105564793733166) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 130855037943876) (lf 499763) (lf 499763)) (lf 132506789404841) (lf 12215148598)) (node (node (lf 8412526040113556504708) (lf 15033172040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14430036103) (lf 7986667575) (lf 7084333429808762830864))) (node (node (node (lf 40134926016521) (lf 7084306415907579953182) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763625100) (lf 101165002326036) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 53332287348821) (lf 3293509)) (node (node (lf 10671480967) (lf 117659019165736) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 135255768875116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990887) (lf 819744752982736926)) (node (node (lf 118759605059732) (lf 864790090139303988) (lf 118759605059732) (lf 118759605059732)) (node (lf 4094074909) (lf 129756868477016) (lf 4094074909) (lf 4094074909)) (lf 132507057823917) (lf 112163272949836)) (node (node (lf 8486322021408760414342) (lf 90169080578056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1925323) (lf 7047159865) (lf 864770298930003984)))) (node (node (node (node (lf 1138823) (lf 6715371533333206204444) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 8560172030501967134728) (lf 7046897705) (lf 7046897705)) (lf 14966907023) (lf 3178761)) (node (node (lf 24740957921293) (lf 819741999237611550) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583686701) (lf 101166076067876) (lf 7583686701) (lf 7583686701)) (lf 1827019) (lf 3539297)) (node (node (lf 14161207443) (lf 7896071249239915102252) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9002983976757023670310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906676933) (lf 810742501865848876)) (node (node (lf 10551960982613777367054) (lf 918834385179476022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12953575599) (lf 7584194665) (lf 702640711539064848))) (node (node (node (lf 10000343173) (lf 8855220867485170778140) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962452104) (lf 90169349013516) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 64327403610133) (lf 3178789)) (node (node (lf 112711552868493) (lf 7084324435803647606824) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583834129) (lf 118759604551736) (lf 7583834129) (lf 7583834129)) (lf 794719) (lf 3441023)) (node (node (lf 47832447049751) (lf 8264952088618760306734) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 9076770962947600744504) (lf 106115288719541) (lf 106115288719541)) (lf 16040911047) (lf 963869287243235380)) (node (node (lf 88255274378863047984037892) (lf 1080969471202066496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630403) (lf 7852433461) (lf 7895963147455695224848))) (node (node (node (lf 4765048839) (lf 918820090991411228) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 129751768203276) (lf 59926403915789) (lf 59926403915789)) (lf 135804250415303) (lf 3424567)) (node (node (lf 96216999387275) (lf 864783493069537320) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 134153707094086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 193520556802136) (lf 89620667236380)) (node (node (lf 10134659209) (lf 1080959575597416494) (lf 10134659209) (lf 10134659209)) (node (lf 1564861) (lf 9003056050843736145988) (lf 1564861) (lf 1564861)) (lf 1080992019110461608) (lf 107215269298240)) (node (node (lf 88859811120682653817520134) (lf 123158993305676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 57729259987013) (lf 135805928128694) (lf 95667175669776))) (node (node (node (lf 92918464454791) (lf 6420241643651337650206) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449468967) (lf 127553281785876) (lf 7449468967) (lf 7449468967)) (lf 5973401673) (lf 3391829)) (node (node (lf 1187857) (lf 7084333445201925619756) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 9002758795676143108132) (lf 31339772796951) (lf 31339772796951)) (lf 1925315) (lf 89620801454110)) (node (node (lf 1286173) (lf 12080185396) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 130857453863016) (lf 12953559197) (lf 12953559197)) (lf 1080994218401956012) (lf 123156241842260)) (node (node (lf 31338833174565) (lf 127552476479496) (lf 31338833174565) (lf 31338833174565)) (lf 59928551661581) (lf 1693418338057388088) (lf 9664266256)))) (node (node (node (node (lf 1204363) (lf 92369446043676) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 118756383326216) (lf 128104447402149) (lf 128104447402149)) (lf 122059348295822) (lf 3277079)) (node (node (lf 42334217805837) (lf 918821190503039006) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461201) (lf 129753378816036) (lf 4362461201) (lf 4362461201)) (lf 6510321749) (lf 3342703)) (node (node (lf 29139004465171) (lf 11543314476) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 8560172056890246201400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369543845) (lf 11544059948)) (node (node (lf 122058542669966) (lf 8265105215404137693238) (lf 122058542669966) (lf 122058542669966)) (lf 12819226783) (lf 16175177961) (lf 6198817656675055681552))) (node (node (node (lf 11074117765) (lf 810733699665920028) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 129751768203276) (lf 11745468587) (lf 11745468587)) (lf 102762974726248130400632852) (lf 3162407)) (node (node (lf 112711552966797) (lf 7084333443002902364200) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 134152767569976) (lf 12282405043) (lf 12282405043)) (lf 778271) (lf 783715955024183312)) (node (node (lf 14429642899) (lf 7896026214343152943150) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 9003074058645175894072) (lf 12953526455) (lf 12953526455)) (lf 15503777959) (lf 864791194952532022)) (node (node (lf 125905692598437) (lf 123158187999296) (lf 125905692598437) (lf 125905692598437)) (lf 97926681115943859833552900) (lf 134706416615604) (lf 6641602564839673528336))) (node (node (node (lf 13355786375) (lf 1080949679992766492) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 101164599672846) (lf 103915460010125) (lf 103915460010125)) (lf 135804116066455) (lf 3506491)) (node (node (lf 9731956871) (lf 105564391079976) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573477) (lf 1933420) (lf 134702322573477) (lf 134702322573477)) (lf 876611) (lf 963859940924637212)) (node (node (lf 14563860617) (lf 123156980039726) (lf 14563860617) (lf 14563860617)) (node (lf 1564843) (lf 130855172161606) (lf 1564843) (lf 1564843)) (lf 7449976939) (lf 12885450816)) (node (node (lf 127005338443943) (lf 14362001492) (lf 127005338443943) (lf 127005338443943)) (lf 57729259986953) (lf 7986913369) (lf 8264952072126085890064))) (node (node (node (lf 11342520453) (lf 94568603549726) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971407) (lf 108861718052886) (lf 131403384971407) (lf 131403384971407)) (lf 6510288969) (lf 3490135)) (node (node (lf 1140957193) (lf 95669054717996) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855654) (lf 9002983975657512042532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8929278100447367282850) (lf 86867056287774)) (node (node (lf 1279072875734867980) (lf 8265105214304626065460) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 864795044384964764) (lf 134156257230956) (lf 864795044384964764) (lf 864795044384964764)) (lf 7584210991) (lf 14362632278)) (node (node (lf 2751782921) (lf 8560027915313891016712) (lf 2751782921) (lf 2751782921)) (lf 130306960629957) (lf 210014103650366) (lf 117657408552976)))) (node (node (node (node (lf 1089541) (lf 774704903452196892) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 134149546344456) (lf 128105521160357) (lf 128105521160357)) (lf 1071978770662473870) (lf 3473693)) (node (node (lf 95118293049483) (lf 112160789856286) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020234769) (lf 1359910) (lf 3020234769) (lf 3020234769)) (lf 6241820701) (lf 3449251)) (node (node (lf 12147925139) (lf 1080958476085788716) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 127555697705016) (lf 3825655861) (lf 3825655861)) (lf 7449927719) (lf 95668451049518)) (node (node (lf 352291) (lf 131953610063926) (lf 352291) (lf 352291)) (lf 12953575609) (lf 16577896691) (lf 7526983229984559317008))) (node (node (node (lf 13221798021) (lf 819740898920677404) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 7231871351402665394188) (lf 15771984011) (lf 15771984011)) (lf 65426915254295) (lf 3178801)) (node (node (lf 7527046286980976582794) (lf 8264952085320225423400) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 118760409858116) (lf 16308953267) (lf 16308953267)) (lf 1827031) (lf 1080953530431176720)) (node (node (lf 12282159239) (lf 864786791604420654) (lf 12282159239) (lf 12282159239)) (node (lf 12416622761) (lf 8560181070686570725444) (lf 12416622761) (lf 12416622761)) (lf 7584161833) (lf 963870381587324982)) (node (node (lf 6641602578041397330052) (lf 688200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125357547602052) (lf 974963) (lf 774698306382430224))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 107762072190996) (lf 846771849111306380) (lf 846771849111306380)) (lf 9076770979996205891734) (lf 3408193)) (node (node (lf 96217938911371) (lf 112161460944936) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460757) (lf 127557845188696) (lf 134702859460757) (lf 134702859460757)) (lf 1990885) (lf 10469531676)) (node (node (lf 14564139157) (lf 8855256909476329340980) (lf 14564139157) (lf 14564139157)) (node (lf 4362575925) (lf 9002983994349209714758) (lf 4362575925) (lf 4362575925)) (lf 16040943787) (lf 117660831105096)) (node (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (lf 57730333745161) (lf 7986683961) (lf 819734302656217104))) (node (node (node (lf 9597722763) (lf 7895990176750040891422) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 135249997512726) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 761939) (lf 3490139)) (node (node (lf 9731948684) (lf 8264952087519248678956) (lf 9731948684) (lf 9731948684)) (node (lf 101717107957927) (lf 9076897052742051069988) (lf 101717107957927) (lf 101717107957927)) (lf 7315693605) (lf 10940039198)) (node (node (lf 120956816359564) (lf 864791188845625398) (lf 120956816359564) (lf 120956816359564)) (node (lf 532543) (lf 9003056061838852423768) (lf 532543) (lf 532543)) (lf 16175194343) (lf 15033983072)) (node (node (lf 57727112241161) (lf 91268592222216) (lf 57727112241161) (lf 57727112241161)) (lf 1062970472097464516) (lf 1966272) (lf 6346391615862070296604))))) (node (node (node (node (node (lf 1204357) (lf 7526983236581629083676) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 7305793433487435923464) (lf 57728185999397) (lf 57728185999397)) (lf 16040681671) (lf 3350935)) (node (node (lf 909820592747806859) (lf 8855247890182446678046) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3154485289) (lf 9076770944255903072278) (lf 3154485289) (lf 3154485289)) (lf 1810643) (lf 3440993)) (node (node (lf 10134659219) (lf 8264961094718503436332) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 118758396592166) (lf 135802505322663) (lf 135802505322663)) (lf 15638241477) (lf 918826693899681832)) (node (node (lf 1288081172555022350) (lf 105565330604086) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516143) (lf 9076897090125446414440) (lf 516143) (lf 516143)) (lf 1974385) (lf 6641530507245635469328))) (node (node (node (lf 2483200005) (lf 783712101901647900) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 9076842994153359736840) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1089988771729391762) (lf 3440927)) (node (node (lf 112709673787525) (lf 123155906297886) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362412049) (lf 107764488110136) (lf 4362412049) (lf 4362412049)) (lf 123160135041180) (lf 3359103)) (node (node (lf 99516339626117) (lf 131952938975276) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 8560262128882793775160) (lf 4362543157) (lf 4362543157)) (lf 15638257863) (lf 819754099167117364)) (node (node (lf 1466531) (lf 7896125303430559924288) (lf 1466531) (lf 1466531)) (lf 614467) (lf 16309182643) (lf 6715371526736136437776))) (node (node (node (lf 1543626759) (lf 7896071240443822080028) (lf 1543626759) (lf 1543626759)) (node (lf 3020201997) (lf 7969876222341210996748) (lf 3020201997) (lf 3020201997)) (lf 135804250415315) (lf 3522869)) (node (node (lf 25840603750407) (lf 100066832859176) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638464533) (lf 1622086) (lf 31339638464533) (lf 31339638464533)) (lf 1585320401457348696) (lf 783715955829489692)) (node (node (lf 118208171532423) (lf 11677532206) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 134153572876356) (lf 516147) (lf 516147)) (lf 132506789388457) (lf 13087719478)) (node (node (lf 1368103) (lf 16107044936) (lf 1368103) (lf 1368103)) (lf 127008023044231) (lf 135805189939383) (lf 783705505637187600))) (node (node (node (lf 9740061023700435124228) (lf 8264898036627138740254) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 7969876226739257507860) (lf 1433647) (lf 1433647)) (lf 48934106603593) (lf 3391821)) (node (node (lf 11745222791) (lf 8855446054063609479208) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 134156391448686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892547) (lf 878301993499017246)) (node (node (lf 972878684649324680) (lf 7896071253637961613364) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4094009373) (lf 134154915053656) (lf 4094009373) (lf 4094009373)) (lf 132507057627309) (lf 13691543628)) (node (node (lf 8486322024707295297670) (lf 91268592222216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1663115) (lf 1693418338862825560) (lf 8855301925681393827856)))) (node (node (node (node (lf 1204359) (lf 7084306414808068325404) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 108860778528776) (lf 7046766601) (lf 7046766601)) (lf 16040648847) (lf 3211529)) (node (node (lf 42333143965709) (lf 100066161770526) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362461225) (lf 1343524) (lf 4362461225) (lf 4362461225)) (lf 1728715) (lf 3342691)) (node (node (lf 14161436819) (lf 8265006130714777223212) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 9003056034351061729318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906676901) (lf 819749701120606252)) (node (node (lf 104464276177038) (lf 112162400469046) (lf 104464276177038) (lf 104464276177038)) (lf 12953575583) (lf 132507192107241) (lf 7526974222785304559632))) (node (node (node (lf 11074084997) (lf 95667980976156) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 101164465455116) (lf 1400875) (lf 1400875)) (lf 64327135043605) (lf 3195173)) (node (node (lf 95118293049477) (lf 8264916056523206393896) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161132335144) (lf 127555697705016) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 6510338079) (lf 3506559)) (node (node (lf 10256777044238822162438) (lf 98967723868206) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974313) (lf 8707908139066776682552) (lf 101717107974313) (lf 101717107974313)) (lf 16040911015) (lf 1008905283517022260)) (node (node (lf 88255274414891845003001860) (lf 12885590080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1663171) (lf 16443654372) (lf 8264898028930557345808))) (node (node (node (lf 9597689991) (lf 85767544700956) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 134149814779916) (lf 95119232770189) (lf 95119232770189)) (lf 119311441649815) (lf 3506487)) (node (node (lf 9731956875) (lf 7896071247040891846696) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 135253218738246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101321433) (lf 85766739353628)) (node (node (lf 12416376981) (lf 11677630510) (lf 12416376981) (lf 12416376981)) (node (lf 1548467) (lf 118760544075846) (lf 1548467) (lf 1548467)) (lf 128108541542568) (lf 963877535526600768)) (node (node (lf 88859811120685952352403462) (lf 131955086458956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 40136939708425) (lf 1112522164304265398) (lf 6715425569931664982032))) (node (node (node (lf 11342520455) (lf 7084324430306089467934) (lf 11342520455) (lf 11342520455)) (node (lf 7449468943) (lf 134150351650836) (lf 7449468943) (lf 7449468943)) (lf 53332287332425) (lf 3539285)) (node (node (lf 9346855575561) (lf 783720898799976492) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 8560118002699601379364) (lf 31339772698647) (lf 31339772698647)) (lf 1925283) (lf 86866250981406)) (node (node (lf 1279055281468375052) (lf 112162266251316) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685058221) (lf 134155988795496) (lf 12685058221) (lf 12685058221)) (lf 1067481769849749676) (lf 1335380)) (node (node (lf 22542605918217) (lf 134149546344456) (lf 22542605918217) (lf 22542605918217)) (lf 12249052438445024641036) (lf 1693417238545760312) (lf 112159850332176)))) (node (node (node (node (lf 1335435) (lf 6420241642551826022428) (lf 1335435) (lf 1335435)) (node (lf 101716168335497) (lf 127552476479496) (lf 101716168335497) (lf 101716168335497)) (lf 130855441318030) (lf 3375389)) (node (node (lf 86321394720907) (lf 86867056328734) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583834159) (lf 134151425392676) (lf 7583834159) (lf 7583834159)) (lf 6510321741) (lf 3482023)) (node (node (lf 29139004465157) (lf 112161729380396) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 9076680890955053170744) (lf 1515577) (lf 1515577)) (lf 9003074085041038983332) (lf 13087637548)) (node (node (lf 999903581552427150) (lf 8855401025763917086774) (lf 999903581552427150) (lf 999903581552427150)) (lf 864796144030826654) (lf 132507124990184) (lf 6346391609265000529936))) (node (node (node (lf 13221601413) (lf 810733700471226396) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 134149814779916) (lf 11611234443) (lf 11611234443)) (lf 1761367) (lf 3211559)) (node (node (lf 6346382602072256233604) (lf 8264925063722461151272) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 135252279214136) (lf 12148170899) (lf 12148170899)) (lf 15101321431) (lf 864780748316999696)) (node (node (lf 10671546503) (lf 100067235512366) (lf 10671546503) (lf 10671546503)) (node (lf 12416639145) (lf 9076897063737167347768) (lf 12416639145) (lf 12416639145)) (lf 9076870068535266164902) (lf 878307492667850806)) (node (node (lf 99517145063557) (lf 112155823800392) (lf 99517145063557) (lf 99517145063557)) (lf 125358017388738) (lf 134706416615604) (lf 6715389541134645952528))) (node (node (node (lf 10134610055) (lf 10469670940) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 1163278) (lf 130304812884133) (lf 130304812884133)) (lf 9076798002144061571270) (lf 3522875)) (node (node (lf 96217938927759) (lf 963862685005971496) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573461) (lf 1949806) (lf 134702322573461) (lf 134702322573461)) (lf 106994141370981130044981282) (lf 963856087936163868)) (node (node (lf 14564139159) (lf 131953073193006) (lf 14564139159) (lf 14564139159)) (node (lf 1466539) (lf 134153707094086) (lf 1466539) (lf 1466539)) (lf 7449960491) (lf 5637734467)) (node (node (lf 100616656707719) (lf 15033172052) (lf 100616656707719) (lf 100616656707719)) (lf 57730333745221) (lf 7986913337) (lf 98965710602256))) (node (node (node (lf 11342585993) (lf 7084333437505344225310) (lf 11342585993) (lf 11342585993)) (node (lf 131403384938639) (lf 1228822) (lf 131403384938639) (lf 131403384938639)) (lf 15101272279) (lf 3359067)) (node (node (lf 79724190736521) (lf 6715425585324827770924) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 8707908128071660404772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047258181) (lf 107212987596830)) (node (node (lf 10478164998020038557708) (lf 117659824472116) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564735) (lf 134156391448686) (lf 1564735) (lf 1564735)) (lf 13503521126143666995246) (lf 14362001475)) (node (node (lf 7046766631) (lf 8707601867903835865096) (lf 7046766631) (lf 7046766631)) (lf 121509793800333) (lf 1720439936224313406) (lf 123154966773776)))) (node (node (node (node (lf 1409359877) (lf 7895981168451274506268) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 135249057988616) (lf 128104447385737) (lf 128104447385737)) (lf 5839167571) (lf 3490077)) (node (node (lf 112710479093899) (lf 963857187447930910) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583670313) (lf 118758396592166) (lf 7583670313) (lf 7583670313)) (lf 6241755165) (lf 3539321)) (node (node (lf 99516339626131) (lf 11543412780) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558569) (lf 129754720993336) (lf 35737953558569) (lf 35737953558569)) (lf 7986798631) (lf 963865988708352046)) (node (node (lf 417827) (lf 918839882200711232) (lf 417827) (lf 417827)) (lf 12953559225) (lf 16443662547) (lf 8264852992934283558928))) (node (node (node (lf 7231862348606289805445) (lf 819740899725983772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 91268860657676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 65426780905495) (lf 3195187)) (node (node (lf 7527046286980775231620) (lf 98967321215016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 127556503011396) (lf 16308920467) (lf 16308920467)) (lf 14967038111) (lf 10939924496)) (node (node (lf 14429642887) (lf 7896071250339426730030) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 118760409858116) (lf 12953526441) (lf 12953526441)) (lf 62129453998121) (lf 963877534855512118)) (node (node (lf 8412526040113757855906) (lf 1080981565829988424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1026932878448541828) (lf 974935) (lf 8855211853688846254096))) (node (node (node (lf 13355901063) (lf 6346436652957855711262) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674276) (lf 118757188632596) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9076798002144061472918) (lf 3506497)) (node (node (lf 10671480971) (lf 1080956277062533160) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 134154915053656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1876163) (lf 13087506460)) (node (node (lf 14564139145) (lf 100067638165556) (lf 14564139145) (lf 14564139145)) (node (lf 4362575917) (lf 9003056051943247773766) (lf 4362575917) (lf 4362575917)) (lf 1071986469458493610) (lf 1335368)) (node (node (lf 6715398561535624495238) (lf 131956428636256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1663051) (lf 7852597337) (lf 8264961079325340647440))) (node (node (node (lf 11476770955) (lf 95668115193886) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 9076545764274534137878) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 778323) (lf 3539291)) (node (node (lf 9731948680) (lf 98967589650476) (lf 9731948680) (lf 9731948680)) (node (lf 105015777091751) (lf 8560118003799113007142) (lf 105015777091751) (lf 105015777091751)) (lf 7852564517) (lf 10603749406)) (node (node (lf 120958896808084) (lf 7527136373262611120182) (lf 120958896808084) (lf 120958896808084)) (node (lf 4228309039) (lf 9076843038133824847960) (lf 4228309039) (lf 4228309039)) (lf 132507192058031) (lf 16107462768)) (node (node (lf 3825541157) (lf 8560036922513145774088) (lf 3825541157) (lf 3825541157)) (lf 990904631520952460) (lf 1835200) (lf 6641539521041959993372))))))
set_option maxRecDepth 524288 in
private def p20993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181635286048cab1a9433346538d52194a324c6a90c9108ce34c823285671a8c15944d78d1e135a241c67f0905194e33b84828c7f19f4241463b8cf2120a1a5c65506951816329834a856718fc15942338c7608ca000c6050001180e3018000992b13ac2b54c93894630da349c05f0d25073602681cc86270eb418941ad89fa06b2224c3b1089130661d58c1897a30e345e84c0b8756302a608c3ab182108fe0d2823e83c7068c0f141e1834607820e2c1a10389070e0d081c2837f06840df41c1834207020efc1a303bd0ee61d583b887930eb41e442c1834e0b02213c3b1084d06f60d081bc87770eac1dd430980ba0c2220dc53108352fc60308bf098130eac6044c9186ae0d5418642d78262006a132c2d706b10986130835104c9323e2448418991b044c0b2454383ee150a645c0db01f932261d6844d06252ed62428489082919661c88bb48c3f187c1a5868b0ca9085e029821718cd18e632c863885fb0bf41ac4c8787c2100a60bc52b0b91150e0cd826d0b16150a600c4ad182d0c260d183091801321624784608607068c181853303c1320e1f0841298cf068c633466d8d4a19b262ec10b0921316e62e85c880d3142c5f7401f803e01a234ec0e1003519ee0cd8c5a8ce7110424186730d3a19ea640c0810921319e2998c6698ff15642b44c7d8c1a019a30ac05f0c291036206849088370eb402f84550791105e20b848d083531ee2bb86958c72196434a45218a0e1482328c6a90ca20d2a183c527060d31e61b782e698ef16742e44be983462fa21dec3ab077918f6292854a8c6b18f431a4c7586a209ea16cc38b06160d3c1d042d385b20b4c1ac4c7387c21062638cc3f189531be081812e8c2b149c1d6861487ef0fdc1f98490860f141c2a44305860a0c1c1ac41e583460792636c52718d7141c2a74c69802a02fa633c30303c914861d5852098cb036c07f4c6382f204a2290c03b077907360cd8521039931861d585070779317e24683fc97a714ac5e98c5d89d6161262dc26d0395117e27585ae88bb1174245845e98b3033c07e4ba587562e92189c53100aa0f22188c31106a60c4a62bc5050a9d184634c86108d2713c42728615889e0f22174c6930c290b96174834f05c92fa60308be898ab315462b8a93040a2aba62bc20904222a3262ac9ed13d2081c4f245b9834200d40de45b387c210522b8c5b909ba16ca2b6c57109b615b2629c5ad135d314620d8413010a03aa627c07d016d313606f801a97ab15cc20945df87220c2a2a9c4d909b61612126c5df0aa62dba0d6c199004a09340d645df8bbe2f545b345df8bca177c5914c4b80fa03aa624c07d017517462ce85b48b9b173427285d0977b2ef424841e7834614cc0f34c4789423092622c38d17f131062428c40988712e42698c418912104a61fc4c1032530f62518c248caf1ac41a586630cad30ee17b86ad0c9b1a7432643bf875614441df4bf3872a2fca61cc38d0b0930de25d84d2986b01f405c4c33834a08dc00d4b85871a0e8259bc0d501fd0ede1d583b6965b2cdc2f085df16592cde59b85e5170930c61d58031077d30be15a8358964f175c2ea8b268d43068c29784f48c1b2e843064449821a1124213469189721052317c7d70b5a1fca307c62f0d46183a2a1c54303962e84348463d8d4218f2353c6a70d5219aa616c23504f530ae1d58031077916862d085ae8d370d841cd46098c121a6a614cc29154207ac5494c29840607dc5454c27833206b22cfc59f0b5d309625c84d28b3f167c2484c23846a020c0754c21946203060788a56817b02f400280c0974f0e4c5d34c1f8d121a2c32f4c1d8886306e5f28626983300ec1dc4c17899230562fa8c1397321a0a608c507076d303e15e8358981b0ad41864b6996d22c6c58e85d916492da65b48b630bba2dc25b4c5e50bb62da2605c50d07ea0efa604c515007a0eea319c6a30c5d181e3038632980f1284602c3e107fd2fee0d9801a8c1718ac264860b0d19188e5fd8622980715cc1404c018a6607925ffc1a303cd2e2e2518b8a97fb03a41404bfb8d521a0a5fcc23505012fde2078ac697eb0cfc5e84bf3898203a40ca4bf1834614d40f34bef8b3a16ba5f6c9df0ace24925f5c4a107fd191e305864697d314d40f246718d5219c25f3c6190d0919d6345867497cb18243394681894a19961b681808c6319943408630971b0dac5e54645894a2e3230dc6450d3a186a5f1c13b02d12f861be838712712f7e2ac856a97bb08d413e4bdb8a4a15225ecc5050b6213942a44bd789b2172a5eac5e11559154e55785e315b915462a884d90aa52f4e29585ca97a30dac1d04bcf867e0e825c9c33b17252f360d281a706b12f2e11a82629793175c2ea8aac978f0d4413e4bc58baa174c56e4bc38cba18663528618978306c41b7825c977f0d7c48a4bbd821a064a321c6a50c852eee1d783b109212ee6234841f08692ede20f8442976b0ad45d84bb386c221425d8c23506de0d625d7c371024605fa5d6c36f04c52eae15882f697530cdc0b44ba78272064a5d2c51107792e8e3168ba18d4218d2330c60b0cc1041e083801a973f196c5cec6a90c452e6e35786298d1618a25ccc6a90d4d2e5e1a7830c972b0ce45c9c36907412e461b7825e971f1a9c354865a971b02d45c5c3730301133624c836102e5132e266847b0995) (q (ReplayFast.packedGroup 6 0xfc41fa849085f30bec1a382f8880b00cc0bc8c6918c50116022840484af143c12b81c089ef13dc1eb85429be302b42b44def805214046134ded8ace02e26f4c0351bd1143628683b69bd705040b24de98a1e09640e04de7805601e26f2c0c30829378e25a818a973f2e7c1cd453580c214d23f5c3ad08251eee3f5878d012a1eea6f0c0311ab130c62868c309bbf0cf41114d298a52152a63ec4b51a511f9e0228c7d0cf51f2e3e587bf0f720a343f347bf85120a5c3df47cb8f661f2c15187c497472e8c33d4ddd812a1eca6edc4eb0add1a862ac86a089c7138c2b74dd9895e36da6ebc37b0735375604a81749ba707446e8c3370455373e0d281a304f5051e0a181470035373611d82809b970eac1d783fc9b9312b46b48c13098d05261c984bf0292064a6e3c4e509b216d26e2c3930272063a0c8c4bf027606426e1c4bf0276064a6e0c4991b6536fe24c8db317cf2f9c2634dbd893236cc6ddcbe7099136e6247848d08b536de0c586238c46131a6dacb99173a0e246c5818b0ae6030c20e4c85897a321420e4db386ce02340ba4db18b2209f26d7c4d909c615bc2cb406d80da03fa6c1c3891b0536b603b81009b57074c1114283866e075c111427f85060d5413f4d8786e2361a6d4c0db0b020a02353c4b30712107c24d85ad0d4d369e0e88310831b030c0c64da583a23246648827c9b4711dc61e4d438a12071268ec5f31a3a0c9c6a1469f8b7e1a7a6d0c4a3175d367e055817c9b3b14cc0f04d9b8236366621181109b2f0e345e74d95878a16ca6c9c02d00f1364602c81de9b1f2fa420b4d8d883619e41864d8b871212d42fa42d186c606a419482d09b130f9c0434d87824605ea6c2c38d1725195e2e082b10cae17ca665c5a5199517ae2f58d1d0be5360e5cd818c9807030c60141bf8a1e06fa6c0c49508e213126bfc0ab0d0135f61f083fc9af7160406d84188d3f107c23484428c8f191c34f4d5d87ce35726bcc1db0bbd35de2b2856309e935d603881009a9b12c46a64d7386fa17ca2adc38b0ab535c606d827a9adf0ccc1d04d6d83620adc16f4d6b973235a62568d149a930dcc054817b023604840358077186635226b3c41f0d4f11a42df84350d4e17ca6b2c4a109a5357e0528d5e9ac706c416f4d618a5215226afc0990035357606780869ab70ad41714d598a1a0ef26abc4b51a29355605681009717128c5c5817f0066027408d801a9aa7071c17a46278c9a189a6a8c52f03c1353e2e085f31a3a17a2687c3731a1d19be2c0827c8c4318843374d4d8b7e17ca687c4a31a1d213e238884e9a9302a40bd826304ba04846a44d4b84ba352628781c29a8f0cfc03781689a8b06c41704d438b5a17aa6a0c1c905e934fe15885c103920bd432686ad1a2926262e089889a7b16b44de4d3b890e309269ccca9080534de08982e49a6b11dc6124d3380b2006a698c4771a5f0f1409f845c84d309a417a4d2d8ace02b41314d2b89762e9a43cc387071221e2333c3950ccd34a61c485f31a4f2e6c0c54d2585ce348e1ab825e9a430e841aa825e9a3f17ac68ec6090d59346e1c682809a33128c65b4d178b8a17ca68ac3830b8217ca30ec61d07dd344e1b1849b012a344608c81768ccf035c351461d8cce187233ac6750d5d343e05481809a1b142c2d884eb0ad1342e01c81bc9a1304ac2dd830e9a0f074413d4d0589461992681c4a3030134062848cff805e0702083c057020d332e08482c08d130164665460f80b21a220d7c0350381019e10084ff0596019c30781ae99fb000c0e14c638066318a67dc1e30cb2079267cc037077133de1c58b928abb19741cd423f8aba08fa28ac515007a0ef267ac44b088a1242670c03b1749085610a8ce0881b1024206467b8a3a19ea679c5050a9133c615a830e8a6b14d40f14cef8a26070a676c2b507220c3a675c48508b533a628485270a9d339e09a811099cb14240e04caf8a4632ba671c02f04c13386294850903ca078c0e186590381337e28a81c299bb0dac1d08cdb86aa098a66cc5150381335e01883b899ab00bc0de4cd3897a31ca668c05500f114660918371094a05fa202c51903fa072a00fc04503fa007a200c40109121012667c5670b2d333660283e1090a104a665c2770a5e2ffa344c2770d1132fe21285a50221156e19a83a084a7094c2ad8cbe9993131c31d8684998f0ad416f4cc58a66078a661c48b091e10622bbc26f0aed33062718568997f01fc11f4c9b8a46326a308c4a107f9032630880c8997b00c465dc507077532e6292854e996f0db40bf4cb5871e063a659c41907c232c604080b8995f164c2a44cad8436014c03c4cab85760442347c68f15de07dc57446118c22180a654c48d09a5329e25d8190994b14346434c978062015464b4ca380aa19da650c03118c1327e1f18086993b13040c84c9b8a06163c2a64c998a5a0f2264bc3c909b20ef262dc48b091e1052593c3e700351aa62fc85508d4b025c00d46a38976065234cc4a302f91a5e2c985508d1f08340f98aea8d17309425c8c8e8d1314bc0f1467f897216ca33ec5030a9119e629a83c88cef149c1e445438a32150a295c52b18b5198e2e98b26835706640d541af833206ba1dac3a30769073e0cd81ce8397066c0e5462b8cc618aa310c6630c4118fe345863e8cd31a2c34446678d2e19a231dc6a50c75) (ReplayFast.packedGroup 6 0x3b8e2ce8dc70b9532461c881d106663b8c31486af1a2e362c2dd857319213b8e1998389096a378c0c480c302563b8c6834ee584fa0cdc771c3571c11300e1c88c029dc30c9c1cd42758576382211fc275047d30ee1c185c51876340276fc25d1a13143c6844edd846a2f2c76dc25f1db300d476bc5090385342601781c298072e745cc8d0906ae300a76ac50904c13b4e2948e249da30d9424e811902e5337e1bc839a98070e2460146278c3205ca01ec03d19bd0bde09684b305ee189c0c44ecf8a0a16c2766cecd12b60c944c24ecd86360c7c4b4461b8c360b3a677c26304be00d46774ecb802e002405c4ec9806a00cc16f49958b822652728ce510cb502ee006800301753b1e25a83890311378e1c48de29d870dc476149ff93fe17fa762ceb5005e0b7a4ffc33b13fd3b0e09181af1b0d3b0628285af09ca152a4ffc9ff1d7f0da45c24d378b5634da75ec5090a0a0b9262dc4bd18b53a5e0748e969d7715cc061827e9b1f363c13f4eb99c2e17d275bc1a5034609f2759c0e31d65349e6c58389096a349a75ac2df0a260702759c27f1b9a076c00d42f1870612d468b82f103113ac6019803505c9160e2c1828093cb27b44f381f113c908fe041823e9d5f18646d94ead8b3a2f5c2d74ab78b822ada755c675088106de2118490824f0dc409381b69d530b8c289859e835f144c0d782de9a1312d41c48b9d17323422289c2df0a260b8a1a5ce1d0c520d2a753c0c518f939465cc8d168c930494728427186fe2e6432482710ca13a9601b8c4e9d47312c0018c4e9d2b13045d34e678b86107c234812d088527fe4aa828b1cce24924fdc38f172527c64fd89f1040e27fa73cce791d2a27a25e1cbc3073530762e1841f09663072750cad115b210a455d4e9f9896000c61a4e9d826e32722c1c58303ca09ea6bcc13d1af10b561ab82d504bd39861b781b91cc13a6e1b781b91ce5391e2dd812b1c8d39ae2928e6b0b9512362468e99813a021a74bc58104fd3a5610781f515fd3a4e1a48c9c9d2316fc63e4e2f82460582301cd771c5e13d2119c2330c0539161c484b51c8a362a4cac5bf13293a3e1e68a0e9d1b16042fd4e6587123992745c2b5061537b66f6825c9d1331c40c74c239846312c1314e878b8231f2742c4bd08253a0e1ab825c9c5712f47154e818d56340273fc04f00f200140754e7d884e124273dc4b3071234040968e449cf339e40fd81f913d939e6550821113cd39de1c38d4c9cd713742a54e558982064c72a81948aeb0e142ba4e679cce26d419d8e6a9ce700ac12e4e6b9cd6399c4da8bd11ce5399611a827b17ba030c2b98e651bc539d60dd8d229ce723a414889549ce3014c6624e6f850209ec2978e6d80a60792735ce67136a33dc73588a71cce26d44cd85fb0b8231f406180c512aa2fe61c6858117f139ae73389b5071e2e52734c22d044a014c0f34e67873217fa2bac5751c3a39965cd8d8a9cc708d45fe4e0b8aca382a5fec39517f93986057825c9c9b35447264e5f80ba321272ec0b51cb712946434c5b98b6116272ccd9d17e2077c02e845c9c9b2fc46c8841682df044c0b74bfd8b022ff22f8c5731c9905be044816e84e309c42f84e578276059272ac1310691394e2b382609c5738ac22c41b7836e0b7a728c1b705c931b663684009c9f0d846314e4d818631ca725c04f00ae058a724c1570325385e70b86b09c8f345c722cb9b0311342668b8d090311390e0d38e2c9807362c6018de2832f04ec0cb4e4187da2c4a71fc493175d387625a8e1c85af04dc16b4c4d809e01e21a4c0e5189909c61a4827105e91a761c2818a81c7039c34e40dd81c6037271ecc4b0006312271dc5af05c138e62d782e2823f047c093801a9c6f04e40cb4e3586ae0d4417040dd81ba006a719c11d003538c615c85a880730b841718039038138be1f2855e9c5b0adc00d4e2b891e104a714c27d1c4a0a02713c035189d319e02c8c669c4b01640f24e23830205fc0198c489c43308c6258bc09c3f0ae41ac4e1d818a062a0c2c12d0309386e26e84d90b9d1fae1d787ea8b47168c27a4e1980a6077a70bc661073538561b781b11bee0b9a2bcc5790afa13d2709c1b10459384625e84189c170dbc0dd8d4f846a097a2bdc57b0afe13d26a4c3831a9d019e7028d48804f009c03347e783ea1f9a5d8c3e117612ede2558bb68f7f0a543df428380de0a0a6a2c36f1a89007e1ee801e8567067c1594233833a08ca6eac3671ba9345e25a8e0a9a030e0c68b4b2d897231ca595c4a1190d1a8e1c786a28ba72cb42e985db0bb22caa0cbc4c1032d0fd628783f499b300f466c4679843e3402030c0610cf138361c48b9d17323832707c38f1b85383625a8e0b031216ec095845a9bab127c6ea4e0b871217ca704c1d10bbd345e2588d1698c7127c6314197872a03a40cb4e078a62114c1e44ca5895a131a5d8cca507fd2e2e1b98b8a83ab075427a82b9176138160548d8683ab07542bf8bdc9c0712ac24c84c6983b30740c44e0186aa37fe1a6825e9bfb13046fdc0d90329304e2638c130be52ede2328bb69a0f0e446834df982720e4c1854df786ae0d3c0d8825e9a6709f4140807d1a65348e1b78d2305c1267e421808f133d150e2a184189beb016c6254df38a2a1002634c60b0315318e04781748a87312c02d841287eb00d412c81c485f7))) (q (ReplayFast.packedGroup 6 0x372a0a3c8ab06de3ddc7cf81471c42039c1fe4147999e159c1f084c101be03941c781930fd6104c5ca8147016631b21fecccf0ace0f847b28c2307fa016c6204e2f86de0cec5e88cdd18463a7c02b8e2e9f3f3e74710805b1882016407388ab1eee130c19d8fa10b2a08ac7ca8e9f1f3d3e8619d8cdd175e3a7a710c8ab1eee388419d8bd09c4322ac7bb8cf706de308c7108c4b0b2a36447cfcf5f0f620cec73c4f9d93f63dda0a3c6770a4e051c270854e9f370ec427884e70b9611825a5c36102e92cee59d8b4b079e2d6a7c8c1a504bd3dce30c865d1eb70df41cd4a11879a284259dc3d507b62cea624c7a51cee1eb2455c4c311560cf462485ff06d22f3c6cb8519172a3a8c7b28f5b0b2e08ac6ac8f891999339e2118ce690373dcc40d8295102d3dce150828b1049312626185ff06d222ac5e7833d018631247ca8f5f1b6e1f147c88f9b1f3a3dcc3cb4f9d9baa186434284ca9f373dcc3ce4f919ee61e0a7c6c475104d22ae26185ff06d20cec7ca8b9311560d4c1c68f5f1f1a3e4473c87b090bf12b426386830d0a2e7430c8f9b1bc605cc1b3885e9f37378c3fd4f9180b23e427ccc4710f553e5e0a08e8a9f2b0cec5d7812315463102526c249048e2932212c4251c713e460f184e51f213e4e60483b7183214441724f9180b2078c6c884d9056a00e62d780389f1f14342cb48ab9156313a3edcdc90fb5117e285845f0add31264558c489f1b3e342a7803909ca16ba7c6c5050a120b827c5c4951b910ff62ca8c6107f92a1e2e18a869f130e2c1c68bf09f0f11ac238889e9f0b131c3418685173a18646f181711b92200216ac36f05a91d9624b84950ec93e0e6ec8dc90dcd3e06381870585421c127bfcdc90f113df66e487a69ef712b46094f79893212543c84e7d856e39f26edc4dd1bb53dde26185fe9cfb0ae473e411f86e2390c17182e10342047a7bac4a507f93dce1c48dd89567068455947fd811e1ff27b8c71905161c427b7cf6d0d6a0a243594f6d85420a543854f6b814e006a67fc4991029143e2878cfe99cf0adc67344e389b2138a7b4c0f313d53d9e24c849710a53d96002800301d539061b782e298db31b42cb4e3382d605a408e814a9a4b126424a885695df390458f484f88ea213a575c46b10b12ba60198e329567068c1114a03969e2d8c1ea8a1493eb0dbc69249f386a60d341734865805a38ca3f3c2b705cd008654c89e915662a9c01087e690c32184432403f824a00fa4f8c36106be2082077ca57146203bc4f5480780aa00bc03c4623895e188c0c441fb8122023440341f9805e31320f6c1ed03f607e40f8820913e107ee0f6821103f627c20fcc9f303fa2ba20f6c1f913ea07b410289f093eb2bfc0f78a0283f32bbc57581f913e93d8e092811d06913d865698aab0bc22b627afca3101ea27aa7aec35706a20b9a6fbcdf7067a35127adc5950a8e0ef42004f59879213942134f57823a04940714f55856e3d52229c45308193d5608e81109ea7142465c4f51892e22727a7c35f0e291ee63d187b89e8b125c4d44e2d979a38b41ac4aa382d605842278478916b09bc1358aa28f8b11c43f947b98f8a1ee47a288ac8f8b23b445a829d0f8922ae7648eb10b42142c28285968f4722ac3d14f4d89ca13642d74f4b834221be0d3886e9c7711c44514ddf8362377a437c4f309c238ea432c86510ee0a1c4374c69895e0dec6344f49973e062a7a3c3851bb10dfe1bf8d409e8b0a1c14587a89b6f125c24a89c8913711c444d486d890e0442430c86d10c20a2442f486d851e0a6c43647b3895e0dec6db441d891e10722cec2e30b3a38e23d1c7a30f660a6c3d248ab85420a5415388aa9c73144c71c47a385120a3c3d147b985220a1c3dc4f4381b206427a0c00f000604a22dac4f109be16d279fc07701fd3cf61c98dfc837f33640df85b908013cee1e184609e3b16b478e4dfb89820e3c6fd4f2783a235c2306c2b11e4d01162dc8d0b02f5007e022860d003d3c6678c89789d9b3b3446188bd0632234279cc0af1e6f04840bd4f35802a003c07545a39776168c24842f787020bda799c0e704fd34461b2849d1a213cc60ef8e1900ba0582058c4a5024202c213ac13304e93cbe0968c3a9e5b04fc02781689a7f0c6c1c38d3e9e570d946a94c3f871e30fa70ec3871c3902c6058817c80c70f140314e9d86923a7400d4f29883e0ecc2184f2784620d8c3024e47872207441c484b51c12391c1864f2597be156477d4f2382322982790c1b504493c7e12e85590a1e15a278ec3650c363b4278dc017002203aa78cc5ad13ad3c5e1a782629e2b169c21182c09e270c6466f4ee7971e355a4c2c9851dce25a24c2c327063a2612788c1d107223992166c2b10599323e2428c8e9e1f07441c88bdc9d730df475c4f0d884a16a2785cdc30b99373e1ca80e91b9d3c2615f83589e0f005400380b89e0b0d747704d6f871635ba781c2b104e13c060d9807504593bfe0d081a30449186e08c861a9dfb00ac05c4efb89b2161277cc36b179f0e3c5e74ef785760c3a138c5c104e13b861be8ee09deb196c779cb991a99354e2e08d52850b2e745cc8de31b16030c2b982849aa70e0c18e82b1096a345c63e86570d5a030c117864d1aa609ea778c0c318f93bbe3558d4c9ddb16742e54eeb823216b41674ee9869e0c3a773c32112b5) (q (ReplayFast.packedGroup 6 0x1d1c30c817501120ffc2428ba689f7030c69344ed81d215cc3b985810e4a0e1c23887a685ff0cfc77a42799576167c56a40e985fe139c276858501d2137c1d683af182612e427d841504f209dc2b58e650e01304e27384ed0b0a03a461684630ae61df477d84ca85ff30b417f8c128e7f170439f4c138efa1d9427384ed0b0a03a461684630ae6304c3804efb8d062e646c5870081d30eb41d784c101d2105277ac36d07413b861ea8a0894eb29d45a84c1f983e0e6a764c47900513aa61d684bf027605247cd4e8f81ee05825dcc49d0b5a2ee273acf7302e510d676886210869399e2148a5e9bdf0df46f74d9f894a367a719c3cf13d927a64f48aa7079e2aa26f7c35d1dea3b82580c32303922c026f3caed03ea27e2556cadf155a0b245484dcb843e070a616c0290ec529e62168a78974712dc22c4b3d86d6348259dc38d18592b3e27e8de6955f09246f74a7d890a05fa528ce5d1729284e1238a50941b2cec1e983dd07b22cf24e1c3cb07a22832399c7730b5a1cca2cdc3d7142513ee2508dca887312e4248404d875e0ec401484cf09a21242014c3ad08720eb456389c3079e139c26f854f0a9232bc0f4859515ae27ac56a8221043e086c27d8aab151e2a74014804d1746166a0e5c049039529d61ed8e8e94bb0cc47cb4605833a067c302461d811e18724e1c3ab15750bfe26884cf17750bf617f82fc887b34ac785443993862b42216c42d14ea10f4567442d887610e453e4429885a29742148a60885b10b42158ac493872b4c1e88ac691b3080c0ff8aae8ab3156477d85688c7318e4473853b11b118e629e85411385166e12481ff184d0bce26185fa839f32240aa815f061d066e0cd859b05e6135c31c81ce9b07345c25a8d829c5f16fc49a473f8b7e1cfa6f3c249184d28ee1248a3a80a7014c017821300f1337e3fc85610fdd2a2e1b6817a8a9b148c2c9854c8d2b279410481fd151518d62388495194915de1908cde855f12ec1c78192839709bc0f9851d03961a542bb426d809a09b433d8635055d36d66268416876b00a41da4a65951e2c8c165c2cb14c936361a6834f083601841854d679e82364a318cdbb1bcd0ed631883b49a6715844594d1d86d6156a67fc5450b2d33f62658c1f1dc1339e1c48d4c99c312ac23584c698db0d940b94c49870e3dea0f0c1e103be136467e4c418966399a0c2c381030909d619b82748c930cf43244c15857e3c325e1ceb71a652ba625a8db4954712c46b346578706195a02fc05f1b1924c61be8d1c90c70e0c498451386c2144a3f5c68519491ede06c80fe8f5b141473a47a7895a3054263478f889e3da230ac4df09da15ba208c47508e226f2170c2e119c20b7a01ccdc91081008601085930986185401c833d04561a240d7ccf70bfd051e1a6830e8073130c7d08615004210442058147019e03542c884c3007217fc1b7885f1c0a2e4c66e8353015a129c5dd8ae91d5100e630a8147019e035426185ff06d22e4c08083531d9206bc08e8f4b003613c426f80388c2b03fc0a3403f837200fa010c4c3004217fa289cbc302e9082e08e8ce68043051c1b4833b1bf6040467b80ff00fa0354010816b1c663d2c6208ae880430da40a38101067603fc06a807d098600841f08f4b08f212f43f5841315d22a8a010c4c31f2a118c1b4814702020cec1d083531d9203fc06a837700fa33dc6fd80ed1ece02fc7a58ec9018601f47c18ae90a2638e416f83bb09ca06c47128dd910c6008410581f313cd051e26185ff0f1e048c30a85810b263e14717814706762ebc67b8161176a2fc42278e790456157c25687a70f2a1eac3d68c490cea399a3c7c6150afa16042c985731f0a118c717814709861e3c3db84bd0b6617fc69283c5067633dc5ff8e790456218c609c4af098e1a0c5cc8d8a8f6f130c2ff8e2f19ee31b40a3855e8f3703147a3478f898617fc30a85810b263e14717814719ee3d9c19d84630abe1e3c7098d511ef91e3e3c7879b0f6e12bc5f3461589863e8430a469b86f61a6a30ac4c30c2a17fa3edc4af0712304a3dbc7b71efe37543ed46158c2a33fc115814706d20e847c4841699ff130c67f85fe9efb39e47be4cff8c2a3e14231814719ee3afc20b8c8f0a6a2ebc73c8cff0abe3df2593c061082d1a76062869c8c2b3e140a384c31f32149c30a8f9f02c2049408e8479164e1384559854e964f0eb470883c5164d3e8619d85fe9f33164c20b4f91897a11627c2c1470abe1f14568441d891610727b4c05f079136ee0068003016d28862578dba942300dc1dd460381760602184c30908ad157e7b48a56847b08f42af423989ea08e43014a0b9676282c5088a209d6b13641e44e5d86a60d341704e2f8982051c2618195071e17fa2cfc3ed1461051e2cf836f028e16042c880c31eee38bc692833b19ee0e8466e838f0112308c02b816102d2044c23184ad1f0938be1b78e5d06760e841c78e2e9c7b07ac10089fc90bf06847c8459f9f3e051c208840b0b02164c2c880c31eee0da467b83a10d120d4c1c7822b1cf23d9475a81131c7a167c6928ea310be3d7c7cc459f9eea129466c82e10a22167a71ece3d1ebe1ec27cfc33b1eed38861be8c0090c737244314ccf9d6230d2636c7a10fea39ec3f04c41897a1faa3cdcdc90f351e3e24c84970f1d22ae1ed8b3e8f6f37243db43fd9882) (ReplayFast.packedGroup 6 0x47e0d081ab0022068c0d38df901da177c78d80c10b5a1c7406286f2818329541648a52804b03040d58ab28023004427084f30b5d00460d5802501da00240d28011034e068400b8a37156a2a5c05b8ced023e06b41ac817914c20b1c0e6c70d05421ca20d6c1a3154a0e4c1c881ac8357030419981ab01da2fcc7b78f708357030427084f3065e16c40d58333034606940e6839104fa16042fe41cd83462a9407681ad9e3629647b7826b0e3106ae060832f1a4d03060608c0d0e05030614e8708804b009407681ab03063c6c06041ab9d2a1bf2012c02519be2fcc0d586fd034e0cdc72341ab812202245c087070d021c12012c2c519be1c0c012832f06661c34388835d035606b45f986e109be068c0d28284835b337c381802506663db438841ab81da0e447b74025858a03b40d6870b004a0e4c3708f1b018a2952012c1a3058a2a640d08a8d19be13840d382eb061a0c2c012862d17420732012c0250356309c16184ff0ba22ad20d6c1a1058a2a340d18a9919be1c0c27784e1034e0bac1c88e09061a073431b8633035a2ac42c7856a839b073420d8aa88b1f068c0d28eff0b1e09f2363c30d09d213cc2e442c5858a0c5c07681a3034e1b1c186838b07223dbc38846c7858a0c5c27484f30b9216ec0d181a71bf21b840a085df1d4e1c2a1a5c24b048e2a52162c08d062e068c0d38df919fa1b0c162834b0bbe0c4436385bb1d4d0d2e66f8b81034e06841a582df029a2aca1a5c08d06d20a8436542c599fa023418b81a3034e37e40d086c91a7a1b34162814d0282055436a846d15220b1c52f42c586c61b0c18b80ed0346069c0d085df1e361b1c062823114a60b141a54d3d99be33f45c08317156533f60448d8719fa349e39885ad0edd340e1a6830a99fb02246c384e109e616dc0d08247152d33b61c5836d1799337e14e8c0c999b04e42e48314981b068c0d282a705220aac388870b0e260e343374b818e0602343624b3580ea06cc1114b2983a230322eacb811652175459a4b818bae17745c04cc599be1f02619cbe90025281e4e18a06985b003400180b8975704b418e85c307022eaa60ec46918392e7e5cf818898270ad419882e28903127c047851287df0fbc2408432980309bc6c54bfb81b232725e7c12b0ae639125e1c47307662af25dec5ad15452eee2828bee8d470db42518d030d4605fa588c4ab1621050e211814308b52e2e6a68b8f07551a8e15782ed0d451a76257869c971308d404e80e11b112d963418b9919cd19ee1b08e74886b127408c84348c2714942d284f485db01f4019800a830306541a68180856708d46ff8bdc8093012433d4105820a0bb41598613025d2c4624a84c6820f04cc09e83b08017002c083411f8016047a11cc00b04712bfe0058e4295fb002c7b14ae980163d5a525c00b1c59219600588649443002c74e42d780160b5a4f6c00b1d25279e0058eb28af3002c2bc496f80163952071c00b01c50d26005834881bb002c06e493180162f0a0eac00b03a91a8600586a08efb002c5c54763801635da2bdc00b0af51d760058d5e80cf002c0334759801630ca27ac00b09e9006e005801a8e9f08747a9474d805e372a3a4ccc5061e077a39fc6611e251cee4b788ff0ac225ea39bc529043639b237bc5911e491bae2d6891e8dcf13642e446a59a7a25b231ac10b177a0d340bf45b586c21264510817489db002c131825f00fa2fea1f6c35706a20b7a1d8c00b01363daa1d7c00b01461a921d6c5d716e9083e5b28a4b07da2cfa074c0e913da07d455040e9841e07dc4f340298246358a005c4ed0efa002c231802908e21d62005c0e90dd6002a074c5bb01d2002c37384ed0efa0eb41d785c10e7612f431a8ae90d0503a637383ad07621cda005c6e700160df4276877d01d20eb41d886f7092a3dec2dd85b50e6f05043b1473386ba33f2378c33119d91b9e27680e90dce3b2437846e78dce1bae57f8c7c8dcf16fc2768ec90eb916d607485c10dcd13c621f8ac889cf0d842bb40e981d20eb41d784c1082501362df89308017002c3a684f10dd60e24026877d092a002c07483ad08e237643118f7b018604ac2dd85bf09cd13c60058ea90e9e01343be849508ca32943418b9909e10136005804d0e9113c66808e950e6d139e642874e89bf196c6eb43fb8f6609bc3d343ab86c23d6a005c00b09da17ea009c38d17b9002e1d5836b01d2139c2ad800b071a08d46cb8e288017139c27883ab06d6156c2e584df0026002c5ff83fb071e383c5e78b930e7e070c2da87330756161c120839901d20eb45b08b8916222bf40f5826c87f70eac1b5855b15fe03a41d683af082612f41fd4aff818603a41d684168ee702a412e4765895a13223b1c4bd08c11c0675786848d1f1a3c0ff820303d62bfa30ac46b1b7d0d2e1c4834a87fb036c13f43fb8e7e31f438043ab8c2a03a41d683fd0c2a0eac2768763005218541fd8bbb097a11e23a3c38b1dd2156a1d5c0e9075a0eac666471786da156a30ac7170c2a2b5238bc71709be13b43be87630052118c3b284ad098a1a0c5cc8d690e8e002c67b81c504922a3a392ce3d151d1b7e0ad817e81d303a43be84ed809a1d8a074c0e90eca13b22cfc33517a10ffe0e1825e81d303a41d783ab07fe16447ba43ff8ae60ebc1d584ad0dbe126460084c906860e241c186850e02)))) (q (q (ReplayFast.packedGroup 6 0x2b6a162c4e909e6172c1628ada8d7b16fc56d469586e21a5235ac1b51a9d074e0e98f3286132fa418441b983722bfa359c22b005e0892064c04700f60322337ca7d032518b615d8d988c3f00b40a6801b0216116a309c03b197517d626c83ba89f70cd42e644ef88ee056c65f85c884730e4411c43478702187a1a1c11917710c7e1e989c28547069c3094143897e050a0c3c4b5030d09c6284874c83ab382c0ea42399d6e279a0e6c579047106ae28187ac834b12544704171983e131a07dc2bb0266177a05ac31d0be900660568e52801309c407d800906d6217c0d281a104ba006405480b509de13842b4872303462f341c78f1b0b22163a00cc31f0e4606940d0836b04ba022436d81ab015a1d9c24f82a302ea05c41a183450226006418b8339065a1c241a3864f0cd207321a3c745058a350218fc723063e06ae0d586bf05321dfa18fc6db0e620d940d281a106d6097404480ad0ece127c0ba82a38c321a140e6c36b0df207342fc8778839b37ec37e84af0991002613881a50342073442f8b9106e600220e6c0fb04e21d4c151834d06ee0c7c0d281a104ba02242b381cd034a068427d87670db61b9418b8723051e18b2151c1cd034a068427d82a317990c7e18f83470e421b8c35a4347852a0a5c35e431f8342069427d86f905470dbc00441cd8e460a5435f40fb81f61d4c0e6827081f709c418f82a30ad60d1c1be80fb062e18b6012870881f70d840d081a509f603ea1a3c1a1034a13ec2b581a30d8a1b0c012833d062e1b241ae863281f71c2403b834701f61bf2151c66f05461afc156877e8547068c0d082a30ace18b2151c1a1034a3b2c12e834d054519be18f83730cde0d7438487310d2b0cf47a5466f834a06841b9825d016a217c27784e10ad20dcc33782a307221a5418b8f4b0d951a560d186328cdf06945fe86fc863f0a9c35f81a5034213ec18f83610db50c7e2b5831f0df913ee1b98772863f0aa40d181a109f618cc1a68391062e0c7c42f868f0b2a1d02138c2850e2209c43818695051e1acc38582850e221c0c2b58f4f0dc2068c19586338c66375a27dc1a3034a09f413d857309f517d61588c3a84e31c1413887068aef0e44793454b9802378a138c2850e220cdc19e870f0a961c342bb865b173219bc14287110aee196c5cc8b9d05621c142fa82710e1517d60d1856b0be919be14287110d663dbc060866f072a355c370470789d213cc01286b30022172c55b870e8e0b0a14388831706421c3c00880250d651be627784e1034a068412e8df110bd1bce1588f2e8ddb32642d945f58bea1b82372c49f0a251a766b5865a8c1712bc305869c839b0e340e646e3855a0a6438c46d586ca318a34acf81054e0a74388466f81da1a5231bc449092116de23b8e568b1f22d452b455d82a6057c22d44ff86c2127c0b94347802e1de200cc1a703420dbc16f40098e62006400481290db6349c27084f30b6e3c8c3b740178ede138427985af0c6e005c36d8347066213fc19e831706c212741cd865d0c3205cc08986d50cdd13fe1bb8dc30b1d0d1e18b876f06c21cc47688f1d0c320d1c2ae4017802e13fc36d46cb864e0c8439344ff8e620c9c1be83610736197430c86ca802f13fc31b8f4b069a0dbc34a81a31e960d347cb836f08ee12dc27484e1001213cc0d080170b9634d424384a10b5e116c05f82e5029a040227fcf4b069a0dbc1cc84fe8dab069c0d08c788d9b107c21a46cb9da21dba363c32f165113fe0d181a509fe35c4060469585463dba337c71505361c2231bc6db0c6e0df427984e90b92068c0d3866f062e0c9c188830d02560d341c98f4b0dc61cb46a68b9b1d8d19be1be866e8d030df45c546378db60df431b866f8756196c5cc8d4d0ee918de19087448c67196c5ce8b990be918b62c082b286970d2c51a824b049228b230fc12d183917d66f18ebb1b1503ee25784990736144c32d8089173a062c06180fa8b1f0dec1bc86e48ad7068c0d2839501ad152e1ae835f0e190a8e0d181a50cdd03062a580c10d660a8c35e454b8d6e1d44152871089ff13fc385871905461c8227fc4ff0e220a5c38944ff85120a343a8428589fe0cec0d08285069a21bc27fc285071e1bf4142838d0e460a141c5837709fe1d1438a860d0e6113fe0d18285096a1aac1bb862503160ddc2fa85731169137e30f8d1288cf08c432b42c58b821d12142c285179a0da438a833f1a4e138427985b109d2153c398870903520b12142c7150742068c0d281a108ce1a3c26f85930509137e0d081a30d1e07a427484e10a95119e233836d0db61c2477f84df0bf21d7c3bc8475095a36fc03b86be89bf13a4270854888cf06940d38359073e0da40d184f30342119c3478ecf0342068c69381ac88cf0e7c5598708835b06b46f340d781ae09ea162c1a303422be40fb8aec848f2bc41238a44850b0a1c13e8722839b06940d3836b06b106b610081eb140106ae1b58009034a068400b8ded10bd05e62508d38823f1a544f28aa103de2a4a060c2a1055a1c4a012c077156500460d181a7034206ac00885ab004a047c18580c1029a0b92060c0c10e61047e06080110b5606ac0d0838b1cba0732060c1ab0346069c0128df90022047c0aa814101820e4436340c1834216ac55680ed1e3603040bc80c50dda1be423386f282f31c6c38f84670e39) (q (ReplayFast.packedGroup 6 0x16d449082a513ba18741458951071a0a74472833f1dea216424c8dc10c321a143b245b581ba0dac2ad85b48c3b17e44ed40dd8fea26c41508295054e24844a888e501ba16d4695839103a2399445244e79ca2139a06ec7f513620a84490829512a208d415388e50c3a266413a83371a0e07447888b3501ba229230ec9db13621fd415388e5052a2544150892117e6229430e885901e31264078461d8c8a272c30e863312ee1a341ae873e8deb17044c1466f8b82265a246c2b1063a3c7211cc5c11181063e1ca823506e61b8c11c818f01ba0b5c2468194847304c408d866e83a70304371800f0b02039c0e982391b1d05d61b281748ddf137464a46ed80a2052a374cd0d19dd1b962e686db15b5074e0e980c08dc70dcc79c46d986da2e9c36c8dc48dc3027424384e105ae044236ec5c1120918d61c78ef4813f130405884a50c6a327404f81808db7170471746d9890a388a362c121015e2a2a05bc0b70d891b5e0d88b908da7044400d42338dda2cb2068c0d10465032606880c8833703440cd400181a2000226bc0d109ad1b3e0e48a288d8b2cac6ac8c068d8333e460c86988d7715c456c46b987ce3a621bfc2b106fd18ee67b85b58c762662078c5b501e231a2350cd9103be017465a42bb834e0aea339c38b06663bd204fc09f05ad18fe76886190d0a3602178c389173a2e6417886508c771734362461d86e606c46a782351cc22f04091833d05ca0b7c1a982b70572142c73286a11261120e1d78f3688f714441db443d88c60ea20b9c4211c6103460688172874b01d413a806f003503461d280d0875336e470843a7878a3e421d2c4710ee10c1e03e81631c9600ac00d40d182e612b41d483a70ee2125466440cb81a2032c00d42f9871e0b120c7c39501ba063a0b9c1730ef500461c78011196d060e0e482f882e70c1c0b98183087a127436e87770af60e9221ec1830eee05cc234848282e705cc3a5843d08f513ce29d85e688f713cc1d2c3a50ec21bfc236847b090510f627985bf071e10f456d44f383061daa241c3a9074a0e9c25885bf0ce5060e23b81828747030c596418383060c1e0b9875483071d840c185f90a760c1c2398770860f0e8c1d28306830717e43c0417382e61d841be81830eed05ce0b98477188d05ce0b98768839700dc5d2418388da18ea0b9c173039630dc0c181730946120c36c8f430eed120e36084830db9060e0b9818308e613cc35c84bb174e1ce41be81cb0642120464986ce89e711cc2348f430eb5060e0b9875703061aec2368f430ed5060e0c181cb090618720b9c4f30ee205cc1d383a90c7e126c25a86530cb611cc7828da10e5505ce31f817308e61b3a31fc4730ddd05ce24d81cb096a05ca279c7710db2126c0e587770dfe34d425a84a302e61b721adc12b17f5072e0e5835a85d70bac27944d58b9a2b6a1adc46308ee0d6c25d8ba70b9a2b6c36c85c10e790d6e36c86fa84870ee41db80031d69072e25a837d08c61b6c1f583a3075213541d283a70da6128c31f86530486196c33586ab0c4a362c6f186e10866044c23b869902fe33e41ad8ab90736072c0308a9a8da71b5c24f849b0da51b5e25a83a9074e194c121865b0cd61aac68b846307460ea436c84770dc21b5c21885d707550c1e55e8add060e2b22370c46308ee1b643b546db8b0e0e642fe465f8236138231fc49b0ee106262398ad082e70d841bd83a9074e18fc32981890cbe185c0958dd702e60c5c64646d986fa18ea21ac5ad086913ce2e684f28c770ea41d2863a8da316fc7558d4c8c7716fc6a684b11d5518ae31d8eee8c3b1b4c64986f489070e8c1d38e4f093e18720c4c3a9074e120c31581888d93128c269447b88f62f943568ce68d8706d42a3822c8d7f27fc3fb46b784f61ee215dc235069e0aec12f8bcb006a006a2a5cb9d1732152a351c1b11cd1090e1d383a90c7508ce0ce8243046511f61c88da488f711f423d85bf08811a7602d86768c6b13041f084a5050a18d424846958ace2e32319c4970ec9187e172867902d5168e25c8c828013002430f42ed80120bb2083c009020d15ee00486a289db002427643af80120eba1d8c0090761002e004800a839b00240e645798012168a2b5c00915f913d60048ae889d3002443244e18012288216bc00905ad0e4e00489ec869300242bc42c5801225ba071c00901c50a16004834881bb002406e41d5801207520d3c0090ec5068e004857a834300243ae40c180121df2012c00909e9006e004801a802f05ec0be834d002312140c94009801207a427484e1034606842a78c28801300440128011002e068c004824101820e4c35b828b1d2e1c62012c017001215ac3a982890e45004638480110d2a005c0d187530dfa1cc41ae83271e0a12d4319865b1d721c8c5ce8573116a378a008c011002f0a1412080088023004400b875280231d4c0d380110e120b14012839387261afa162c317067a0b1436186d90d9212bc1ae839b0cbe19a46c086d0858b0b1419e83170d3a1cbc1588f1d0ed91a761b082c5062e1a741cd42c5866e1d120d3c1a7058913ce2e18ada802313cc008837d050a0e0c39a4011850a00441be86b707120e1c374856b0e3113ce384837d09e60e241c386e91b9e1c62279c37717e90e4e1508008834f13a40d184f3034e0e4c6e18ccc8d9702ac72d46c58b82) (ReplayFast.packedGroup 6 0x17147bd477f8b9a1af2380c5bf1891132e38084ca8efb0e4461747778f0602543cb4775819a034c00d477381b616046c7475b81fa03fc01580be8eaf11c46e4460d870e183239acdc9131d1c166e489088dbf02443fe46c787ea165a35ccb0903e62c72351c56110e91a562b089088cbf154c657454d8a9a023c04888168a9b37743c244838b2615320edc0070905066e090865e8097012c0cd4195832a03b40ed462586de35b2014c33d0051176e2328b1085d710dc17545a986ba1d5a28fc05701b9137e11a8d06887b0e4436343e9843e33a21e3c37b173d066e28f819a857b12641b0817084df12bc35586250d0a345c6c58ec71bc6131c2dd85730256030c21e423d84de38820fbc23103ed08560d080fc83ef0d9c15884de832b06544a182a511d9065614c828b122106060ca8355078e06020eec3e90479076e15687bf054223ca059c38d046a0e9c7c887690b05015e7bb805709860bcc05981dc81cf08d40ed40b386d608d42b3825f0d2a02cc2c085a90026165c073821483bb3ddc02b82f3071a08d41b581f7066a050438b8c0f03ba069c15e8bf883ef3ddc1798057098607da2e3c2350bb638a20fbc5810b8e31120c5c52708ad015e7bb82f306d6062c2ca805717260d5412f86d70042201c0fc8f9880af015c2b8862f15b1062e7bb836b0ab6015c70784ad0e3e07dc1d083770f8a131c3418b9d0f42062c3d386a31b9215cc7c488b50f8507de7bb836b0ab6015c70784ad0e3e0cfc3e28763098e07dc34187a50a961e52351c38900ae1c7c3e286230f4e3dec6ec812b0e090c0601783008607174c5be4301805a0fb474d41f783ee057c07440438ec612f429a830306021182013c043004d18b61b58d6e8a2f145c22e46078eb20972012c54700490b2e16482ca85770cfc11541db83b60aec1ac45a99d1a311202bc0570b52167c7bb45a99eee015c26185c70b51176e0e1859104bd171e1b58d9717a2361411a838d0eba12f42fd858100262fa4633846102ae115a2d4c36b1b2e311459d852f1cda157a0eec1dd0b8d0af611a836b0e690aee15e81dd05750ea62d688a284db140c76a41b5890a317a02cc35702221d6202bcf7700ae0ea40da8f5f13d6383c1368c4b03ea016454e444b89ba2f5a222c4751b9110862c58ad68753015c7bb836b0abe12f4610802b00f2003402880550b662ed462d86df1df909b60d288b90c1621aa0dace0f1cfd02862ed8ada80af3ddc1b5877507420e3c1aa8353097a015c17980a1009e308c62585650b2216545e08c510786073421085710b52113412640a19eee0dac3ba83a1071e015c179858703d20e641208f5f1896016402d877904d9015e02b8f7706d61dd41d0838b06aa0d4c179855f014206c46a28b9105be142c2c8844b02b60ea2050cf7706d61dd41d083550abe06d4179805706a601bc22280a119a615c46cc859302b60932222c55f00de3ddc1b5877507420d540da8057097a0e2c1a984c30c0e056c6cc801b0d720f9c6c484450829181e2af806f1eee0dac3ba83a106aa06d417980570eea3ddc1b583a107161d943ad84c3097a308462d83c3039a10843b98607015d06d60d98e7280af12f47bb836b0eea0e841c782f3036a3d9479a80570eee16442ca8c51089e11545b441b59eee0dac3ba83a106a6157c0a68d631eee1dd4179836b07420e2c31686fd07ce0d546c4813f026a028435c84c319f215c40da45c78b8e0c4228bc4210b95112e77685d10a8a1a8a222c44b088a2fc459a8772836b38443be85910b2606d428b477d897a38443b98421069118b67808b3517e23e620a2c1450c591dee5f782e48e7b08ac39e82228ef308ac1118509195d09b65638a9d04da2b5a3bbc75909d903ce52c80f313dd1dd619f8f768ee7129c64080b88e6b2e3439a825e8ee33b6c13141f795ba07dc54f476f8786148c74243bf80620efa3b6c23506d6352c5c6476b89b233023b4c40f186510be7338adf085e2af22a6c5530a991d9e3b38b6b0b162dca3b3c5890b1a2db23b2cbf103ce11723b1cbf11b2235440ef8d9d1cbd1d866ac8c048ebf27f40fb8a168dff312c02b86fe8ebb3c541ac475b8a8e3c823abc36510951d561ee83d714111d4e0e488ca8ea326044bf83b312f91c863e2872088ff11fc6c0474d9ad2264a3a5c84f00711d1614a882c8e8322444408ed110051cfe08c867a8e7b14242a44739852a253239ac035186917c65ce8b991bc617c46c54731880e33d2397c72f14ea0f34719472f95723b8455f472d8a2a0982395c34d19b51c56018803b02c5028638a80a100351ca6604850703d91c9e629896a8e47121c67547219b921f8238ac71500351c7e24a87f28e3b0df41c388628e370a142118719881a3e4238ac759193d0f1e244808683b30f1c0ec85368e2737244af4711884216a2387c40d08c1107620e8f908e1b027437e4707846a2f043868e610e0d1c3619e81b100de36aa385c35d1e251bf609f86fc815f027405747098b023c3a383c09d00351c162dd857301863212381c13f1a8d1bfe1e2845c8dfb04d400d46fb8b5a1be66b485c1063a347a303c1350236059206fcdc306a6064409d80df09c2197c6cc402986e600a226bc60709ad18ce1c68ef48c3b3a946be45b588e616b42f742e9801e0f22057c0af003504be097800185d2000206ec7f501ba))) (q (ReplayFast.packedGroup 6 0xb0c16e8011004212ac2cd8623086e3e1c06884c68b37166c71f8d248c4f031474840d18d062e6473b80d08b370b0c16e802101a20e161c289b2887f1a0c5cc888f1a022292093c33d06e20ad413a87851af2049c00d43e388ea26f20fdc6df03f621c216ecf9f09863afc2ff426597d2166c0f2423b85ba0992066cd011325026e56d8a77087e2b1a043c23b019a0f8c04d80868b3714cc22e45639cde03fa1f6c6270d090c7e50583ed141a0c7c2cd41d5846a1b5c2b181d48db30a8445846c780ba079231dc4370efd182e3d285828a331a7c41f45178a2e1162178c12d150d036631180d880c712544d940219eee18ec7bb8519057a004417980630c1633dc010833b19ee1d8424b82f10d431b1c38242f1895e08c43508dd506ce185c30c82f10d0a36044c946a1892e1d2a305c2bd092e0044031860b19ee1c82334cbe71ba9018e67b86688043082c010807100d601dc0314669892e1bd228ccf7706760af433482f30a321d8467b86a11ece1b6439a46a197260d541a9833b0ec2082c1c283690d4234942f880c31bb2118c79683b100da00846ae811d1d8917c607f80fd00d60ec228cc2bd0cd214643bc8f670be11de65d784930be3182c3f745198a32349402b84bd0ef217c413786190d8e37043e247799a4a1e4c427879a8ec3082c0918d87012e028c1d786fd00d605822f8c4af0be2131a334cf77002219a23abc07110dd19a633487571ea233dc445889b1b911d5e19d820b06d20bcc1d08355004201c4035801b0762357237ac88f088a2262176c2ed02d119a644e85190cd2015c3d088751016370430c8e3b0fd5018e03188d08db311c423a89b68d97129436580ab0ec11b1e238891e8be317c434146a186aa0d34696851e80db01dc0364669893212544044623892a228a2abcf4d19e50fee1c283fa899b033c20a435f897a365215ec0d1125d04165b28ce081a30044068887f095e33dc49b8d690d5e19a46c0894e8207372449b40d18aae00440688103128a25441bd89b3092612645d7882e820721dc43e837d1366125443d40d1802210dc43f84af128a0dec1af882f09320d8415e84c70f66188c3418685008e18642668b4b0206008c03d87a701a204121afc37b095e082c09186a11b0e38144fb809701460ebc47a86fd00d60d7c0b0831702e11a8602b89ed0f9914be24c852e8b4f2d94701455788e2253a068c55701a100460088a050b4e24a470786359d2a1b922d3c9fb128914be24a882885f3250c0bb4011802237ec7ce8a0512d50046008851f00ae3a543bf401180223e743eb401180220bca022c5a7058100463ab82f9008a0cfc03a86350eae0114008838f1f3a3d7c6dd8e8902722ffc29785450d8e08b231ac0450eae004431a807505f118d611187790b1e027e7138f5e808b3e7437a88be80231d5c7ce809f0db20db431a833f008a22fc350872502a6056400847579f3a281425684c111ee258c24b8ba712ca1d5c4ac48f7813e23dc238896491ef23e46df88328f6b20e46df88fe8e031a3c66a8e788deb0a1c14887b489c316fc37a41db88e2211209bc77f01b904c619088f681b311ac38040ad81b213046fe8bfb069a04c409b83af03b606042704019815a159c6f98018940b0e647bb4a018b7e19ba4fccf4301b213045fd81370b66326463949f7892a253a4f6c2a111e9279e23580dc93cb00ac62749b399c23bcc34145c58b8a340433a8bb68ddf34043ee46d383a201dc6cb8351067e0e343bc827c84230db4022420980e2056436942078dde109a0fec1331ded07be0f789f915f207f457641f18eaa28520a5c0070006052a0f7c1ef03e2082450041ef961e07bc5124205842226cc1028207144526ce5028209165d08465788af7042227da3aac7550f7d239e50b8a0307a2283a468c34500351d263a4830a852f234414b8953051e239a468c94113660a4c46849dd86aa0d5c19b830a938704f409981a088c312f437e8460932f07341a48cfe80c7082c031806b0341018e04c820b0dfa1d8c03181a092df01dc68446478c8e16d24a1c0891b5924c60b0890980ee3b121fec58107f923ce0668dcc91db0d3c68143ab9ca20eaa39fc49d0e7d23960db83b091970a6c14488b6918316e466a80f891731834355428380ee2ea2036c10100da0ec211bc283046e04720c2cc4118360612328c5bf1a3e39da2dec5cd132a2b6a082cb990ca2345c2de810485530cc415442d785ae0364052807101f122d6054837302f6046c371806701f20d1406a801a85af37f45fd8355026204dc16b81a11ab922061b28eea8c370d9468885ad0c3518866888621068521be035801a85530ad4761406381aa018a08ec11d024a006a14bc2a9052e22da1a2c2371ab90bde17b8345078d067e20f8469086906760ce819f0ca121961a186211a25218e5cd818490bf323c64c8bb4905b0684671810089e7339c2df846d0d5a1824279481789362ef2036c0d500d909a62e0831d025e0ac413447fd8d3a1062063ce77018d18ae20f862a8f973b9c78247c39c2e35ca097c3650cad031e7638de31a2e040c06385c1025d139e2e084e685ab0b5467747bf96822d8c1ec8a1687db282c5068a0684a309441f647ad8a72384a3d2c23b00351e5e1d98a668f2b06543e5432f865e3a2a196c32d198d1e1611d877c8f070d5c1a882e28f03) (q (ReplayFast.packedGroup 6 0x18c45a818687df0cf408e8624830f018c17982d708e200640c38805109a21e424b83ef10223cfc061884f1bb10fbe0c3806305e611c416b88790032213424b89b3004220d425688271a7e20f468e828f1085061e03182f30032214c03182d709563cfc6d680c3011212bc24b8c69095a018c23a8445098a1a0c3428b9d030e04ac42080771a3a0cdc0b083ef108912be0448077095a125c0318475088a13144008685066e270c0b0880907df044c1d983ee8957018c179847105ae12ac256849700c60b5c23a8445098a12bc34381050c120084265880d1062150419485b5107d132e68e880f1066150419485b5108912ae25584ad092e11d426286830a960a3c3fd4445892e1112257c8031a3a2002255c2bd1f1a1cca238c2350b02036c6d48f3f0722363a237c6fd08b50136234804c86af07a438042d586ae0b52233c4b10d3d1186231875486bf03541af4345857a24b2010c2c3004101160878044813302641a243ed897a1c3a004c15b00110bb616b806285a31754572406380c6247c0318f77092a0b4438b86a085a3034447f81db104108461088b84815b0d94168406381a23ddc1768063015a25cc25783ed0e2e10fe1b1894f08ce264a1f6c363071a1c5c6a98992815b0bb405688a280c70bb403180ad11460fb4137cd25095e09bc42b43ed80c60bb43f943e3897a145a176c4951eee02b4176836d07c60fb423888990f36251c6cb829d11b50fb67bb82ed092a0344237857107da16b456c43ed8e2e1c4a1f1c06308e23ddc17680d10fae18bc37c87170fc10be61e2846085db11c417684951eee132c36b84af0f36131434182f9105e12ac19a8c0285f303443da42ed80c602b4068879306ce1e843eb82d1892a046416842dd85ba092c51d42dd94262bca0d4c2ed02d5018e03181a907c508461a882dc835311c4031cf7700c635fc17c8db70e2e06a421f83ed01a215c42d686f913160ecc5a38cf91b5906a67bb80631afe0be46db871701a208440d485ad087f37244c941a98df2231c0d48a8e87db263c37d89c885f33ddc0318d7f01a21c5c6db871285a312bc1f684c680c73ddc168833f087e0e2c03181411ade0d3c18785bb0cd20be221fc64705f30b4403b8f77067e349403180ad01a222241b1843f02820e2c6b786d302c20d3c089830f0b76202c43f84ad070e17cc355861905f110fe05686ca85a302b47bb843f0716018c0a083350ab60d3c18785bb05a219a669287da85a3034444488991016228c168886a887f02b421f86478c8e349406887128c8f12bc69284ab098e076c3418b990e9912ae42b86fb108110fe06886cb11110b7606d8d1a85a3046416840639eee0344031843f09561c5c16e864713aa1bec4cc4647895e125c32342dd92e625dc16e895e8957018c21f84ab095e125c3238858887f3ddc0318497015a03443348717095a10fc26346cb91461bec44746698d96202c4518865114912ae25784970cd1018e7bb80ad095635fc44e89cb00c62722255c0ad01a21b2c36f81db13aa3494255864711451b7e42b885900c61b5e056880a8d9734944bb84ab1112191e5b284c680c70e2403142d18b5a0ca42a0864705a119762d68f288cab160474242cd86c606a416642018406080450b463f82822ea2311c0c31e7d1856238897287df195433683ee82e312b41be8170859b0c6c16640b181621b2a137cdb31b7e186413789e6847b08f463443a7827e0e9a306c2891299176e76889ae8b8b200c76888908b37317409444c3844e0d0209cc9dd0b4a17242bf827c816b1e1c6f7878a815b02b409c8bf300223ddc1c78e0f01ba130474a8193025602d44c94139815a130c5f981390a330374183ce0f0bfd005e0038121060e005a09cce95027111fe4a48623131d04e623284ad092a13143418b991a0239dc49b40ad815a04e20edced10c321a14238847f086904e60ed85190b36383c5f98139095a17146de890a8b8b0a8414a88ee82732fcc2cd8e0f03b604e43e387bd05121f922cdc51903b604e42cd80dd1d2a171417589028b8b12b430a459b97e600440ed81390f8e1fd436b87bc8a33076c09c8791103a2fcc145882883b7076c256863f0b35076e74a85c50a32383c41d81db1f15146626085c517e6125409c84ad0bb60e3c5758193098e04ac3418b990ce2037468085188bb7125441d80dd0e3a11943c045c589822e9c5f98011073204e440d837d092a12b42e2846f0f1917161ae839902e2206c18c878889530cdc6d341f79a0220c209ccf3d17e604e46fd8f43002207dc48c894b051226aa0fbc5c503ee240c144893283ef34045c7870a827312545f980110c1a3b441b286170c322e6432e868513f207dc2ed8011092a1bd41be86df07362e9c09c83250952131c231846f0ddd1bd66e18377027606441cd8317095a35cc65285bb08c6050c0b4807101951bbe14188d68dbf1c2c49a8289120918366fd8bf31e863cf436f884710560a2440f45c597e63cf449e89810c1a3a020fbcdfb01a217143778bf31bfa3d0c79e8377134e243449f81f713051bbe008819712cd171625584650b363cf45fd812b0b8a25fc4808be71a251b7e5fd812b0b8a2064411828910751b5e74a87dd11721bba311c5ad063a1942306c90b0c1a26022cdcbf30021034e04385f101a60ec61d88d7500350b7609685c481a3) (ReplayFast.packedGroup 6 0x2b1456f84f715cd02b62d8856519dd011e0238bf3000202ec6d089ff017636840638047015a049c15440c7800202ec6d08371008e08d40c7877d13fe02b616180ad01a102ee02380df030a02ec1c68d19188e057477a40bb808e037c0c2836d1a32046c0908d051b2e17e409c84a3030e388c06380bb0ada1cec45f838d0aa201e410283350c15061e02380df030a34645e8815d1879061609c8185030e1f5c15088fe830f04e44b54185808e037c0e985fc830311a44b941398272011c06f836d1b2e17e42bd8717030222a4451886b111e12c42d6853d065235220c0cce70d5a19343048bab133a231c4c9853d065216b423485ee827318ec6f7804701be17f469588930966339c1c486ad17ca16fc1c88437135e1c9c23484670bd604ac18b832911aa074425481391c1105f62d2857f0b91045618e85ea81bf000408a80df12b6170c0238bf3110a12cc1c0817d06da2e144b88f19062e11a42f5417d8002256c442812d0966170c4b4898505ed037e00081150e2e25a400081150faa037c15088fc81bf011c06f85fa822b045421b80010b79045638b811482eb0744772417186fa1f0a08ac0011bde26d2023c047022a36844978171086e0454695877e82e305c408a8da1008e189c4444171822a368402387d6828f000435f41158002011c08a834501e21f2208ac115019b00040664115808e000435f80010faa189c44241058002275a078c00113fd034600087f0815b02b400089ff0f3e0d1c3ef40ad8002256c1a38884808f011c05680d081cf0c7478140d18002011c066c4371d2a16f2056cd2b0c75018e258804c80af00044ca40479bde0004023805700c617e44aa4063808e015c2fc80010fee229c062800113ae061438b899a80af015c4ab894f10fe16b4279894680af015c3d082991151015e02b864500c6015c32285750516249a031c7f9051a1f0202bc04700ae34640898063129e21fc353894880c7011c02b8d1902260e1c031889d102e228a031c063008e015c68c8113015a15d44ec40ad870e11a42d68aa30ca2126c194847f0ce62372031c04700ae346408987f30f421a9c3f7405780021fdc4ef829912a9011e02386451226251414587e8808f0b0c00089b5135226bc4d186c1076615c43938b46807300044da401181b612f41af83e111ca03f2000c0d10002018c023805701ce018c0668039015a00444b580f11cc62222073c36b0ab61dfa066c4ad0072033407381050fa636f40c088fa820b119402340e7819a126425684c70d062e6401c8063008e3404073836b0ab6257a073c039019a126425684c70d062e640238d0101ce1a1430c80ad002238dc2d38799110e0ab43a040e792b21f3c156895c819b00e40568837002202b401c84ad092a13243418b99008e07dc71b81050ffd00e620880ad1a4a039c25684c70d061a145cc86190072011c76880cc807302b4692803901cf02b469284ad098e1a1430c81151da20d94008806301ce051c1be81710f4e0c942b98f0f11c1051e0568d25095a131c34286190bb604560568d250022018c0a3835d06fa05c43d383250ae63c3c08a414780c602b4008859f10950456056881481cf00442cf8062815b02b4179801100c6063c02380e705d6223a073c06301be0042056c175008e039c24b84951cf6263405680e70022018c78881a5054e1c5c7a280e7820a011a06fc37301bd036611a8391181e068c06c40df9712160406cc39101ce2f72056c0010022018c0c780470f420e2438f89b280230044023c0010229004600880ad086e18d2008c0ad0022018c74a80df01da147c707877e8023036406f80ed00c6147c05680111bde03b4031851f015a00444258047135d037e06c83870002051c03140d981be02b600080d9015a21fa06cc06301b2147a0a3c17d0a3d036606c80ad828e06740cd80ad030e09bc47741878712061c28f40ad822a0af4056882e833b1f340cdc14700c634941c2851e828f05d40a380dd1b6e04120c3c52f13650606235851e82fb3de44d940f18fae03c441c40ad88ca02b206fc0df00c505d63228062828f015c0314117978a2b6a08ac51f00c5037e08a811b0336037c00680ae822b1b8c162835306e605ec370817e81bf1304090811b03360a140c040178322037c09d8016820735f41fa8c0481930c6c1bf40c78b72342c0be40938dfa366c00d408b869e051a023c41f08d610d2011c3fd01b616045934021802a0fba000c2f300c611c40118063000234740238879030e12644d9802112da12b444c89471316170469f807b98fa188c46d40479bf6000601182ed00c6061c00c8be1093226cc01080470002258415e861507f500060238be103b6268400089b6808f2f8424c89b30042220c0ed88968003139c24c89b306c212b41938f050a2619ec1e38f490cb6022c0498115008e31bc0ce80008047018c23880630032008c03d80631a3a061c23a82bd093237241c389b30042257a03dc0631a3a0b5c0c38475093212b46e484c70d061a145ce8b990c3205d4636888f022e040c3a180c7131d008e011806305ae061c15e8499070e26cc010896b00f62222063c08b018d01ee15e84990479008e03182d7030e03b423a8365093205b425684c70d061a143468b9d17321864330817518da3c1401181150b8a0e246f18ec70c0a01ec06380c8830f))))) (q (q (q (ReplayFast.packedGroup 6 0x153c3478236800301dc04c87570aa201c437e800102b636640a283490ae20d141a7835316620e841a14001813201c437e8757084601dc7c8800117d234742ff4001870a01dc04c80710dfa1d5c21182371f22059403384a70aa201ac34781c309220e1c26d840704fe078c03b855106e603dc102868f049600041bf858e840b03dc04c8757084601c437e806700ee0e1476c896f04aa0ea46cc815b094e3e4424884070b1e1d9c10243a986a60e84000437381321d5c21180710dfa01ac033838501fa0dcc4b783871b32016478b438788460e1a1b9c0990eae108c03886fd00d6019c1c283731b320e1e004815b094e114c7c84385803217ea1bfc36b18720e821b9c34f1d0508260a9820886e310947aa41e380d601dc0f1436588960ef214bcadd08762b2a000c001052d0d7600088ca8693000431c434780023b321a2c0011e310d0e0008984864b00045f6431f800223c218dc00112a90c0e00089de85ff00044e642f98002274217bc00113350bce00089da85db000444242c5800223f2160c00112e90af6000890685530004439429b8002243a137c001124509a6000891a8497000445b4247800222ba11ec00110cd08de00088e8840b00044a941f7800225020efc001114d076600089c48377359c0b441b388962f6a08bc5170afa38aa060c117018102e678780b90e1206ec1b585fc834717f468c85fa817302e405481d88173137c05c825503a2036419b822281b301f407b8efc8173137c03e8f0f046a0e440d980d904be1ad401a81a301723c243ba40d98aca03620d9cf0f09be074411a80db00fa30b47838c351dfa13b40d98c7f0a06089a0ddc2351e3e2f2a058c001136a06ec0588477136102c605881df112507c62c385fc8377268c0c489ae816317f405881bb135102c600089b5135e11a420f85bf09661284058884b1a2e1aac356866d17ca0d0c6208443088225ac4c3812b07820cc433f85a301aa033c2c8811d1d1e321a0ddc9a3135e11a42df83eb0936345c35586ad0cda2f9432e8c4112d6261c1988f930375077e00089b5135e11a420f8d2b130e170c25881df0d5a2f941ad844283bf00044da8d2b1a02261a0ddc49b0766107c0ef84310b5610dc0f881b1037507c600089b51b420fac4898023128a0a1c46a86491b5a3cfc03e80be837723542a0841f0766126c1b781f10cd610cc21881df022616ac0dd8c13130e170c1918b1719722c520f8c001136a107c24d8b990ce212e416b8893071212cc2df8653088217dc1ef83c117a9077e2198d370861076e39e8550824706c41b78bc1046e331a057c05507910276625855e805303b40208047067a00a409180dd056e361c371809d015e1bf4037816083b3010401482b70e0d074e1238249049628e20e6c40919e9063e0e6818f12ed07362ff8181839a06040e98d2b0cce12c4026843e83a707340c08667051224ba0e6c1811bde16fc14d8889117e3bc479f41a5885a13c456d419d80e205ea0c0c181030a00044ed8001096201344eb419b8002216a0c2c00112f106060c28977033620e41be8d4d0d5a2f9425885bf030225cc44484b9083e1274315844107be31f41e08de483370b5c47f4185830a24841be84b11a9a0134356864d033620741be8d4d0d621984193869b10e9066e695866711de20741348902830b06140c7c859064e1cfc4ea418585ae12c40268857096201342df83270756228a0bdc1a1020104e61d48888803f27bc5708adf003e2a92093c4730fe5045608a83030ba62cc42ee8b86822b16ac33185d316fe178c59940c195be2b842ec8ada8177000449240b383e2118445587be8083037c362804701ba0dcc0208235071a365c38b875d0eda027437e80b301be01045e8871706e6365c1c682350d8a011c06e847702ba05fc2fd8359091202ec160800f0b061da432a40bb89ba13942e3404181be1b14322804701ba010423b80c1027e351c2fc83b90aa20f1469880bb1cb22f4c20e804f063e03a446d40bb8e2e037a049c8e10b5a22fa020c00101be1b14322804701ba024c08a8127077215c478c85fb0e2e396422581c30082011c06e80790272046c09a8162808332e409f80410e2e12f41e285170afa02ea09cc3730eb202bc12e41158002024c2dd80df0d8a011c06e8e0f08c6049c38b85711e32367422581c31972045418b815f03de219c1c484b50bd5045600087171dea1a3c1bb8867118622f425a8114824f000404980df0ce63b8c78c8ad88127037c362804701ba0dcc2b88093024e046c09c817b015e1d643328723029e352c66e417b8126011c69780dc8273011c06e812702360bfc19f83530bf61c4438180af0cca33742438485034e0f0c22b40938272037c2b8804701ba17ec3628e0f06e6061403c809302ba05ec625855f0241024e000813901be1b1402380dd00f217ec38b81df06e63bd41a983550126061c04e8e791ebe1eba0c2c4bd0d8a0bfc19f835301261c4404e8a8b0cca33740a884871e76069a09cc0df008e03742fd86c5027206120c3c5950ee10616000800d0e2e12f41e2876305f2121c2478cb702ba056c20985931cf223a209cc04701ba037c2b885fb05fe0cfc03786c306a61c440e683490a8a0762093c6e306e605fc0bd870d0e45048600087f6817702ec57040df8bfe034625180c7808e34d406e40bb954a) (q (ReplayFast.packedGroup 6 0x6f606b808701b612e46328c47191216ca0ddc5ad13b1064619a80d7071a33dc5e883a10bf20d442bb88ff12f60a7c45f40d7832208dc19981d1010e16ec1c68d6f05b20d440958d0701ae030c6c181de83230e342ad835106d602ec14f8da90605021e19a8086828716fc4bb40f9837a16e40178100810f08441c88b85069e0c3418782770286021c08381fd0eae03e20a4c4a107c210e20a1ccf707222e141a7830d04ee0dac0e888c1028605242fc819103761aa40c441bb8ae62e141a7836b072205242fc8667061e04ac0dd8e45115106ee5e780ac83230e4418681d10322065e4758d3311b906461c88ef519ee12e407f80fd0eb6020420a81cf0ae20b420c4c18903fe083457b41498bf62e141b58cf707220d3c186827703a223042c9814883132cbc1018af0829308dc46c8a93041a2a320a1c5910ad904ee2938dae826330447c741279372158448a4117805a1eea072c299055a24f2012c545004902465ac8b71079a2d22016c08f0122208200bce0f002e11dc2ff401782760c1c695802d002e3ab4031402d9c1e17f200bc13101ca0c1c0168197027634ac0c88dc306aa0d3400b81431e8612fc031811708960f0c2e584eb024d04c60728dc306a6064409d81631b320522093cc471a5615ac0988169024e251c14a87ec824f02cc10e859504be02f47af862f024e2d9a098c0d902b204c4138824c826309742b78a8f149a2aac193813081cb0c1c00b81911a563d0c09d8e0f097e018c2fe811708962fbc072856b068206ea072cdc3069a0d4c695813b1c1e058c2db880705ce0d02016c19702760c1c695819101ca1d946e18353002e311c0a18f431c1e00b40b18d9901b20a1403a803f8496094c137823d03122a7c239803e831306245e181c8847b28fc0c4823d039323340e4893c84df23244d087e31272267c0e48a3d08562902129c25311921f8c49c899f0d9d094e5158253007f00fc3f2425388e6298c3cb81898ea624ea01fc9a5011e2112016c19702760c1c6958191002e311c0a18f431c1e044c2b5802d02d20c5c0c482850066092c01f88330fa225844b18965011e08f61d9823c849725fc4be89810ea220ec3ec808f047b11cc523403f85621c9c2d482cf007e25120c4c3071c1e00b400b8c471e863c1c7af87e8805b0c1c0c8856b002e311c69581431e8604ec70780d902b200b438d87231dc61c9c11e8ab5063a25840c48964847b25fc3a8883b0fb2023c524414980ea0a120a1c13b0e2a0644142814906ca050a102c079189a0f1420a416798320ee4018816683eb239c50183dd07a62d420f8c5cd15b607862df8238838733d47ac404d809a274a0c0c0cb194d05be0c7872682db122465440638e4634d2026c063009a018c259837b06c205b42df8d4d02e231f435586af062e0cac06186190c52237c7638077025605840b780f882db0c0c24e806309660dec2df81c30c5631f41e083df01861a42031c303115234ac0b689910b860c840318667129a0df421b81811a9a0a3c4dd86ad11be0a24236860900ee0cf448e87ad0bd905b6454837d02d905160a28d4c838711a420f86d082db35343568be506b6119a031c30302da343c03188a1123a199c30640639b42018c4bd416d82da013618184b310ba36844bd804d13b106de01b8cba835b24240b5419d9bf607c20c6c50d0e59060e23b8d64828b19d4233413f95b616fc06e413589421874595412d9b76326433f40e7894235f2056c6a31139019e14c828b04dd015e7078dfb008f011c06e403f81ce1902004c0a5007d00062ff809900ae000409f86fd026a0672000c05706d600241d08353013200046cc875702c1000604c80091a3a000407f80d5023a0d142b8818505ee0c7459140018012015c25e88b5070a02640358757070e056c2748c5b0786000202bc36b00122e1468e80570b9a019c0f48e4d05ee2c0418d40679a3a0bdc0048d1d00ae17345928dfb063a019c07f80c301aa05ec056823d00420bb2056c31d096a02b416088631a2902b6010823680cf01dc11b400980120b5c03385ff1a3a0cfc27d8e4d046e015c17b81df05e612d41c4812d06360c5c0e4818314fe193c0a98629031a03fa054cf4d18ad019e23885fa8087063c0584009801204fc0a9813502f5002600484bd070a040407f8043014a02a406d80d502f6082c21180ad02ba36640a28571068a129c0db83ed07ca102c0f381ad0b2e019c10e8ed6835b159412c82a3035a089c11b40ad801203fc06a817b020202a41c280ad02c5010e00483850132040407f80a50152036c06a801b0416108c02180ad1b320164033834f0386051416a877103c20d1411b8349144a07d458741c3867e1802056c42302ba129c38c40678846366402c834f04bd010e004810101fe035406d83850ed60964021833717fe19f41134043801203fc06d810104a6096c12c80a50132035400d842304160e1402185510dd20d140f78236801302643ab8159028a108c25e815f08b6366415f8f910786172a000c0990eae01c437e842300ee01ac00080091b32051402c834f06a60afc1d080ad068a0812004c0990eae01c437e838500ce129c000847103c6108c03580770012056c0848f9103861244203859717760d1413f834d06d6092a13fc18706aa0e84125c30b040b0d1c55a41c388e2078c03b856512de) (ReplayFast.packedGroup 6 0x57c0a98001019612ec0c98395005600bc1aa834d04ba1e8a065c4bb03260d4c6538071019634ec08842658976064c1a98c2510da0e4a123c29714f507de56d81eb81ae32e2000c00101e30cd42ff400182be08dc0008177067633540788571068a0ac40fb8b7d0e6e07aa0fbc2d705aa0be2078c0f1024207dc3ab824718b107ae57a81eb1619091e078812103ee1d5c0af806b02a60994000833b02ee335411b80f7010230a42a880c7048e122c6bd8483198507de21181f7018e091e25e855c83ef03c4090815302be01ac1328001067608dc0bb8cd5185100060788121000203c409081f70ee618020fbc237048e0a6c14381f685ef161c01c40f181e205dc0b8803885eb05dc05d40f181e20d0202bc3d900ad0bb629f805685cf0f6c02b42e187ae015a032c06500ad0b5e239805685ab11b402b42d387aa015a168c3d300ad0b3e1e88056859b0f3c02b42c1879a015a15fc3cb00ad0ac62a08056854714ec02b406388ee018a150c5930cbd048e19e8122831b33e40c6400980e200220a2c37d02890a461cc818e851303dc4f2428581da037a010c00f004109fe05887e884ef0554277424786ba0c7c147824684df145408941a5834a29e2131c23506d60e341ac41fb8e8a2122056c56d03f628d405688a884a7165c3b387f88497149c0e6c1cd07910916466880f023222ea11ec42115a508c60d08606845f27a402b420d83520402059c0b300ad07d60e68f58809b01344d641d98f06292a0eac21f0aa1071e13c89cf15aa06ee2c68ad2833b01ac59b4183800204820b8c2a50556091a093c5bf0fe9045e0fa805682271cbc02b407b8766015e02b807a818f112c65c4057818e015c2c385f90071015e063898b00ae383c08981d9055e04ac68086ad17ca119c4de411381ba06744df4057818e015c0ec81c71371015e063898b00ae21440ec8899138e06ec23b85c11d0e2b6c68b80c30d5618646ea891502261fb40de8bd30d15044e02b88510aea1b544a38d8512d9031e06381d90bf226e40898d1d1229044e12089c7024e015c08b828d010e251a063c1d9094217e46958d35018e021c4e085bf15b614ac44c83a318f9031e2508d351a5617e419a80dd0b7e2b6c06b84a100ae22643f689c718fa15d40618947165a2f445ef812c80af015c252807b1afe031c0ec405780f6015c4e385f903b1015e0ec811300ae161c3f68d0f0ada36842b886a515c5044e02b858701da36842b886a515c601042b64057824e343c03d8d1900ae1fb444c8575128e0e3411a8bd105a6010203dc9a300f61fb408982a11229044e0c1811312da05c444c81d510a20a544a384e7045d07560ec8399041905c60c1896d02e2271c0898295054e251c46d839503a9060e089839903b201ec06f885106fa08c444c8d2b13160c640c18481137108c60898295128e1f2c4c58f11054e236a096c135190e04b45964171855a044e3f6807b82e208c403d81d9096e34d423b8da3090e383442886170cb6044a118c2311e862262118c23d03b105c60ec8171046208f60dd8d2b113108c669a84a11e8622520b8c1d900f634d425089b880f727040b885bf00f5044e27384ff0d36262c08983171bd508be32c898a82e327040ec85bf09620cac153817117662efc68787ec83f707ec3bb879c842314541704117817a15b408b8a34841b343c06f41838976060c0dd41c7894234d40ddc4d50b7e26220bac39102e905de68e8176835b15c4570401386d63b7464d8503002505de01c85870bf504be2df83aa81930da4196408f837625ea036c47702c500e603680ed0072023c0a38184811f03b417b80df03361234082403985ee023c0ef838100720cfc03685c1096a17cc35786290192387418d40c9871a3afc77a81851e56066a047c03906060bdc7078057071e3be4179819b172602ec2e184b1030a04bc68085cd07060c7411886ad063619340e3403980da03b40a3806d007208dc17b832301da0614158809104820dac020819b019208d4047861b0209032611b82910635024611b829d017500e611b82a7007101b62ff812105ee01b40c2809105e60c741588c3b0de604ac5fd81de81230bdc090806d0606024419f82f70b82061417b8001017608dc064864b0c8605da064c23701920bda0bbc34505990326064820c8123383c0ef838100da061418e82b1000202ec1b184b50b8217cc32b86ab0462190c18d863303362204082406d800202ec6c28b9313f60c6c1a9837703be12d42e085f30d561ab430c8be50c1205dc179820b012201b4143823682ef27ec0ef8c410209024617f833b06d202ec3b0819b06ce025424f8177022606b449882e305be118c228844f0b5630240ec85e70a7202420e3c2b1025e0bd41178245038e36c4572408f817602240478263064a0bfa106c773063506f60de833f17a106f611a81bc802734a4009420984421542101c06b041107fe57281cf8b122de20e4c22d1ac2088a0dec087071a036c2b141918b5a215a06bc4dd0dcd021e1c6833507420d442bb80d7066a021c0c88cf70bf215c40dd88eb06522ad2043c1bd071a035c19a83a106a22f4438b81910cce021c2dd8577039e072443588dd1166345c35586191a2623820e4c0d703220cd45e880870b76199c14f88751a2e1ab430486eb0391073e410829f1029072629e83290bd1))) (q (ReplayFast.packedGroup 6 0x30ac704817d0a5608f4047413195b611dc2df80e4824711dc07286bd00a6046435485f908ee03b402380d70b9a156c1b58d8d024630ac3188c070ada071a091c0ed1ebe157c7528112823311dc02980e509f61af2072c0ed01b9030e19f8131057502e65a48b59059a287a029c05303f1027e10c821d0565027656982e71575014e2ff84770186014c19b81bd018603942ff828500a6033404e809f024617fc02980c301ca0274066809f050a03b47af855f1eca3a7c63084a10231027e2a3833708ee05d40e88275027a088c28a809f038a006c26f8085017201f45f5409f806a3d7a04ec545066e03b423b8285019a02740918175087a07440a88c7704461e0c04f8d06824703b47af8ea30abd02760768ddf0cb2048c0eb809c81cb030c02980e5067a07e40cf81950362384c0d581c881cb014c06185ff050a03b423b80dd01ca04dc0cfc33703a2374c0ed85250a4611f2072c19f055a03920cfc97b03f6067c39c89ac81cb0a640728929033e085a0fcc5ff08ee04da0dec22b026308b4030826e818704c42ff8477037a04c407685ff050a030c02984d11ebe157c7588c4f199e07e42b38d230a2a35f20fcc5511ec106f61988136826317fc14284770186014c23181a5026201944f74131917e069407680dd11c21b3440a40c381da030c0a38570818703b423b8053018606f43dc81370ae20ad41988d791e9a315c1e484b90b02044c6418130818715c423b8053019a03b41b780c31e9a315c09b82b5066208447af855f1bea044a061c4770cb204da029c0ed02b605540af80c30bfe11dc142821300a63d340fc830100f2313402a8c210cfe30b20fcc0ed0f7204dc63b86f080a703b4172878303f2014c118834d06de1ada118cd5b026d084e061857115b2069604982a70e4d05f65628acd05822b82061c5ff018603b423b828500ea01bc61080e18972038464c8cb281c312e42d98cb10d21030e23b806f02be05540ad80cd018603841d2813682eb05d4254817d1c11030e06180ed01ba069412e8231065e33c410980d70ef509762b88264834b03b407583e70106312c061834d034a1e5412e821309720e5c188852b0626104a0d2c4b9072e09cc2098c89034909ce1a6835301da03742be86bd18ee1674132cad91d2204e211cc47717c508c62e686e515b60a5427040cd81da005c06e80cd1a5610dc09b421790920a6441240cd81da033428c420585160c6a033c30300ce0a9418f41bd837a0a9c155829d122106f60de82a5055a22b20dec6d911a504de076813680931554024851d04e631ea0d6cf0702510696030831083270b5c56f402182be05541b8400986de06c419e80211f260024118415399b218446f48bea8233159c6be40978a5a3da201fc4770521000601f833b02be025c2a880cb03260bb40008add05ae25ca000c001007e025c2a880cb03260bb419d815902be15c468c811910ae16b416b8b7c8233000401f80970aa2032c0c982ed02be054c19a82af02b20cec08c81a5027212d44c98d3f129e0aac14f862f037a247a0d2c03f012e1544065819305da0cec0d6411982320b5c53841938196054c000803f06760abc19a831701260a8c43584b51a92231a065c09711d6000401f833b012e032c25b8551066a0ac40c9855d089617440478ae08327057c69d80008197057c000803f012e13ec0a982af066a064c15182b10196238a0c9c03f034a025c2a8833502be064c56d866f04720a4c14f86db037a1b720c9c2d50325069601f80970aa200040a982af066a057c06e84fb05aa032c0c9c5bf16fd032e16a80cb05460ac417888c4816b0d5476f872a812f00fc2fc8000807f069401f85fd016a025c000815302be0564102806b1a76064c3ab82651a6a1c8c10b83fd01322182132c31704ca04bc054824710122244340889e840b00040af8c25000212840ac815f012e02d401f827f066200040a98317040a091c0548ead1e9a04bc03180ae84ff15c412388a2840b202444882051119091e214842e840b0de43d08481113902b605e80ac8407035c31e41a58002057c6238cd6825f06945658add057e2afa062cabb05c22b4205ac5fd016a00040a9815f02b230942438489032604bc062806b0eae099414d412f8002057c0a98c25090e02d404b83170e460e9c2dd80b100f200ac13f830d0f1502d604b800102a6057c0ac831706f604bc25c8c25090e064c05a87230b76080c3ab809913e20e6c706865a84070c343c940b582be02d402a867707920c4c7a680c0816b00040af8c4719ae025c0a98c43034a02d42c98203052d06960d282cf05c22ae20d2cac905822af205ac15f02a603740d285bb025e025c18b85cd01ae0cc465c80b5048e0ac4183412f8002054c0af812f096e03b461284890e4608142dd802b04ff3bc4610412f81da037404b82eb062e04bc4208def066220e2062c0dd04fe3a4406180c50d1616044a2430d875609fa183c3ab0f510be65ab8b47057e2d9a14dc4b90999099664c8264852f05bc2b88b4d16fa0afc5af4265819e1a2a101c06b184a34ec7aa8757019e217a0c9cf5519560d02065c2b1054621a204bc00101be0564251817f069e1a640af80971a76080a01fc00102a6057c0ac80cb01be05640af8153000209940ac815f02a600040658d2b0976064c1ca8e19006200ac623803f02b2) (q (ReplayFast.packedGroup 6 0x21c18d81090ce608dc14380ba827319dc0018cba8213014c0c140f981d63182079c7b702aa2fea075c0310459037e25083e109720d7c472404198fa04e200ac08b08ee037c2fc8c47008218b42b6819f00ea0cdc6f5806f016a005c6d18c25017a03cc2b88129002a09d40758c210c5e33145ba40df8082022c0cf807508ee311c19b8deb00de02d400b80df184a03e4079810902520054783827501d63084345862f05422b8207cc08b08ee03e461241098a720104045833708ee309412680f981e615c2020c08b008203cc69a4041811611dc62380b5028203e40b48deb1ace364c25180df00820db430140f9811611dc62381410002058c60c80b5066a018c0598bbb0462079a05ac08b08ee12f40a08d3b1a6a311c0318283174603cc07a857101f214d405a800101661d3c0f38725012502d625e808b08ee050469a80f901e60a0c0ce86c902d237ac0388129002a042405a40f982da021c6bd85fc816b311c07a86c90e920d341aa838b0bfa02d405f8187023102d61a68c4701ea02d407c81770b2a04620bbc34b032503c616e820f122d022e2ff808b049605041c5821301e1022e04580f180a60482045c5ff02ee0cd407884bd028233dc2ad81610ae20d14045844d088e04040d683f7080903c60a080f102d1084e0358077010e084c2ad41dd8a420582012c2110b2a0774012424b866e000211ec55100e62f6a118c1a50c5d08b601b8100844709843e042198b9a049c56d42178fde1e4c04a87c0808336840204213869e1d22108c69700e632ba102ccc50ada2b920efc0f7081e10042cb81c6839f2d0c5b582c116a501ce2818ad50a8e01cc2fe419384f2245a039c1930a06141c2a385050bf6039c28481df06da0dac03982110696073c66281fd805a245a0e7c0730a8e140c28481df0bf6141c28280e703260da41028a8f03fa322c0e740738a8e140c28481df0bf6141c28280e703260da4102836b06da2a3c0fe80bd00e631940e7c2a10b12084a0c9c5030a12077c2a385fb0bfa348428380e703fa136c26c83a11ade30e422581930b82073a109cb7705922c82108c5fd151e293c52182c914a208162fe8b3d0e7507f60ef85090a0a151c10281fd0a8e077c28282c3011e2c8a0f3c1e7168d08162a381df0a1214140fe85050a122a3c1648ad883fb25ec72e8b950bf9075e0eb8aba837b06f450d41f983f227f20fdc3b5155d015e02b8b3f14120b4459c405783f6015c1668b4e83f7283c15f8a1483b7076c5a141f996060b3458241bd837a2d120f3ca1d00ae2d9a0efc547067e17f20edcb53059a28620ebc9eb059a2b1a0e4c08f035901ce25c854709b61364039821b051202fc03f80810832161461c827a838b0d441a68e6f0502305c0fe41bd859a2d520d9c2cd150506be46688cf101e188445d41ad96ae28741668b4680bf0e44030805f0bbd067e23b863e8323064441c4195896e2fa41848ba28327267434a898e82e305ac60c80b282cf016c0678409023a006c08d859a828f13f42808b42827b173456d811f03c1048e25d8113022e3e4c0918e48826f0b4c4f5413195de290a04ec09d13d5048e60483b7183214444f940f599f2335c08040f3835e128423b8331041605040b380f302d201dc3ab80cf0d161a5c08c40f3835e11dc0a08487090a116c250833102ce116410581691bd601540928d9301e603d408cc0c515a503d61988cad177619e472e8a5c81e70ad41b781b11a8a1d641828bbb0449039658e8b1305822c62068cac715760b0456940b7802a001c05b40cd80b6092a056cc05176230ac0804091869a31d2033c2c714dd00a60198c471869007e7a681148027014c01c806700260cfc06680910052007c56d40298bf206cc19f85cd0e06079c22585bb0bf203b473486b3077a04bc20d853102ca172c62384eb0b4a15a40148da11726351408e8355015a02f47788d8880530cfc07681c5005206b466e409181223ab456d409180a6019c01c85bb01220cfc5b440918bf2155a033c0130072024456d80d101ca019c5b48ec1003d019e01c80cd01da0cec000857100ce27bc07980f50dfe28da072c0910d7a0392068c5f900a5024602985f90072112c7358bef01220e7412640919726019c56c401f97922ad42ee8ade8027014c1c6801317a202445c9803901da15c400f81230232034200fc5710bf2007c152808d011e064c42a401f97a2007a068ca2f0bc628ca00fc02d188e245a009c053071a2e4c1338039067e0004068836b046a17e40098137096e1d742b8813102c60c240748093003e2982098c36b046a0e343ae814f08b6332c13140d1867e0004048838d172615c40688053007203b44f780f5024728dc08ccc470179034619f80531726024c15585f9011d024602980ed01a1019e04982ab011d014e03382f70bfe04640488c91040a014a033c5ff02ee03341818067054a05c41c682a9192205dc19f8ef517260b140bb82bd1042123413440918bfe05dc0484119819a077a029c2f50bfd00e6029811902ee03b40a3812300720c0c03382a502e20e341628269067e3bd4410848d057a04c40a082d8807304640298177019a00e405d828b053a0c6c0ef8c91046d00e62c38119007104c6181806703a205c2091c4790233014c23b81190bf2048c09880d70b9a2fbc5ed8d6f19ee06f41a78d8d02aa) (ReplayFast.packedGroup 6 0x2ec041803b004214342ca811300c200fc0b080230ae20cf419882db027900fe030804702ba08ac73c87b11ebe30b40198c3501c1008e01d8595022601840b08023067a0cc42e6818501d20782011c03b0b2a044c03080230b9a0a940c283f51ebe049a011cdd115b203a40494021810602ec01d859504660994116802100c203cc011819d0792138c7a68531116a0264034810101fe05ec04480a504b609640b382270fce00fc0b781ef035d01a645a815f02b601c4188839700d2021601f80b080d30dbc0ec4021810602ec01d850d0b221654119811302be056c03b8071004205f4034872705ca095c60982e30b9a0ae4092406980d6056c0af803b04ca08b403485cd01ae04a42e4827709d6376c3ab8215010a15e2094c4e30a6622d44768c13052101a603b806b02b6057c01d85910b2a09941168069024a00fc4b78093116a09bc0bf868f09c603dc1d781c503c50496038807700d60b942878257034e38e4609853706a606e44798f3080d301ac01d8ddb182a22d43ab82150522021473e8e40804301c403b806b02b6057c119850b00d216842b8845f1e9a16bc1288cfb06de387c18880210ee606041cb40bb8a1a02ec3b5810501a103c65ac8b7105822d2205dc76b0175031e2d6807b168d031602d81cc81770f0405d81050a1a027205dcc31001a02ba041c50d053e046203ccca30d3a03fa03ac19f15a101ce291828a80030cfc0004005801a001403a825d03260ee2031c25d0325012612e812e808309042b680bd03a50036002807300c6003410d822104ba0a4c00b803b03d2056410880250b0e15c45538ac115362b0c56280490bae0102039c00504ba00ec0f480730232087c5478501001a2b540fd8ea100a300942b8400d84ba0a4c1198158800b0974006808304ce02ec00a8079005e014408c829504ba05b401d829704ce02ec0028efd0a4e0312033c2cb00cd03160b682970a9e09b40bb40518526099c22b80c7025d0036041825d00a2015400a800d025d020e062826704ba02ec041800115510316650826704ba02ec0418acb0bca099c12e80bb010632845ad8285077e17845ae40838062334203fc26101e1003622e852507c50016002800d00f101ce039807b00ee1fca039c3eb19ae01dc03a803b052a0974039821f0442086c5478abb00f6020c70082611e0e3bf406c807f053a09ec0948aab018a296c5838a6b058e09ac49540c58bc61aea041c295007601dc1f58cd700e6087c1108abb00f6005405e834b0262240c0098321121501ce1f58cd700c72b4c12e80c4804b0504293825d002a0414031854f067a01cc11c816b02d2164c09284550dfa09cc012808309ea05cc1cb823a80e7050429380630a9e082c01d829519420fa403a806f00ee014c00d829d04c205da031c14104ba099c03980630002015475e80bb1b25018e0a08527020a0054225814d062e0974282850700e62fa4284803b052a09d403184930b26053c4fa8f5d13e638a438e87b90202022439288d5048e144c409414d802a01cc5f485090a0a097471a8e5d0b2606ac13e8273041a1ee20a0c26704ba0a4c22b81410896099c12e829308ae2eec292814d0076153c19e8e150c3d053612e8267024a0a4c22c814d18c2015a0a0c25d02820a4c7c8416582b20414247876e82b3099c082823d0315039e2b8872703cd00ee13a81c7053e09d4073803b04ba02cc0ac814d00c601a412e824c81cf09d40e3829f01ce097415182a700d22da2073c2a3054e09740b28275038e30c414f82a905f20a642f180e68553115408a42a784ea071c618825d0002088408c42a384ea071c28682a2854b08cc26142a384ba09d40e380b3053f1654281876b0a9100ee01d8c0a853b02f403f8b908537092c05d429996362c4c15f8b18803f14c400f40e7967e2d3c1608b6280a7039c0294195832a014a036c06d00a5048e0918052807f00fc029415382a6014a014c02900a502de05b805281c3038402942398472014a096c12d00a50a5e3088052852b368c02941498292014a09ac13500a5018e03180528303060402942939a76014a0b6c16d00a50a2e2d18052850f19fc02942859aca014a13bc27700a505e60bc8052850734640294281965a014a13fcda100a509d669a805284e71a2c029426f8d32014a134cc0700a5099e25b805284cb133c029425d88ee014a125c4b900a508de25d8052846717e4029423189a6014a116c4d100a5084e2518052838f128402940bb95a2014c05d8d6501ea067e56382bf157502ee029807100ee067c6518527002a34ec05d85930a9e1a2c22580cf08dd02ee05d819f80a6359407a811883370b3c5694193988e014a06fc05307c2037c0c9418780a602b4603818701ee066a008c0530972128406d80110465066e64c8b2c8327014c2508beb080603ac6ac418780a6128460280f70cfd02b602984a1192e19fc07b80ac830b2d2450f82e716e1060e1698a1e82c72cac02941338802071a090c3390bf904260938204820f309402941058aa201cc2a440bb80ee154204ac38b172e156a029c0530bf5022e0ce85f1019e0ec2029c2f70bfe33dc08481630336061402980bb05fe025404582f30c420412029c08b0bfe0e2c0298121010e0cd40ce83a1069e041c06783b102661d2423c8282820f3cfc07e81070e91058e02985ff0242)))) (q (q (ReplayFast.packedGroup 6 0x64004822d02aa09740038047006a378428a8287190e0a2c09a804f0b02380463840358012009e00e80d08033015464c8c970112301414085670511002666b800700123224068825d0b9a3a54644826502be055410881eb02ea01bc6284009800e097409f4007801203d4003815f00ee01ac0ad825d003215c4056827103ee2a3c03381428033001c00c800901ea057c035815b04ba009c05682e5017619e415b81a0804f01dc12e80348033002401080f5000e057c119807100ee01ac0ad825d0032009c01acf4d015202d2013c2e50f062eb40e08ce501ae01a407280f10bae05f200cc26f01090026003806b04ba061a003c101000e029c00c81c701fe0974004840f0d3a092c04583e10b2e059c11983f9092204340b0804302060cf40a940098012040400380ab014e00640e380ff04ba161c01a851501f20ef41fc83f3019e08cc54782650b2e080411f808b0922042c01f8161014a063c1ba8245004e0bf46e84035800e044c00ec211051500260038019038e03fc080825d03963d340ce80db1afa0f841e486f701d5001e07f825d01ea02c403c8007035a14140548bbb0b5e067406d80b909d616642b881e901ea097403c80ff020201f413f8009054215bc05f81bd15aa007401a85550a362a3c0cc814709ae2b3a003c0070b5603d412e80b1020208cc2ca816f15aa22d40518d43151e092448f8917018e23fa003c27f0b56097407a80b100f203fc080807d046608442ca81bd15aa155427c80070c9237dc05f400784ba01e407f81eb0172175c11781570662024c2708ed303c20a3c02581f88007071c04082fb1ab20174003800303850336563813715a503261f0824b0ffa0a2a033c06714c9025e2a9828a81272a040d989e2806f0a2c14380370c1e0c2a028c4690fe500de12e8036807f01445364037806e033401f815101aa05540ab80e701ba025c28a80e9019215c404940e98256145462a8f5f0f5205143d540e7819e033201bc0d5019a05540738265045a03a401b8cf881d30a2c28680e8806f00dc1f983bd09ba18da075c24b082501460288a6881cf1a4c12182810892071c206409398aa024c06fcb6f159a0b4c4f7405980b22dc201fc25d007d01761f8850c807f0334073805d007e0f8423d403f81be033401f83b91ab2058a01fc0cd0a2a05440ab82e501ce01740aa800307c200fa074cf5f04a500fe28a8243076e136470d81e503da00fa073c0cd02aa071c12183b9076e11ec001814b09ba13640ab81230b9e0794394803e80bb03340ab81f102aa14540f6805d03ca139426c8449077a124411b814a81bf03340aa8515006e072c1de84d90f1e097470d815702a20b9401f86c703d900fe04981e1007d035606681550202033e01b83bd09ba11240a48cf8819b055404e40c583c217340c240bb85c60b941b78678815b0344034c069193202b205ac0af01a102c607f8113081e02b6011859680b703d407f825d0aa2044c02d83c90ed614c40268a010309010e0af815d1b3e09740898061044e04f41988042804f0d0470d82270d1201842cb8a01004d02960af8101014e0ef426c8c6101fe097419e83311c4a04f2013c0ed00b22a245398b87144e009c57d404d814a01343b380ff081e044c0268767014a161c07f80f501d60ef42a980d50021013605285870036041429380f9009902962c380a5015a02c4104823d020a2c7c5728dc7075902c60e7876700aa32641168730815b335c06f80ac814b15c40dd8587041208f400d81ff0b122c842eb8b768133184c0b5408980a6020e12e808182c6052401b83bd09ba1364174842680f70974121406980aa061a02cc18316b1014616989e0807f2d840c18b86801b092c006828501e9003608c8075001a00e62938104801b04642c9823300ea0f0403c81070072124c1098c8f01b6003401280b5041a079c08080e70e3a0c5c0448513032100e611980508037148c082400b8016105c07f805504ca106407e80810056006c6618023007202fc12e815b00ee05541e481111eaa016426c834f07fd00e600580ff02b6068a005c039019e036c005806904ca104c247802301ea00fc3ab815f00ee05542a88cab1eaa073c7988357032d00fe07a80230202044c0268551007e155c0d18649017d01a6116840d0072002c067822d0046033406284d900d2001c1dd81a3017e077c0804069845a03540fa40398016056c06780d5020200cc00d811b017d002e06780d5045a008c01c801b00d2002c60c810b081a044c082804d023a3d340e4404d837a16240ed400b8046035401c800b019e006c0118069007208b412e816107720134700807b0ece044c030840d1c0e043c0c28315140101ee2a88bf50bf90136026821d0aa101360808255049e08b401187670226273c206810f06b20e74026807b157501a607b8261181207540994039800e20b2005c0d5019e08b4011800b0036043420681550072154465d81db00d200fc2c481bc80d30484312403f97b2072201cc18d0225008e05d80218b2a0084041822d007605540ab850d02260184349822b1cf2112420680ff0abe1ec2010c083017616542c8850d0042008c068803b02be056c01f806900c202bc11284e303622b6401c862e80d3057c0688061100e1a3c01c87b0807f142c2d0857108be3d34180836f015e0b7c0d88db48047) (q (ReplayFast.packedGroup 5 0xa7c5724009801a000414d801f17a2001400480190326005a00cc38d001a00041d0835104fa02445e8801f000a0a6c06e8047000e025407d80d717be064c071802f00310026006829b003e00045e88ebf000a011c00381930ada331400b81d119aa1ec400482030311005e2e68016803f064c00f8005001a0a6c02380bd06d6156c009401f800a003414d800101ba008c66e801f05aa28ca00fc005001a0a6c0238014803302f400c400d801a045c00f8193000a090a00fc00d016500262b680bd0f82081400485dd0081003600f80050019007e003823c801b003409f401980a20022002c005000e09740b240058032007c00283c10091007e0318cd6803300a400c833b067e007c01e833504ba0a4c2b88195005618bc010402b84ba0032014c019066a004a010c1ef0f61007e12e80b2803309740c9825d02e1005e1198108802b085c00a802d011a214a00ac1fd042d00261308016800f007c00380150b0e002400c8057022e16540bc8f5f181200aa00cc0cb04420062004c007003e00242c380310052032c0578193004100c634e821104e500a600480070166064c121401f8012007c014803500c200ec6048139045200c42fa80ae8077001c0c94035802a00d40e38c870b220a2a01ac03b005100ae006834b044500a600f8009000e00540148269005602cc057802189ca1364296813b0042265a015c00d01ba328c34e8269001a008c07787ef05aa083a00fc007001a00ac00a8009006a037416a803f0166007c057403f84d2149c2a780230a1201fa01ac029005700ac01a803b800e002401d8cbd013100ee08b80310776144406b8114806b00ac0038035001a00c46268286806b001c015811700e631aa015c007032600241214029800e01d2012c1ad18c2037a00ac00700290066563819b15a1005600a8019025e064c67c4019803200ac6308025038e16540da8230804b00640158009001a011c61680d901c100660048015003200d408b401980ae06dc08b4015801200340238193001a30b41e4867709b2284405980d900560382004c26704ba0a14004847b1822097400a83b70896030200bc2dd0f81002612e801701660024097401784ba08cc13a8295001a00942b8801700ea08441e08455191e001403681e700523d7c317401784ba003413a848704ce115c1e080050ae2079c317803b00a60a5400b823304223d7c13986ff017a06a404f81a480130f0400240078012097400380470032075c00e8c110199007600e828705162b4c09b8bf68033092c00c800300f5006604e86770d3a006401ac2110191006661680ef0fde008c13c400984ba001c023822d0012) (ReplayFast.packedGroup 4 0x1943af400b801a0024002800700160cec19f83350002016c2a8810101fe355405381bf1b2213ec08f81e1018a01646ac8082801700240068005000e003c03b80c305420324005400f801e002400280070aa2035400882d90b9a004c50081e105da1ae2009cb25150a2c2c0f982ef118d00460b0800d1e6239c43a3400f801a0024002800702b6054407f800f0aa2004429a860f0516002a008c2651cf20b640f080c50b9a30640018058801f00240ad8101006603fc0028007018603e434e823d0aae009411785d701710036004800d05060574319400d8022003c00681c7071a00140038b9300260e7c00a812d00a608d428a825e802b05240228263016e081a009c1c717a202dc0968207029100462ad8009000a00440098335001a0e341a7805f006d004e19a80110012374c6cb81d102aa23b2008c38d000e04142a8801b0a522f1c6cb400f801a034c0078010801b00240028007001a021c6c280230ae217340268a01011e2dea006c005001a167c0098218801b02f400a8a3080130014006829b008e001c06e801f0012005c2ad836b0f821fe40c987ef017a0144519828d0a99005e0048007001a0a6c00f87f9000a000406e80470b9a049c0c9801706d60e841c787a100a200645c1855919ba3c1c37682f10fc100662c5858916fe))) (q (ReplayFast.packedGroup 2 0x3400280070022055461f8013015e0f84134852d0a85004e013800f800a002c06e80090002001c007801102aa004c04d823d01a1004e5558ca306260284569401183ae00e404e400f9822335c03d80cc80030cfc19a800d001e3934000400f800a13ea000c007067e154400083350016001456d812703c2) (q (ReplayFast.packedGroup 1 0x2c001800102aa0072000c007000a0024132800f0016000c0068001012e30aa000c00500120004132800f0016000c0ee80cc8017003c00482650016) (ReplayFast.packedGroup 0 0x400385fc800300240028265001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20993 : (runProg 6 (evenMask 217) (s20993,get4 s20993 0) p20993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s20993 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5061,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1001 24),Z6815,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R Z1973 u104 104),(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨(R u65 Z227 65),Z5236,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),(R (R Z7354 u40 40) u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2306 45),Z3756⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5443,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z7586,Z1394,Z1394⟩,(R u49 Z2532 49),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z5656 u106 106),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z7824,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u103 Z2823 103),(R (R Z4715 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5100 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1035,Z6863,Z1035,Z1035⟩,(R u109 Z2121 109),Z3458⟩,⟨⟨Z283,(R Z5294 u106 106),Z283,Z283⟩,⟨(R u24 Z1215 24),(R (R Z7417 u16 16) u80 80),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u109 Z2357 109),Z3866⟩,⟨⟨(R u76 Z496 76),(R (R Z5497 u62 62) u126 126),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u60 Z1420 60),(R (R Z7708 u40 40) u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u49 Z2591 49),Z4406⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5710 u100 100) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1653 u80 80) u88 88),(R u113 Z2928 113),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5136 u62 62) u126 126),Z88,Z88⟩,⟨Z1095,Z6964,Z1095,Z1095⟩,Z2210,Z3563⟩,⟨⟨Z299,Z5357,Z299,Z299⟩,⟨Z1304,(R (R Z7448 u16 16) u80 80),Z1304,Z1304⟩,(R u109 (R u103 Z2423 103) 109),(R (R Z4043 u62 62) u126 126)⟩,⟨⟨(R u76 Z548 76),Z5537,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1461 u124 124),(R (R Z7742 u40 40) u104 104),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u60 Z2648 60),Z4498⟩,⟨⟨Z932,(R (R (R Z5777 u62 62) u100 100) u126 126),Z932,Z932⟩,Z1765,(R u63 (R u60 Z3006 60) 63),(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5194,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R (R Z7199 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2241,Z3619⟩,⟨⟨(R u103 Z342 103),(R (R (R Z5401 u62 62) u106 106) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1355,(R (R Z7476 u16 16) u80 80),Z1355,Z1355⟩,(R u113 Z2510 113),Z4194⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5598 u100 100),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1503 29),Z7794,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2750,(R (R (R Z4583 u62 62) u100 100) u126 126)⟩,⟨⟨Z984,(R (R Z6756 u40 40) u104 104),Z984,Z984⟩,(R u109 (R u103 Z1899 103) 109),(R u60 Z3067 60),(R (R Z4847 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5066 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z6840 u40 40) u104 104),Z1005,Z1005⟩,(R u103 Z2016 103),Z3333⟩,⟨⟨Z247,(R (R Z5245 u62 62) u126 126),Z247,Z247⟩,⟨(R u24 Z1203 24),Z7386,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 Z2315 109),Z3762⟩,⟨⟨(R u65 Z440 65),(R (R Z5452 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R (R Z7606 u40 40) u104 104),Z1406,Z1406⟩,(R u113 Z2552 113),(R (R Z4306 u62 62) u126 126)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5666 u100 100),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7849,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u24 Z2844 24),Z4756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5108 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1039,Z6904,Z1039,Z1039⟩,Z2150,Z3465⟩,⟨⟨Z287,(R (R Z5308 u62 62) u126 126),Z287,Z287⟩,⟨(R u24 Z1219 24),(R (R Z7435 u16 16) u80 80),(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z2382,Z3881⟩,⟨⟨(R Z510 u106 106),Z5510,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1428 60),Z7713,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2605 113),Z4426⟩,⟨⟨Z894,(R (R Z5723 u62 62) u126 126),Z894,Z894⟩,(R u49 (R u1 Z1679 1) 49),(R Z2942 u125 125),Z4788⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5144,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),Z6998,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2219,Z3572⟩,⟨⟨(R Z323 u39 39),(R Z5363 u100 100),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1322,(R (R Z7454 u16 16) u80 80),Z1322,Z1322⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z4138⟩,⟨⟨Z557,(R (R Z5557 u62 62) u126 126),Z557,Z557⟩,⟨(R u29 Z1477 29),(R (R Z7746 u40 40) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2675 u100 100) u124 124),(R Z4516 u100 100)⟩,⟨⟨Z941,(R (R (R Z5800 u62 62) u106 106) u126 126),Z941,Z941⟩,(R Z1815 u100 100),(R (R Z3046 u124 124) u127 127),Z4821⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5204,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1149 24),(R (R Z7257 u40 40) u104 104),(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u60 Z2245 60),Z3675⟩,⟨⟨(R u103 Z346 103),(R (R Z5410 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1359,Z7490,Z1359,Z1359⟩,(R u113 Z2514 113),Z4210⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5603,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z7801 u40 40) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2781 u126 126),(R (R Z4615 u62 62) u126 126)⟩,⟨⟨Z989,(R (R Z6782 u16 16) u80 80),Z989,Z989⟩,(R u109 Z1917 109),(R (R u60 Z3074 60) u64 64),(R (R Z4857 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5078 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z6849,Z1009,Z1009⟩,(R u103 Z2023 103),Z3385⟩,⟨⟨Z263,(R Z5261 u106 106),Z263,Z263⟩,⟨(R u24 Z1207 24),(R (R Z7404 u16 16) u80 80),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3793⟩,⟨⟨(R Z455 u77 77),Z5460,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1410,Z7630,Z1410,Z1410⟩,(R u113 Z2556 113),Z4326⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5689 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u93 Z1590 93),(R u128 Z2868 128),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2157,Z3495⟩,⟨⟨Z291,Z5323,Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u63 (R u45 Z2394 45) 63),Z3886⟩,⟨⟨(R u76 Z539 76),Z5521,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1442 76),Z7720,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2615 113),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨Z920,(R (R Z5741 u62 62) u126 126),Z920,Z920⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2994 u124 124) u126 126),(R (R Z4797 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z7017,Z1128,Z1128⟩,Z2225,Z3589⟩,⟨⟨Z331,Z5368,Z331,Z331⟩,⟨Z1333,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z1333,Z1333⟩,(R u128 Z2473 128),(R Z4162 u106 106)⟩,⟨⟨(R u76 Z595 76),(R (R Z5575 u62 62) u126 126),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1486 93),(R (R Z7770 u40 40) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2679 u100 100) u124 124),Z4538⟩,⟨⟨Z967,(R Z5838 u106 106),Z967,Z967⟩,Z1826,(R (R Z3050 u124 124) u127 127),Z4827⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5213,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1161,Z7272,Z1161,Z1161⟩,(R u60 Z2254 60),Z3716⟩,⟨⟨(R u24 Z356 24),Z5426,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1376,Z7517,Z1376,Z1376⟩,(R u113 Z2518 113),(R Z4216 u100 100)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5633 u106 106),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z7806 u40 40) u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2786 u126 126),(R (R (R Z4667 u62 62) u106 106) u126 126)⟩,⟨⟨Z993,Z6793,Z993,Z993⟩,Z1956,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4884 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5090,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,(R (R Z6858 u40 40) u104 104),Z1024,Z1024⟩,(R (R u103 Z2027 103) u104 104),Z3452⟩,⟨⟨Z276,(R (R (R Z5275 u62 62) u100 100) u126 126),Z276,Z276⟩,⟨(R u24 Z1211 24),(R (R Z7412 u16 16) u80 80),(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R u45 Z2333 45),Z3854⟩,⟨⟨Z478,(R Z5488 u106 106),Z478,Z478⟩,⟨Z1414,(R (R Z7697 u40 40) u104 104),Z1414,Z1414⟩,(R u49 Z2579 49),Z4378⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5696 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1606,Z2893,Z4771⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5125 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z6948,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2197,Z3506⟩,⟨⟨Z295,(R (R Z5338 u62 62) u126 126),Z295,Z295⟩,⟨(R u93 Z1287 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 (R u103 Z2410 103) 109),(R Z4011 u100 100)⟩,⟨⟨(R u76 Z544 76),(R Z5532 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1450,(R (R Z7733 u40 40) u104 104),Z1450,Z1450⟩,Z2628,(R Z4475 u100 100)⟩,⟨⟨Z926,(R (R (R Z5759 u62 62) u100 100) u126 126),Z926,Z926⟩,(R (R Z1760 u100 100) u106 106),(R (R (R Z2998 u106 106) u124 124) u126 126),Z4802⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5181 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z7079 u16 16) u80 80),Z1140,Z1140⟩,Z2237,Z3613⟩,⟨⟨(R u103 Z335 103),(R Z5377 u100 100),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1345,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z1345,Z1345⟩,(R u113 Z2506 113),Z4170⟩,⟨⟨(R u76 Z605 76),Z5587,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7774 u40 40) u104 104),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2708 113),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨Z972,(R (R (R Z5848 u62 62) u106 106) u126 126),Z972,Z972⟩,Z1833,(R u60 Z3060 60),Z4838⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5225 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1194,(R (R Z7300 u16 16) u80 80),Z1194,Z1194⟩,(R (R (R Z2289 u100 100) u106 106) u124 124),Z3735⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5432,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1384,Z7554,Z1384,Z1384⟩,(R u49 Z2527 49),Z4230⟩,⟨⟨Z714,(R (R Z5645 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1554 29),(R (R Z7813 u40 40) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u103 Z2816 103),(R (R Z4702 u62 62) u126 126)⟩,⟨⟨Z997,Z6803,Z997,Z997⟩,Z1969,(R u128 Z3310 128),(R (R Z4899 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5062,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1002 24),Z6833,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R Z1974 u104 104),Z3321⟩,⟨⟨(R u65 Z232 65),(R Z5237 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z7362 u40 40) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3758⟩,⟨⟨(R u1 Z408 1),(R Z5447 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R (R Z7589 u40 40) u104 104),Z1395,Z1395⟩,(R u113 Z2549 113),Z4254⟩,⟨⟨Z724,Z5657,Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7828,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u103 Z2832 103),Z4751⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5103,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1036 u88 88),Z6869,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2122 109),Z3460⟩,⟨⟨Z284,(R (R (R Z5296 u62 62) u106 106) u126 126),Z284,Z284⟩,⟨(R u24 Z1216 24),(R (R Z7419 u16 16) u80 80),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u109 Z2359 109),Z3868⟩,⟨⟨(R u76 Z497 76),Z5499,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u60 Z1422 60),(R (R Z7709 u40 40) u104 104),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2602 113),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2933 113),Z4784⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5138 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1098 24),(R (R Z6984 u40 40) u104 104),(R u24 Z1098 24),(R u24 Z1098 24)⟩,Z2212,Z3564⟩,⟨⟨Z300,Z5358,Z300,Z300⟩,⟨Z1307,(R (R Z7449 u16 16) u80 80),Z1307,Z1307⟩,Z2435,Z4122⟩,⟨⟨Z551,Z5538,Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R Z7743 u40 40) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2651,(R (R Z4505 u62 62) u126 126)⟩,⟨⟨Z933,(R Z5779 u100 100),Z933,Z933⟩,(R u103 Z1808 103),(R u60 Z3009 60),Z4814⟩⟩,⟨⟨⟨Z139,Z5196,Z139,Z139⟩,⟨(R Z1145 u88 88),Z7220,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2242,Z3620⟩,⟨⟨Z343,Z5404,Z343,Z343⟩,⟨Z1356,(R (R Z7480 u16 16) u80 80),Z1356,Z1356⟩,(R u113 Z2511 113),Z4202⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5599,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z7797 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2764,(R (R (R Z4584 u62 62) u100 100) u126 126)⟩,⟨⟨Z985,(R (R Z6771 u40 40) u104 104),Z985,Z985⟩,(R u109 Z1906 109),(R u60 Z3068 60),(R Z4849 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5071 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1006 24),Z6841,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u103 Z2019 103),Z3339⟩,⟨⟨Z256,Z5249,Z256,Z256⟩,⟨(R u24 Z1204 24),(R (R Z7398 u16 16) u80 80),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u109 Z2318 109),Z3763⟩,⟨⟨(R u65 Z441 65),(R Z5457 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R (R Z7610 u40 40) u104 104),Z1407,Z1407⟩,(R u113 Z2553 113),Z4314⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R Z5670 u62 62) u100 100) u126 126),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u93 Z1580 93),(R u24 Z2847 24),Z4757⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5109,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),(R (R Z6909 u40 40) u104 104),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2151,Z3467⟩,⟨⟨Z288,Z5313,Z288,Z288⟩,⟨(R u24 Z1220 24),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u24 Z1220 24),(R u24 Z1220 24)⟩,(R u45 Z2383 45),Z3882⟩,⟨⟨Z512,(R Z5514 u106 106),Z512,Z512⟩,⟨(R u60 Z1431 60),Z7715,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2612 113),(R Z4431 u100 100)⟩,⟨⟨Z904,(R Z5732 u106 106),Z904,Z904⟩,(R u113 (R u65 Z1695 65) 113),Z2946,(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5146 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1111 24),(R (R Z7009 u40 40) u104 104),(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2220,Z3574⟩,⟨⟨Z328,Z5364,Z328,Z328⟩,⟨Z1327,(R (R Z7455 u16 16) u80 80),Z1327,Z1327⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z4146⟩,⟨⟨Z564,(R Z5566 u106 106),Z564,Z564⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7748,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R Z2676 u124 124),(R Z4527 u106 106)⟩,⟨⟨Z959,(R (R Z5805 u62 62) u126 126),Z959,Z959⟩,Z1820,(R (R Z3047 u124 124) u127 127),Z4822⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5206 u62 62) u126 126),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1154 24),(R (R Z7265 u40 40) u104 104),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u60 Z2248 60),Z3707⟩,⟨⟨Z347,(R (R Z5413 u62 62) u126 126),Z347,Z347⟩,⟨Z1360,Z7495,Z1360,Z1360⟩,(R u113 Z2515 113),Z4212⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z5606 u62 62) u126 126),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z7803 u40 40) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2782 u126 126),(R Z4651 u106 106)⟩,⟨⟨(R u24 Z990 24),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u24 Z990 24),(R u24 Z990 24)⟩,Z1924,(R (R u60 Z3075 60) u64 64),(R Z4859 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5081 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z6850,Z1018,Z1018⟩,(R (R u103 Z2024 103) u104 104),Z3424⟩,⟨⟨Z265,(R (R Z5266 u62 62) u126 126),Z265,Z265⟩,⟨(R u24 Z1208 24),(R (R Z7405 u16 16) u80 80),(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z2329,Z3823⟩,⟨⟨Z459,(R (R Z5462 u62 62) u126 126),Z459,Z459⟩,⟨Z1411,(R (R Z7689 u40 40) u104 104),Z1411,Z1411⟩,(R u113 Z2557 113),Z4354⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z5691 u62 62) u106 106) u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u93 Z1591 93),(R u128 Z2871 128),(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,(R (R Z6939 u16 16) u80 80),Z1065,Z1065⟩,Z2158,Z3496⟩,⟨⟨Z292,(R (R Z5325 u62 62) u126 126),Z292,Z292⟩,⟨Z1278,(R (R Z7440 u16 16) u80 80),Z1278,Z1278⟩,(R u45 Z2395 45),Z3990⟩,⟨⟨(R u76 Z541 76),(R Z5525 u106 106),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1444,Z7721,Z1444,Z1444⟩,(R u113 Z2616 113),(R (R Z4464 u62 62) u126 126)⟩,⟨⟨Z921,Z5743,Z921,Z921⟩,Z1723,(R (R (R Z2995 u106 106) u124 124) u126 126),Z4799⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5163 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z7068 u16 16) u80 80),Z1131,Z1131⟩,Z2229,Z3591⟩,⟨⟨Z332,Z5369,Z332,Z332⟩,⟨Z1336,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z1336,Z1336⟩,(R (R Z2483 u80 80) u104 104),(R Z4163 u106 106)⟩,⟨⟨(R u76 Z599 76),Z5577,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1489 93),(R (R Z7771 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2680 u100 100) u124 124),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z968,(R Z5839 u106 106),Z968,Z968⟩,Z1827,(R u60 Z3054 60),(R Z4831 u106 106)⟩⟩,⟨⟨⟨Z179,Z5217,Z179,Z179⟩,⟨Z1167,Z7281,Z1167,Z1167⟩,(R u60 Z2256 60),Z3719⟩,⟨⟨(R u24 Z359 24),Z5427,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1380,Z7547,Z1380,Z1380⟩,(R u113 Z2519 113),(R Z4226 u106 106)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R (R Z5636 u62 62) u106 106) u126 126),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z7808 u40 40) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2787,(R (R (R Z4668 u62 62) u106 106) u126 126)⟩,⟨⟨(R u24 Z994 24),Z6795,(R u24 Z994 24),(R u24 Z994 24)⟩,Z1957,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4887 u62 62) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5091,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R (R Z6859 u40 40) u104 104),Z1025,Z1025⟩,(R (R u103 Z2028 103) u104 104),Z3454⟩,⟨⟨Z277,(R Z5278 u106 106),Z277,Z277⟩,⟨(R u24 Z1212 24),(R (R Z7413 u16 16) u80 80),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u45 Z2334 45),Z3860⟩,⟨⟨(R u76 Z486 76),(R Z5489 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1415,(R (R Z7705 u40 40) u104 104),Z1415,Z1415⟩,(R u49 Z2586 49),(R Z4382 u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5700 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1629 u16 16) u64 64),(R u49 Z2895 49),Z4772⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5127,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z6952,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2198,Z3521⟩,⟨⟨Z296,Z5341,Z296,Z296⟩,⟨(R u93 Z1292 93),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2412 109),(R Z4023 u106 106)⟩,⟨⟨(R u76 Z545 76),Z5533,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1451 76),Z7734,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u60 Z2645 60),(R Z4488 u106 106)⟩,⟨⟨Z927,(R (R Z5770 u100 100) u106 106),Z927,Z927⟩,(R Z1761 u100 100),Z2999,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5185 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,(R (R Z7145 u40 40) u104 104),Z1141,Z1141⟩,Z2238,Z3614⟩,⟨⟨(R u103 Z336 103),(R (R (R Z5380 u62 62) u100 100) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1348,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z1348,Z1348⟩,(R u113 Z2507 113),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u76 Z606 76),Z5593,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1500,Z7776,Z1500,Z1500⟩,(R u113 Z2714 113),(R Z4567 u100 100)⟩,⟨⟨Z979,(R (R Z5855 u62 62) u126 126),Z979,Z979⟩,Z1834,(R u60 Z3061 60),Z4840⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5228 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R (R Z7301 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 Z2297 45),Z3737⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5436 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1385,Z7555,Z1385,Z1385⟩,(R u49 Z2528 49),Z4231⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5648 u62 62) u126 126),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z7815 u40 40) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2817,(R (R Z4703 u62 62) u126 126)⟩,⟨⟨Z998,Z6807,Z998,Z998⟩,Z1970,(R u128 (R (R (R Z3311 u124 124) u126 126) u127 127) 128),Z5057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5063 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,Z6834,Z1003,Z1003⟩,(R Z1976 u104 104),Z3323⟩,⟨⟨(R u65 Z233 65),Z5242,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,(R (R Z7375 u40 40) u104 104),Z1200,Z1200⟩,(R u109 Z2313 109),Z3759⟩,⟨⟨(R u1 Z420 1),Z5448,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1401,(R (R Z7597 u40 40) u104 104),Z1401,Z1401⟩,(R u113 Z2550 113),Z4270⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5658,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z7830,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2835 u127 127),Z4754⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5104,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u88 88),Z6871,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2128 109),Z3462⟩,⟨⟨Z285,(R (R Z5301 u62 62) u126 126),Z285,Z285⟩,⟨(R u24 Z1217 24),(R (R Z7420 u16 16) u80 80),(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R u109 Z2364 109),Z3875⟩,⟨⟨(R u76 Z499 76),(R (R Z5501 u62 62) u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1424,(R (R Z7710 u40 40) u104 104),Z1424,Z1424⟩,(R u113 Z2603 113),(R (R Z4416 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5718 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2934 113),Z4785⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5141 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1099 24),Z6987,(R u24 Z1099 24),(R u24 Z1099 24)⟩,Z2217,Z3566⟩,⟨⟨Z308,Z5359,Z308,Z308⟩,⟨Z1309,(R (R Z7450 u16 16) u80 80),Z1309,Z1309⟩,(R (R Z2456 u40 40) u64 64),Z4126⟩,⟨⟨Z554,(R (R Z5540 u62 62) u126 126),Z554,Z554⟩,⟨(R u29 Z1469 29),(R (R Z7744 u40 40) u104 104),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2661,(R (R Z4506 u62 62) u126 126)⟩,⟨⟨Z934,(R (R (R Z5781 u62 62) u100 100) u126 126),Z934,Z934⟩,(R u103 Z1809 103),(R u63 Z3018 63),Z4815⟩⟩,⟨⟨⟨Z160,Z5197,Z160,Z160⟩,⟨(R Z1147 u88 88),(R (R Z7240 u40 40) u104 104),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2243,Z3639⟩,⟨⟨(R u103 Z344 103),(R (R Z5406 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1357,(R (R Z7481 u16 16) u80 80),Z1357,Z1357⟩,(R u113 Z2512 113),Z4206⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z5601 u106 106),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7798 u40 40) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2773,(R Z4596 u106 106)⟩,⟨⟨Z986,(R (R Z6779 u16 16) u80 80),Z986,Z986⟩,(R u109 (R u103 Z1911 103) 109),(R u60 Z3072 60),(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5076,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1007 24),Z6842,(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u103 Z2021 103),Z3351⟩,⟨⟨Z261,(R Z5251 u106 106),Z261,Z261⟩,⟨(R u24 Z1205 24),(R (R Z7400 u16 16) u80 80),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u109 Z2319 109),Z3764⟩,⟨⟨(R u65 Z447 65),Z5458,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z7615,Z1408,Z1408⟩,(R u113 Z2554 113),Z4318⟩,⟨⟨(R Z750 u13 13),(R Z5673 u106 106),(R Z750 u13 13),(R Z750 u13 13)⟩,(R u93 Z1581 93),(R u24 Z2853 24),(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5111,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R (R Z6932 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2152,Z3488⟩,⟨⟨Z289,Z5316,Z289,Z289⟩,⟨(R u24 Z1221 24),(R (R Z7437 u16 16) u80 80),(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R u63 (R u45 Z2385 45) 63),Z3883⟩,⟨⟨Z531,Z5516,Z531,Z531⟩,⟨Z1440,Z7716,Z1440,Z1440⟩,(R u113 Z2613 113),Z4446⟩,⟨⟨Z906,(R Z5734 u106 106),Z906,Z906⟩,(R u113 (R u65 Z1701 65) 113),(R u60 Z2962 60),Z4793⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5148 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R Z7011 u40 40) u104 104),Z1114,Z1114⟩,Z2223,Z3575⟩,⟨⟨Z329,(R Z5366 u106 106),Z329,Z329⟩,⟨Z1329,(R (R Z7458 u16 16) u80 80),Z1329,Z1329⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z4150 u100 100)⟩,⟨⟨(R u76 Z593 76),(R Z5568 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1484 93),Z7756,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2677 u100 100),(R Z4528 u106 106)⟩,⟨⟨Z960,(R (R Z5809 u62 62) u126 126),Z960,Z960⟩,Z1821,(R (R Z3048 u124 124) u127 127),(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨Z173,Z5208,Z173,Z173⟩,⟨(R u24 Z1155 24),(R (R Z7266 u40 40) u104 104),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u60 Z2250 60),Z3708⟩,⟨⟨Z353,Z5420,Z353,Z353⟩,⟨Z1363,Z7498,Z1363,Z1363⟩,(R u113 Z2516 113),(R Z4214 u100 100)⟩,⟨⟨Z671,(R (R (R Z5615 u62 62) u100 100) u126 126),Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z7804 u40 40) u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2784 u126 126),(R Z4654 u106 106)⟩,⟨⟨Z991,(R (R Z6787 u16 16) u80 80),Z991,Z991⟩,Z1943,(R (R u60 Z3077 60) u64 64),(R (R (R Z4866 u62 62) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5086 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z6856 u40 40) u104 104),Z1019,Z1019⟩,(R (R u103 Z2025 103) u104 104),Z3427⟩,⟨⟨Z267,(R Z5268 u100 100),Z267,Z267⟩,⟨(R u24 Z1209 24),(R (R Z7406 u16 16) u80 80),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 Z2330 45),Z3825⟩,⟨⟨Z465,(R (R (R Z5471 u62 62) u100 100) u126 126),Z465,Z465⟩,⟨Z1412,Z7691,Z1412,Z1412⟩,(R u113 Z2558 113),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5693,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u93 Z1593 93),(R u128 Z2877 128),Z4768⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5117 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2159,Z3498⟩,⟨⟨Z293,Z5329,Z293,Z293⟩,⟨(R u93 Z1281 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3994⟩,⟨⟨(R u76 Z542 76),Z5526,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u76 Z1445 76),Z7724,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2617 113),Z4470⟩,⟨⟨Z922,(R (R Z5745 u62 62) u126 126),Z922,Z922⟩,Z1737,(R (R Z2996 u106 106) u124 124),Z4800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5174 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R (R Z7071 u16 16) u80 80),Z1138,Z1138⟩,Z2235,Z3595⟩,⟨⟨(R u103 Z333 103),(R (R Z5371 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1342,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z1342,Z1342⟩,(R u49 Z2500 49),Z4166⟩,⟨⟨(R u76 Z600 76),(R (R Z5579 u62 62) u126 126),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1490 93),(R (R Z7772 u40 40) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2682 49),(R (R Z4547 u62 62) u126 126)⟩,⟨⟨Z969,(R (R (R Z5841 u62 62) u106 106) u126 126),Z969,Z969⟩,Z1828,(R u60 Z3055 60),Z4833⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5220 u62 62) u126 126),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1190,(R (R Z7298 u16 16) u80 80),Z1190,Z1190⟩,(R u60 Z2259 60),Z3722⟩,⟨⟨(R u24 Z365 24),(R (R Z5429 u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1382,Z7549,Z1382,Z1382⟩,(R u113 Z2521 113),(R Z4227 u106 106)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5638,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z7809 u40 40) u104 104),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u63 Z2796 63),(R (R Z4686 u62 62) u126 126)⟩,⟨⟨(R u24 Z995 24),Z6800,(R u24 Z995 24),(R u24 Z995 24)⟩,Z1967,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4892 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5095 u106 106),Z35,Z35⟩,⟨Z1030,(R (R Z6860 u40 40) u104 104),Z1030,Z1030⟩,(R u103 Z2029 103),Z3455⟩,⟨⟨Z281,(R (R Z5283 u62 62) u126 126),Z281,Z281⟩,⟨(R u24 Z1213 24),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u45 Z2336 45),Z3861⟩,⟨⟨(R u76 Z488 76),(R Z5490 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 Z1417 60),(R (R Z7706 u40 40) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2588 49),(R Z4394 u106 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5703 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u128 Z1639 128),(R u113 Z2921 113),Z4775⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5128 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),Z6961,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2199,Z3545⟩,⟨⟨Z297,Z5347,Z297,Z297⟩,⟨(R u93 Z1293 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 (R u103 Z2419 103) 109),Z4034⟩,⟨⟨(R u76 Z546 76),(R Z5535 u106 106),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1453 76),Z7735,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u60 Z2646 60),Z4491⟩,⟨⟨Z930,(R (R (R (R Z5772 u62 62) u100 100) u106 106) u126 126),Z930,Z930⟩,(R (R Z1762 u100 100) u106 106),(R u63 (R u60 Z3000 60) 63),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5188 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R (R Z7192 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2239,Z3615⟩,⟨⟨Z340,(R (R Z5388 u62 62) u126 126),Z340,Z340⟩,⟨Z1352,(R (R Z7468 u16 16) u80 80),Z1352,Z1352⟩,(R u113 Z2508 113),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨(R u76 Z607 76),Z5594,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1501 29),Z7779,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2720 113),(R Z4568 u100 100)⟩,⟨⟨Z980,(R (R Z5858 u62 62) u126 126),Z980,Z980⟩,Z1838,(R u60 Z3062 60),(R Z4842 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5229,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R Z7305 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2298 45),Z3739⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5438,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1388,Z7564,Z1388,Z1388⟩,(R u49 Z2529 49),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5653 u100 100),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7820,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u103 Z2819 103),(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z999,(R (R Z6810 u40 40) u104 104),Z999,Z999⟩,(R Z1971 u104 104),(R u128 (R (R (R Z3312 u124 124) u126 126) u127 127) 128),Z5058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z6839,Z1004,Z1004⟩,(R u103 Z2015 103),Z3328⟩,⟨⟨(R Z244 u77 77),Z5243,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1202 24),Z7381,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u109 Z2314 109),Z3760⟩,⟨⟨(R u65 Z434 65),Z5449,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R (R Z7605 u40 40) u104 104),Z1404,Z1404⟩,(R u113 Z2551 113),Z4278⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5661 u62 62) u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7840,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2840,Z4755⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5105 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z6872,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z2133 u106 106),Z3463⟩,⟨⟨Z286,(R (R Z5305 u62 62) u126 126),Z286,Z286⟩,⟨(R u24 Z1218 24),(R (R Z7434 u16 16) u80 80),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R (R Z2381 u106 106) u126 126),Z3880⟩,⟨⟨Z502,(R (R Z5504 u62 62) u126 126),Z502,Z502⟩,⟨(R u60 Z1426 60),Z7712,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2604 113),Z4422⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5719,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2939 113),Z4787⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5142,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),Z6994,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2218,Z3570⟩,⟨⟨Z317,(R (R Z5361 u62 62) u126 126),Z317,Z317⟩,⟨Z1321,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z1321,Z1321⟩,(R (R Z2458 u16 16) u64 64),Z4134⟩,⟨⟨Z556,(R (R (R Z5549 u62 62) u100 100) u126 126),Z556,Z556⟩,⟨(R u29 Z1473 29),(R (R Z7745 u40 40) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2667,(R (R Z4508 u62 62) u126 126)⟩,⟨⟨Z936,(R (R (R Z5784 u62 62) u100 100) u126 126),Z936,Z936⟩,Z1811,Z3045,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5203,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1148,Z7250,Z1148,Z1148⟩,Z2244,Z3672⟩,⟨⟨(R u103 Z345 103),Z5408,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1358,(R (R Z7483 u16 16) u80 80),Z1358,Z1358⟩,(R u113 Z2513 113),Z4208⟩,⟨⟨(R u76 Z615 76),Z5602,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1508 29),(R (R Z7800 u40 40) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2776,(R (R Z4614 u62 62) u126 126)⟩,⟨⟨Z988,(R (R Z6780 u16 16) u80 80),Z988,Z988⟩,(R u109 (R u103 Z1912 103) 109),(R (R u60 Z3073 60) u64 64),Z4855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5077,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1008 24),(R (R Z6848 u40 40) u104 104),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u103 Z2022 103),Z3352⟩,⟨⟨Z262,(R (R Z5256 u62 62) u126 126),Z262,Z262⟩,⟨(R u24 Z1206 24),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u109 Z2322 109),Z3774⟩,⟨⟨(R u65 Z452 65),Z5459,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,Z7620,Z1409,Z1409⟩,(R u113 Z2555 113),Z4322⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5678 u62 62) u126 126),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u93 Z1582 93),Z2867,Z4759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5113 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z6935 u16 16) u80 80),Z1042,Z1042⟩,Z2156,Z3489⟩,⟨⟨Z290,Z5322,Z290,Z290⟩,⟨(R u24 Z1223 24),(R (R Z7438 u16 16) u80 80),(R u24 Z1223 24),(R u24 Z1223 24)⟩,(R u45 Z2386 45),Z3885⟩,⟨⟨(R Z536 u12 12),(R (R Z5519 u62 62) u126 126),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1441,Z7718,Z1441,Z1441⟩,(R u113 Z2614 113),Z4450⟩,⟨⟨Z907,(R (R (R Z5736 u62 62) u106 106) u126 126),Z907,Z907⟩,(R u113 (R u65 Z1704 65) 113),(R (R (R Z2993 u106 106) u124 124) u126 126),Z4794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5150 u100 100) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R (R Z7013 u40 40) u104 104),Z1127,Z1127⟩,Z2224,Z3578⟩,⟨⟨(R u103 Z330 103),Z5367,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1330,(R (R Z7459 u16 16) u80 80),Z1330,Z1330⟩,(R u128 Z2467 128),(R Z4151 u100 100)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1485 93),(R (R Z7769 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2678 u100 100) u124 124),Z4532⟩,⟨⟨Z962,(R (R Z5812 u62 62) u126 126),Z962,Z962⟩,Z1822,(R Z3049 u124 124),Z4826⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5211,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1158 24),(R (R Z7269 u40 40) u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2253,Z3715⟩,⟨⟨Z354,(R Z5424 u106 106),Z354,Z354⟩,⟨Z1368,Z7516,Z1368,Z1368⟩,(R u113 Z2517 113),(R Z4215 u100 100)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5623 u62 62) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z7805 u40 40) u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2785 u126 126),(R (R (R Z4666 u62 62) u106 106) u126 126)⟩,⟨⟨Z992,(R (R Z6790 u16 16) u80 80),Z992,Z992⟩,(R Z1946 u40 40),(R (R u60 Z3078 60) u64 64),(R (R Z4874 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z6857 u40 40) u104 104),Z1023,Z1023⟩,(R (R u103 Z2026 103) u104 104),Z3451⟩,⟨⟨Z275,(R (R Z5270 u100 100) u106 106),Z275,Z275⟩,⟨(R u24 Z1210 24),(R (R Z7408 u16 16) u80 80),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u45 Z2331 45),Z3830⟩,⟨⟨Z476,(R (R Z5479 u62 62) u126 126),Z476,Z476⟩,⟨Z1413,Z7695,Z1413,Z1413⟩,Z2574,(R (R Z4364 u62 62) u126 126)⟩,⟨⟨(R Z776 u77 77),Z5694,(R Z776 u77 77),(R Z776 u77 77)⟩,(R Z1604 u127 127),(R (R Z2889 u88 88) u104 104),Z4769⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5120 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z6943 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2189,Z3500⟩,⟨⟨Z294,Z5335,Z294,Z294⟩,⟨(R u93 Z1286 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2409 109),Z4006⟩,⟨⟨(R u76 Z543 76),(R (R Z5530 u62 62) u126 126),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1447 76),Z7730,(R u76 Z1447 76),(R u76 Z1447 76)⟩,Z2626,Z4472⟩,⟨⟨Z923,(R (R Z5754 u100 100) u106 106),Z923,Z923⟩,(R (R Z1759 u100 100) u106 106),(R (R Z2997 u106 106) u126 126),Z4801⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5176 u62 62) u106 106) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z1139,Z1139⟩,Z2236,Z3596⟩,⟨⟨Z334,(R Z5376 u100 100),Z334,Z334⟩,⟨Z1343,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z1343,Z1343⟩,(R u49 Z2505 49),Z4167⟩,⟨⟨(R u76 Z601 76),(R (R Z5582 u62 62) u126 126),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1493 93),(R (R Z7773 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2694 49),(R (R Z4563 u100 100) u106 106)⟩,⟨⟨Z970,(R (R (R Z5845 u62 62) u106 106) u126 126),Z970,Z970⟩,Z1832,(R u60 Z3056 60),(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5224,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1193,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z1193,Z1193⟩,(R u76 Z2275 76),Z3733⟩,⟨⟨Z380,Z5431,Z380,Z380⟩,⟨Z1383,Z7552,Z1383,Z1383⟩,(R u49 Z2525 49),(R Z4228 u106 106)⟩,⟨⟨(R Z696 u13 13),(R (R Z5641 u62 62) u126 126),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1553,(R (R Z7812 u40 40) u104 104),Z1553,Z1553⟩,(R Z2810 u39 39),(R (R Z4687 u62 62) u126 126)⟩,⟨⟨(R u24 Z996 24),Z6801,(R u24 Z996 24),(R u24 Z996 24)⟩,Z1968,(R u63 (R Z3237 u61 61) 63),(R (R Z4896 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5096,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,(R (R Z6861 u40 40) u104 104),Z1031,Z1031⟩,(R u45 Z2084 45),Z3456⟩,⟨⟨Z282,(R Z5292 u106 106),Z282,Z282⟩,⟨(R u24 Z1214 24),(R (R Z7416 u16 16) u80 80),(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R u45 Z2338 45),Z3864⟩,⟨⟨Z491,(R (R (R Z5492 u62 62) u106 106) u126 126),Z491,Z491⟩,⟨Z1418,(R (R Z7707 u40 40) u104 104),Z1418,Z1418⟩,(R u49 Z2590 49),Z4398⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5708 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u128 Z1645 128),(R u113 Z2927 113),Z4779⟩⟩,⟨⟨⟨Z87,(R Z5131 u106 106),Z87,Z87⟩,⟨Z1091,(R (R Z6963 u40 40) u104 104),Z1091,Z1091⟩,Z2209,Z3555⟩,⟨⟨Z298,(R (R Z5350 u62 62) u126 126),Z298,Z298⟩,⟨(R u93 Z1299 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2421 109),(R (R Z4042 u62 62) u126 126)⟩,⟨⟨(R u76 Z547 76),Z5536,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1456 76),(R (R Z7741 u40 40) u104 104),(R u76 Z1456 76),(R u76 Z1456 76)⟩,Z2647,Z4492⟩,⟨⟨Z931,(R Z5775 u100 100),Z931,Z931⟩,(R Z1763 u106 106),(R u63 (R u60 Z3005 60) 63),Z4809⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5193,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R (R Z7195 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2240,Z3618⟩,⟨⟨(R u103 Z341 103),(R Z5399 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1354,(R (R Z7471 u16 16) u80 80),Z1354,Z1354⟩,(R u113 Z2509 113),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R u76 Z611 76),(R (R Z5596 u62 62) u126 126),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1502 29),Z7784,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2731 u125 125),(R (R (R Z4582 u62 62) u100 100) u126 126)⟩,⟨⟨Z983,(R (R Z5864 u62 62) u126 126),Z983,Z983⟩,Z1871,(R u60 Z3066 60),Z4844⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5233 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),Z7330,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2302 45),Z3741⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5441 u62 62) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1391,Z7582,Z1391,Z1391⟩,(R u49 Z2531 49),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5654,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),Z7821,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2820,(R (R Z4714 u62 62) u126 126)⟩,⟨⟨(R u24 Z1000 24),Z6812,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R Z1972 u104 104),(R u128 (R (R (R Z3313 u124 124) u126 126) u127 127) 128),Z5060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20993 ok20993)
